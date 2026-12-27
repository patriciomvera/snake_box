import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s34003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 9003074058645175894072) (lf 57349)) (node (lf 1564823) (lf 138546786959384) (lf 1564823) (lf 1564823)) (node (lf 126458200129670) (lf 1135020364117164096) (lf 126458200129670) (lf 126458200129670)) (node (lf 110016824881924623630630988) (lf 6789149491433807593480) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (node (lf 58827831894059) (lf 837755296490553372) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893197967) (lf 9298122896727891165262) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028083) (lf 7231871351402665394188) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44532435656717) (lf 100066497314860) (lf 44532435656717) (lf 44532435656717)) (node (lf 134702591025331) (lf 95663149137964) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426882073) (lf 1098955282677751820) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 828743700665794580) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945329673) (lf 79169132363792) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 1080962874132135988) (lf 1531963) (lf 1531963)) (node (lf 1089999768121016482) (lf 972882535221231672) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3219847) (lf 9003074047650059616292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3342661) (lf 8707836091368343273546) (lf 1204363)) (node (lf 352291) (lf 102258876825624) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 918844280784126024) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413930598604) (lf 7453286321284087955464) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 1351104630041640972) (lf 7527091322972686172188) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396716465226540220432) (lf 9298140915524447191126) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 7969822179145682452492) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 981880387217866798) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 109955995140140) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765570287405265141786) (lf 882810541331480612) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16980599021) (lf 7969939277134040809492) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111123) (lf 9150395787665754980368) (lf 14698111123) (lf 14698111123)) (node (lf 12483723420) (lf 9150666023434607001652) (lf 12483723420) (lf 12483723420)) (node (lf 16443547813) (lf 118760074313808) (lf 16443547813) (lf 16443547813)) (node (lf 3490065) (lf 972868784883367974) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 3691372583) (lf 981894675969933336) (lf 3691372583) (lf 3691372583)) (node (lf 981897982156300426) (lf 9150548940839411433544) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1974385) (lf 9002893888271801679880) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136398098442) (lf 3383707) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1966254) (lf 7600959364060951412764) (lf 1966254) (lf 1966254)) (node (lf 1089990970954113170) (lf 118760074371160) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121131097) (lf 1098955282677628940) (lf 8121131097) (lf 8121131097))) (node (node (lf 29139004465171) (lf 927851485340483656) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 927853678659469356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698520733) (lf 860280998456541222) (lf 14698520733) (lf 14698520733)) (node (lf 1007735) (lf 7453250307880231714852) (lf 1007735) (lf 1007735))) (node (node (lf 10537361557) (lf 963849490866536464) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705568800) (lf 963870381587464246) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 991335) (lf 6124949611188743929864) (lf 991335) (lf 991335)) (node (lf 3359007) (lf 1098971775352045610) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3293529) (lf 11208302727) (lf 11208302727)) (node (lf 3825524773) (lf 117653516222488) (lf 3825524773) (lf 3825524773)) (node (lf 13758980293) (lf 1135019264605585484) (lf 13758980293) (lf 13758980293)) (node (lf 16577880275) (lf 7748299120674179547148) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 100066497314840) (lf 5301723147) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 8043708243428550230044) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248672278) (lf 1062924286098661384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315055288) (lf 9002749779680795328532) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 810733704834072708) (lf 1117005968225271886) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542169) (lf 1080983764853276716) (lf 35737953542169) (lf 35737953542169)) (node (lf 876647) (lf 105014769614890) (lf 876647) (lf 876647)) (node (lf 1153058960071049406) (lf 882795692287361060) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 221207) (lf 963856087935844376) (lf 221207) (lf 221207)) (node (lf 125358017413317) (lf 109956800512064) (lf 125358017413317) (lf 125358017413317)) (node (lf 16846266603) (lf 7748299118475156291592) (lf 16846266603) (lf 16846266603)) (node (lf 3375405) (lf 882806687403638840) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 1062957271447371844) (lf 155655)) (node (lf 2214830105) (lf 98961684070424) (lf 2214830105) (lf 2214830105)) (node (lf 5436416069) (lf 136347495596096) (lf 5436416069) (lf 5436416069)) (node (lf 110016824881924623227781164) (lf 7969741112153366380552) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 109960357789828) (lf 3211631) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816082649227) (lf 927827290380140572) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434573) (lf 9298276019115222040654) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028021) (lf 6789167508031340363788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035389081661512712200) (lf 10939433004) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 99517816152213) (lf 1116991671687872556) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426767385) (lf 882786897200971796) (lf 66526426767385) (lf 66526426767385)) (node (lf 2072701) (lf 9002839851673342902292) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 963849490866044944) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11585104751532957843482) (lf 8855337974269622157364) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 827461) (lf 945863680263340100) (lf 827461) (lf 827461)) (node (lf 3285391) (lf 801731998506172454) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3260747) (lf 1062968266563715152) (lf 1089541)) (node (lf 1400995) (lf 112155286831128) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 9298077857433082495048) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 9002812823478508863496) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 9297978754052024352796) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 9150666044325327929434) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 882782498147827724) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 1116991671687872547) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 119852807749676) (lf 65424633258023) (lf 65424633258023)) (node (lf 16846119123) (lf 90165322702884) (lf 16846119123) (lf 16846119123)) (node (lf 17249050869) (lf 9002983966861419020308) (lf 17249050869) (lf 17249050869))) (node (node (lf 8043618171440365453450) (lf 900799095143661584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138550948823196) (lf 100061195796534) (lf 138550948823196) (lf 138550948823196)) (node (lf 974951) (lf 134148203995216) (lf 974951) (lf 974951)) (node (lf 3326229) (lf 6789203553321033809962) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074117765) (lf 3277139) (lf 11074117765) (lf 11074117765)) (node (lf 6912663591) (lf 927853678659469336) (lf 6912663591) (lf 6912663591)) (node (lf 1679437) (lf 9298140907827865796680) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242064) (lf 972852292208951304) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 112709673787531) (lf 89619861536784) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439150206995) (lf 8855337961075482624028) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327135158341) (lf 666607518017028104) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 8707836057283482812428) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46732801155093) (lf 1135017068199903304) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 1080976068271767596) (lf 1515577) (lf 1515577)) (node (lf 16980222109) (lf 882810541465698342) (lf 16980222109) (lf 16980222109)) (node (lf 974943) (lf 9002776810074652622884) (lf 974943) (lf 974943))) (node (node (lf 10805813397) (lf 9150548910053085855760) (lf 10805813397) (lf 10805813397)) (node (lf 680003) (lf 9298122883533751631926) (lf 680003) (lf 680003)) (node (lf 8121098313) (lf 7748263089678137262088) (lf 8121098313) (lf 8121098313)) (node (lf 3522847) (lf 7748461271151486107698) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 466983) (lf 981902372551442456) (lf 466983) (lf 466983)) (node (lf 13758980237) (lf 9298122895628379537484) (lf 13758980237) (lf 13758980237)) (node (lf 16309182643) (lf 6125057699778824273932) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 89620667007004) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 1080949679992766492) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577667287) (lf 738667311078342668) (lf 16577667287) (lf 16577667287)) (node (lf 8389615723) (lf 7748380189865518874644) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 1080983764853276707) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119897) (lf 1135043453861691436) (lf 66524279119897) (lf 66524279119897)) (node (lf 942147) (lf 1098971775352168490) (lf 942147) (lf 942147)) (node (lf 8658067521) (lf 9002893903664964468772) (lf 8658067521) (lf 8658067521))) (node (node (lf 778263) (lf 1134992876326060056) (lf 778263) (lf 778263)) (node (lf 125358017388676) (lf 1117002666804314176) (lf 125358017388676) (lf 125358017388676)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787)) (node (lf 3522861) (lf 9002893914660080746552) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 9002956971651933814852) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 900819985864507416) (lf 4362346521) (lf 4362346521)) (node (lf 4899512329) (lf 1117010363385823296) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091621) (lf 7231889363602151653384) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064422562) (lf 1080949679992438812) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 1135024762163740756) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298276040563618513076) (lf 6789203536828359393292) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88520417976457) (lf 136350381572140) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416622741) (lf 100061195714604) (lf 12416622741) (lf 12416622741)) (node (lf 14564384969) (lf 972882532805312532) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619436) (lf 8707745989688981749780) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959660571) (lf 7526974222785304559632) (lf 3959660571) (lf 3959660571)) (node (lf 12550758555) (lf 9150512901047276126260) (lf 12550758555) (lf 12550758555)) (node (lf 7315693605) (lf 1098986069003329604) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 828753596270444582) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 9002984000946279481426) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 119852807749656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99740291233317385788735498) (lf 9150512912042392404040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 7969822176946659196936) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 918820090991345692) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 105012756471820) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 9002893890470824935436) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 918836589504331834) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 918844280247222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 945846088077295652) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105597) (lf 7231871364596804927524) (lf 2105597) (lf 2105597))) (node (node (lf 10477894764999764770828) (lf 900799095949033488) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516155) (lf 1135007169977516086) (lf 516155) (lf 516155)) (node (lf 1958119) (lf 1098993765584724050) (lf 1958119) (lf 1958119)) (node (lf 3490073) (lf 7453313361573549899818) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137479) (lf 1080976068271767576) (lf 56628540137479) (lf 56628540137479)) (node (lf 59928551710789) (lf 927853679062138956) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 9002956938666584981512) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 900809545336029200) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 918820091528314908) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972254741) (lf 882810539452432392) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956283609) (lf 6272631656766815633428) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 83418980840616371454885892) (lf 981896879892283468) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 117653516222508) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 945860936248999974) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 9002812838871671652388) (lf 2105583) (lf 2105583))) (node (node (lf 1319069) (lf 85764859985944) (lf 1319069) (lf 1319069)) (node (lf 97926090784102505085681668) (lf 900822184887844922) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605658701896) (lf 6051198663690790535176) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3309861) (lf 882803388868755506) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1140924423) (lf 3162467) (lf 1140924423) (lf 1140924423)) (node (lf 303113) (lf 1080983764853276696) (lf 303113) (lf 303113)) (node (lf 130305886822541) (lf 9150666036628746534988) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867061) (lf 7231862344203410636812) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 918823944650850332) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412517) (lf 9150548916650155622428) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650839) (lf 860288693293219852) (lf 16577650839) (lf 16577650839)) (node (lf 8255266875) (lf 765693305882492948) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159239) (lf 1117012565295038554) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 7527172397661583638574) (lf 8120639513) (lf 8120639513)) (node (lf 1990885) (lf 972882534818578482) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 972867685371740196) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 109955994976280) (lf 1319067) (lf 1319067)) (node (lf 15503909065) (lf 963882476215304256) (lf 15503909065) (lf 15503909065)) (node (lf 1941613) (lf 7231862342004387381256) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 972878680488017976) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 945866977925791818) (lf 1335429)) (node (lf 1319057) (lf 981884780365135896) (lf 1319057) (lf 1319057)) (node (lf 5973286921) (lf 1117024657037197376) (lf 5973286921) (lf 5973286921)) (node (lf 9298240007368016167116) (lf 7969759126551875895304) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2885804043) (lf 3195253) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 7379508363183486566428) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 1135039055815114836) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135043461982748852) (lf 7231952416195958210572) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 720655664502898824) (lf 900815593925050414) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702591025301) (lf 1135007169977434156) (lf 134702591025301) (lf 134702591025301)) (node (lf 136354006221000) (lf 860278799299035172) (lf 136354006221000) (lf 136354006221000)) (node (lf 1711438235534524524) (lf 945837291111841812) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 10537361547) (lf 900799095143497744) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 1135006070466052148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 972888576562495562) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 882796791798988838) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 2483200005) (lf 2483200005)) (node (lf 125355399856260) (lf 918844280247222296) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221707) (lf 1080973869248577608) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911055) (lf 882780299124572168) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 1080949679992602652) (lf 96218744414351) (lf 96218744414351)) (node (lf 133055538446547) (lf 105015306608690) (lf 133055538446547) (lf 133055538446547)) (node (lf 9150697582724241866934) (lf 9002920912068589207564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 131952334995520) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 981894675969933356) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794253) (lf 1062954526426628132) (lf 1794253) (lf 1794253)) (node (lf 2072813) (lf 8707610890496253411364) (lf 2072813) (lf 2072813))) (node (node (lf 1279038238836817932) (lf 8043699229632225706000) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564855) (lf 8855337975369133785142) (lf 1564855) (lf 1564855)) (node (lf 1892519) (lf 1098997064119607384) (lf 1892519) (lf 1892519)) (node (lf 3440925) (lf 9002839863767970807850) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 2617319431) (lf 2617319431)) (node (lf 819750800901554310) (lf 963883575726948376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 963882476215369804) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 6051198665889813790732) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095354028164) (lf 963859940119330832) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 102816485367955) (lf 9150503880653881835548) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 74773166686216) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 738671708118220820) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 810733704834072708) (lf 1117004868713644108) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655833) (lf 981902372551442476) (lf 3825655833) (lf 3825655833)) (node (lf 17181638816) (lf 1098983323579875366) (lf 17181638816) (lf 17181638816)) (node (lf 2056383) (lf 7748461263454904713252) (lf 2056383) (lf 2056383))) (node (node (lf 1286285) (lf 900805692213133336) (lf 1286285) (lf 1286285)) (node (lf 125907840344261) (lf 1116994970223018042) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315742795) (lf 6789068426640514777096) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 9002956961756329164850) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747504683) (lf 1135043453861691416) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139599) (lf 981897974504915022) (lf 44535523139599) (lf 44535523139599)) (node (lf 112434676557187077582258228) (lf 8707601870102859120652) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1187857) (lf 1080953531236483100) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 9150666010240467468316) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882133) (lf 945832893937762316) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599003) (lf 7748434233061047418900) (lf 16980599003) (lf 16980599003))) (node (node (lf 13745439023113) (lf 702640708586242064) (lf 13745439023113) (lf 13745439023113)) (node (lf 136351858475188) (lf 819754092523339828) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892515) (lf 909832140437930040) (lf 1892515) (lf 1892515)) (node (lf 2105593) (lf 8707809048879858073636) (lf 2105593) (lf 2105593))) (node (node (lf 1269911) (lf 117653515894808) (lf 1269911) (lf 1269911)) (node (lf 14430101639) (lf 1135019264605519936) (lf 14430101639) (lf 14430101639)) (node (lf 68727060930605) (lf 7969732104954111623176) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473719) (lf 8707809059874974351416) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 909834882237677636) (lf 90117)) (node (lf 1564815) (lf 98960341893144) (lf 1564815) (lf 1564815)) (node (lf 126458200178822) (lf 117653516222528) (lf 126458200178822) (lf 126458200178822)) (node (lf 110016382146554406048989228) (lf 7453232278088559411208) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 79174032212100) (lf 3244397) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 85766202294300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714383) (lf 9150566958536455831630) (lf 16040714383) (lf 16040714383)) (node (lf 136905641320629) (lf 747674509326467084) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035172900632860393480) (lf 10939269164) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12148170917) (lf 819754091852234796) (lf 12148170917) (lf 12148170917)) (node (lf 66526426865737) (lf 860277698713649172) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846250171) (lf 7748461254658811691028) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846101) (lf 918813493921251344) (lf 48932092846101) (lf 48932092846101)) (node (lf 32439015923739) (lf 1116991671687970868) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 1062950674377728056) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 6789167522324991524902) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3162443) (lf 9002983996548232970314) (lf 1335435)) (node (lf 417827) (lf 918836583665713176) (lf 417827) (lf 417827)) (node (lf 118760746287240) (lf 8043699260418551283784) (lf 118760746287240) (lf 118760746287240)) (node (lf 1135039063399366860) (lf 801715505831755784) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13624254603) (lf 3408249) (lf 13624254603) (lf 13624254603)) (node (lf 1351139264859291684) (lf 7896026204447548293148) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 12396716465226540187664) (lf 9150666042126304673878) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147447) (lf 8707691942095406694412) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 1116988376039227438) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 112155286831148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844703002650) (lf 882795693293994020) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980599021) (lf 8707809040083765051412) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550627467) (lf 819734301314039824) (lf 12550627467) (lf 12550627467)) (node (lf 16912957620) (lf 9298276004821570879540) (lf 16912957620) (lf 16912957620)) (node (lf 15369543845) (lf 118753631862864) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 1062940778772955174) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 11074084997) (lf 11074084997)) (node (lf 3154436103) (lf 1080973869248479256) (lf 3154436103) (lf 3154436103)) (node (lf 1053955576194228362) (lf 9298122893429356281928) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7584211053) (lf 909801896888844296) (lf 7584211053) (lf 7584211053))) (node (node (lf 81000834017453136196747268) (lf 3408255) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16107552912) (lf 900805693018800156) (lf 16107552912) (lf 16107552912)) (node (lf 48933972369477) (lf 129755190755423) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131065) (lf 7969939272735994298380) (lf 8121131065) (lf 8121131065))) (node (node (lf 29139004497941) (lf 981894680869027912) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 112155823800364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072781) (lf 860285396503117862) (lf 2072781) (lf 2072781)) (node (lf 1007727) (lf 765702101975515172) (lf 1007727) (lf 1007727))) (node (node (lf 10537361549) (lf 981863889644453904) (lf 10537361549) (lf 10537361549)) (node (lf 1441222253865320480) (lf 1080963973643927606) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 843849) (lf 6272523563778688778248) (lf 843849) (lf 843849)) (node (lf 3408159) (lf 8707836073776157229098) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122439) (lf 3342681) (lf 1122439) (lf 1122439)) (node (lf 2617548809) (lf 119852807913496) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871749) (lf 8043744298613848326220) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 7969660049559096819724) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 112161125400600) (lf 5301723143) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 8855364982673246896156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14564384979) (lf 1098953083654496264) (lf 14564384979) (lf 14564384979)) (node (lf 1153058410180837560) (lf 6789149498030877360148) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 98966516703364) (lf 1135020366734786638) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524816023605) (lf 1117012562409111596) (lf 66524816023605) (lf 66524816023605)) (node (lf 942183) (lf 93464864358442) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 7748515306650433257508) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 981870486713761816) (lf 221199) (lf 221199)) (node (lf 112163609419908) (lf 963880277192015936) (lf 112163609419908) (lf 112163609419908)) (node (lf 15906726091) (lf 7969660047360073564168) (lf 15906726091) (lf 15906726091)) (node (lf 3391789) (lf 7748515317645549535288) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 1098986069003206724) (lf 155659)) (node (lf 2214830097) (lf 1080962874132037656) (lf 2214830097) (lf 2214830097)) (node (lf 44535120437257) (lf 138546787287104) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091627) (lf 8707610875103090622472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 109960827576454) (lf 3285391) (lf 109960827576454) (lf 109960827576454)) (node (lf 129205167055019) (lf 85767544471580) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523155985) (lf 981902372551442516) (lf 44535523155985) (lf 44535523155985)) (node (lf 136905641205941) (lf 7231889365801174908940) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 79724190736521) (lf 117658683621420) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 100059853537324) (lf 134702322573477) (lf 134702322573477)) (node (lf 12691900403601495457864) (lf 909808494965243924) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727732084845) (lf 882786896194338836) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210760) (lf 1116971880478343184) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550824107) (lf 9150485879449511854132) (lf 12550824107) (lf 12550824107)) (node (lf 827429) (lf 972885278027612228) (lf 827429) (lf 827429)) (node (lf 3293443) (lf 9002812839971183280166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3293515) (lf 1098997064119550032) (lf 872488965)) (node (lf 1466531) (lf 113254932676632) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 927851480038883400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 7231952413996934955016) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624369291) (lf 3539321) (lf 13624369291) (lf 13624369291)) (node (lf 61026049777679) (lf 7527109337371195686940) (lf 61026049777679) (lf 61026049777679)) (node (lf 102158438020456222141603906) (lf 9298239996915272777818) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130775) (lf 7748515293456293724172) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1116991671687995444) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 131948912050220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16846119115) (lf 105014366961700) (lf 16846119115) (lf 16846119115)) (node (lf 17249050869) (lf 9003074038853966594068) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 79170474868752) (lf 1286173) (lf 1286173)) (node (lf 16912908444) (lf 981884780365217846) (lf 16912908444) (lf 16912908444)) (node (lf 843815) (lf 972892981051457618) (lf 843815) (lf 843815)) (node (lf 3375385) (lf 801734197529428010) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199943) (lf 112155823800344) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535388921925) (lf 9150666034429723279432) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194349) (lf 1062924286098538504) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720901) (lf 89619861700624) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878454323) (lf 9150485866255372320796) (lf 63225878454323) (lf 63225878454323)) (node (lf 46734814781461) (lf 860277697908342792) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554777) (lf 9002983962463372509196) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801187861) (lf 927853684363739212) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 1117004865827602476) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553096503452) (lf 882796792805621798) (lf 138553096503452) (lf 138553096503452)) (node (lf 115457138689183988937637950) (lf 6789203550022498926628) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805813397) (lf 9298122862643030704144) (lf 10805813397) (lf 10805813397)) (node (lf 1613893) (lf 8855419040162426601526) (lf 1613893) (lf 1613893)) (node (lf 991345) (lf 7969624018563054534664) (lf 991345) (lf 991345)) (node (lf 3178789) (lf 7969822200036403380274) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3539291) (lf 1237127) (lf 1237127)) (node (lf 319497) (lf 1080981565829988376) (lf 319497) (lf 319497)) (node (lf 130305886871693) (lf 8855419052257054507084) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056519836713138) (lf 6272631652368769122316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 783715955829489692) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 1116978477548601372) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384919) (lf 860278797688422412) (lf 14564384919) (lf 14564384919)) (node (lf 8389615707) (lf 8707610881700160389140) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 1080983768276009050) (lf 5838921751) (lf 5838921751)) (node (lf 4362543129) (lf 6715425586424339398702) (lf 4362543129) (lf 4362543129)) (node (lf 106994141370981130044981282) (lf 882810542271004722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 909817290051633188) (lf 8658034801) (lf 8658034801))) (node (node (lf 516111) (lf 98959536521240) (lf 516111) (lf 516111)) (node (lf 14430101705) (lf 1135017065582231616) (lf 14430101705) (lf 14430101705)) (node (lf 16846250187) (lf 6272631650169745866760) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 909828285167910968) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 8707836088069808390212) (lf 1106053)) (node (lf 4362346513) (lf 918834384642424856) (lf 4362346513) (lf 4362346513)) (node (lf 5973352521) (lf 1135024762163740736) (lf 5973352521) (lf 5973352521)) (node (lf 132507057823949) (lf 7453250292487068925960) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1812045835) (lf 3482023) (lf 1812045835) (lf 1812045835)) (node (lf 1053937981793255562) (lf 1116978477548273692) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843418185) (lf 1080983764853276756) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135043461982863540) (lf 7231925394598193938444) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731940489) (lf 138549404860460) (lf 9731940489) (lf 9731940489)) (node (lf 16443187381) (lf 981884780365135916) (lf 16443187381) (lf 16443187381)) (node (lf 16711885015) (lf 972858889748545556) (lf 16711885015) (lf 16711885015)) (node (lf 1711438235534573684) (lf 9002893894868871446548) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 6107144219) (lf 7600761199080276983824) (lf 6107144219) (lf 6107144219)) (node (lf 16845856939) (lf 963869282075836468) (lf 16845856939) (lf 16845856939)) (node (lf 7852564549) (lf 111057050402890) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 7969822193439333613606) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3440975) (lf 9003074072938827055186) (lf 1409392645)) (node (lf 125906229436549) (lf 131948912050200) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416455883) (lf 9298086864632337252424) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 8707691939896383438856) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452267) (lf 927827290380304412) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 105013293342740) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 909804095912099852) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 109962102112320) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 927851479636181036) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 972882533879054372) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980549869) (lf 7453232293481722200100) (lf 16980549869) (lf 16980549869))) (node (node (lf 10477894764999764770828) (lf 8043681215233716191248) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516151) (lf 7527172402059630149686) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 1062968272133914712) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 828755795293700138) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 1117004865827602456) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 8043708269816829296716) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 8707836055084459556872) (lf 7852679251) (lf 7852679251))) (node (node (lf 7526974222789667537028) (lf 918823943845543952) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816619602099) (lf 7896125283639350624284) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610133) (lf 882780300131205128) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956283577) (lf 6789140490831622602772) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980840616371656237060) (lf 1080976068271767587) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543159) (lf 131948912214060) (lf 4362543159) (lf 4362543159)) (node (lf 2105561) (lf 972882534013272102) (lf 2105561) (lf 2105561)) (node (lf 2105535) (lf 7231952429390097743908) (lf 2105535) (lf 2105535))) (node (node (lf 10537312397) (lf 810733698323546136) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 1116994970222854202) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 6124985639985762959368) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 9002893911361545863218) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677795335) (lf 3260771) (lf 1677795335) (lf 1677795335)) (node (lf 466953) (lf 1117012562409111576) (lf 466953) (lf 466953)) (node (lf 15906480269) (lf 9298239989218691383372) (lf 15906480269) (lf 15906480269)) (node (lf 66528305913909) (lf 738667310071709708) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222791) (lf 918820090991370268) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 9298122869240100470812) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108004270019068054) (lf 882782499154460684) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8255135803) (lf 9002776801278559600660) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 1117012562409111619) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297269) (lf 1080959575597416494) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876131) (lf 1062947375842844722) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 1062939679261327396) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 112155286667288) (lf 1319063) (lf 1319063)) (node (lf 14430052487) (lf 981896874993221696) (lf 14430052487) (lf 14430052487)) (node (lf 68726792478797) (lf 7453223270889304653832) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326259) (lf 1062950674377605176) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 972888576092667978) (lf 1138823)) (node (lf 1335331) (lf 1080963973643681816) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 1135039055815114816) (lf 14564270277) (lf 14564270277)) (node (lf 1135039063399416036) (lf 8707628889501600137224) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 3277173) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 7896017197248293535772) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396716465226540220488) (lf 1135043453861691476) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023543) (lf 7453313345080875483148) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 918829992434565166) (lf 1204243) (lf 1204243)) (node (lf 12148056213) (lf 102258876825644) (lf 12148056213) (lf 12148056213)) (node (lf 1794139) (lf 860280998322323492) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 972858889278717972) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550643867) (lf 79170474704912) (lf 12550643867) (lf 12550643867)) (node (lf 12550840477) (lf 8043744285419708792884) (lf 12550840477) (lf 12550840477)) (node (lf 15906676933) (lf 1062960569982378058) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 7748515307749944885286) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 927851479636181016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 129207314800843) (lf 1117002666804412488) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 7748515291257270468616) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 1116978477548437532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119861130453138) (lf 105015709261880) (lf 119861130453138) (lf 119861130453138)) (node (lf 2039929) (lf 945832893065330700) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 138549404860480) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 1080973869248479276) (lf 135801968418967) (lf 135801968418967)) (node (lf 2072795) (lf 1062939679261450276) (lf 2072795) (lf 2072795)) (node (lf 1056891) (lf 9002758795676143108132) (lf 1056891) (lf 1056891))) (node (node (lf 1279039888305586188) (lf 9150503874056812068880) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564847) (lf 9150485880549023481910) (lf 1564847) (lf 1564847)) (node (lf 8121098343) (lf 1099008059235991647) (lf 8121098343) (lf 8121098343)) (node (lf 3473693) (lf 882798990822244394) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652258) (lf 981897974504865816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928820162573) (lf 981896874993287244) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846332147) (lf 6789068428839538032652) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555379332) (lf 1116982327450206224) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133603213631667) (lf 9298077833243826683932) (lf 133603213631667) (lf 133603213631667)) (node (lf 12617996333166656897046) (lf 945830694914506760) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1153058410315284664) (lf 7748371182666264117268) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85771907383428) (lf 1135019267223158860) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 1080981565829988396) (lf 8120639543) (lf 8120639543)) (node (lf 843877) (lf 1098969576328912934) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 7969822192339821985828) (lf 2023663) (lf 2023663))) (node (node (lf 270363) (lf 918820090991050776) (lf 270363) (lf 270363)) (node (lf 112713432342661) (lf 9150566947541339553850) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742763) (lf 7231790284410349322248) (lf 7315742763) (lf 7315742763)) (node (lf 3260715) (lf 9002983983354093436978) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4899086345) (lf 3260777) (lf 4899086345) (lf 4899086345)) (node (lf 32438613270539) (lf 783712100156801052) (lf 32438613270539) (lf 32438613270539)) (node (lf 100949364644900102929465358) (lf 1117005965339295822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434528969722038816768052) (lf 9002749775282748817420) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9346855575561) (lf 1134996726765027356) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 95661806960684) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603545) (lf 972882532268441612) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980598971) (lf 9002812830075578630164) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 79167790186512) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475188) (lf 819754093865517108) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990891) (lf 101160438980664) (lf 1990891) (lf 1990891)) (node (lf 2105585) (lf 9002956954059747770404) (lf 2105585) (lf 2105585))) (node (node (lf 1269903) (lf 119852807585816) (lf 1269903) (lf 1269903)) (node (lf 126458200178888) (lf 113255335444544) (lf 126458200178888) (lf 126458200178888)) (node (lf 62129722466349) (lf 8707601867903835865096) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506487) (lf 9002956965054864048184) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 8707773037675025088580) (lf 155653)) (node (lf 855771900466610318) (lf 900818886352863256) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1646665) (lf 119852807913536) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630434348) (lf 747672310303211528) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 900799099506311300) (lf 3309933) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532266470469812234) (lf 900805692213264412) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130855776895118) (lf 9298140911126400680014) (lf 130855776895118) (lf 130855776895118)) (node (lf 139104664576181) (lf 8707610877302113878028) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035389081661512728588) (lf 112161125400620) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12148170901) (lf 98960341893164) (lf 12148170901) (lf 12148170901)) (node (lf 48933972287513) (lf 738671709124853780) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846119099) (lf 7969822183543728963604) (lf 16846119099) (lf 16846119099))) (node (node (lf 84626873552489231146975240) (lf 927820693310210064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 900818887158333492) (lf 67623924949035) (lf 67623924949035)) (node (lf 893029) (lf 909834883244310596) (lf 893029) (lf 893029)) (node (lf 3252619) (lf 765703201487142950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1062964968028782672) (lf 1335443)) (node (lf 1351843) (lf 1116994970222805016) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 7748434226463977652232) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 1351139264859291660) (lf 8855256896282189807644) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12396716465226405969936) (lf 9298239994716249522262) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986667575) (lf 9002839847275296391180) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 1135002774548742190) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 113254932676652) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 909832139095752740) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072827) (lf 9002956945263654748180) (lf 2072827) (lf 2072827))) (node (node (lf 14698111115) (lf 819734302656217104) (lf 14698111115) (lf 14698111115)) (node (lf 138550948823196) (lf 900819985864589366) (lf 138550948823196) (lf 138550948823196)) (node (lf 1099008066820014244) (lf 129749620490303) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277077) (lf 1098969576328790054) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 13221568645) (lf 13221568645)) (node (lf 6912598055) (lf 1117002666804314136) (lf 6912598055) (lf 6912598055)) (node (lf 1053962173263995018) (lf 8855419050058031251528) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7584194641) (lf 8707773004689676255240) (lf 7584194641) (lf 7584194641))) (node (node (lf 81000834017453136398098436) (lf 3506559) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1966224) (lf 7896107269240841109532) (lf 1966224) (lf 1966224)) (node (lf 64327403610195) (lf 134153237332063) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 8707809035685718540300) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 46731190542357) (lf 1080973869248479267) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 963882476215304236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1679517) (lf 828753595129593894) (lf 1679517) (lf 1679517)) (node (lf 1007711) (lf 7748398213060121411620) (lf 1007711) (lf 1007711))) (node (node (lf 10537361549) (lf 1080943082922999824) (lf 10537361549) (lf 10537361549)) (node (lf 565315) (lf 1116992771199762486) (lf 565315) (lf 565315)) (node (lf 925797) (lf 6789032397843495747592) (lf 925797) (lf 925797)) (node (lf 3440927) (lf 7231952437086679138354) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 319525) (lf 131948912214040) (lf 319525) (lf 319525)) (node (lf 112713566560397) (lf 8855401037858544992332) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315731) (lf 8707529812508821061644) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 113260637044760) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 9150512887853136592924) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 666609717040283660) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 7231871355800711905300) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 117658683621460) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 1117024657037197356) (lf 3825639449) (lf 3825639449)) (node (lf 942187) (lf 972882534281707562) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 7969876235535350530084) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 1080949679992307736) (lf 778267) (lf 778267)) (node (lf 1026932878649892996) (lf 981894675969933376) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906726059) (lf 8707529810309797806088) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 7969876246530466807864) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 7969939303522319876164) (lf 548875)) (node (lf 4362346525) (lf 1116991671687872536) (lf 4362346525) (lf 4362346525)) (node (lf 5973286981) (lf 981902372551442496) (lf 5973286981) (lf 5973286981)) (node (lf 132507057873101) (lf 9002758780282980319240) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 109960827576452) (lf 3375473) (lf 109960827576452) (lf 109960827576452)) (node (lf 129204361715851) (lf 963856087935975452) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434569) (lf 1080981565829988436) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664461493) (lf 765688907835981836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956877) (lf 119857706909740) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573461) (lf 900819985864507436) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691760790363645214744) (lf 81370236452884) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 70926889558125) (lf 7748515297854340235284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84628054252200188107194376) (lf 702640709660016656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12550824091) (lf 918833285667848244) (lf 12550824091) (lf 12550824091)) (node (lf 7852630117) (lf 1062957271447494724) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 7231952430489609371686) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1099008059235991632) (lf 1409359877)) (node (lf 1351717) (lf 5637668888) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 7896134315027861192776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 828737103596027912) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 7896044218846057807900) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 9298276025712291807322) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 7969876222341210996748) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 100066497560630) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 136347495432236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698504347) (lf 90166329475108) (lf 14698504347) (lf 14698504347)) (node (lf 17249050861) (lf 6272640672762163413028) (lf 17249050861) (lf 17249050861))) (node (node (lf 15944730714125) (lf 1116971880478670864) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 1080963973643763766) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 972892974609006674) (lf 7449927719) (lf 7449927719)) (node (lf 3408153) (lf 9002812842170206535722) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3342675) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 963882476215304216) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162635) (lf 9298239987019668127816) (lf 59928820162635) (lf 59928820162635)) (node (lf 17248952557) (lf 1098953083654373384) (lf 17248952557) (lf 17248952557))) (node (node (lf 112709673787525) (lf 783715955024183312) (lf 112709673787525) (lf 112709673787525)) (node (lf 63225878470707) (lf 9298059818845317169180) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158293) (lf 738665112055087112) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554745) (lf 9003074034455920082956) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371656237074) (lf 112161125466188) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3825655861) (lf 1135019264605519916) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 909832139229970470) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 801730898994544676) (lf 2105595) (lf 2105595))) (node (node (lf 10805813389) (lf 8855419019271705673744) (lf 10805813389) (lf 10805813389)) (node (lf 46734412161093) (lf 9150566945342316298294) (lf 46734412161093) (lf 46734412161093)) (node (lf 925769) (lf 8707493781512778776584) (lf 925769) (lf 925769)) (node (lf 3227941) (lf 8707691962986127622194) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 3825508361) (lf 1117010363385823256) (lf 3825508361) (lf 3825508361)) (node (lf 15906480325) (lf 9150566957436944203852) (lf 15906480325) (lf 15906480325)) (node (lf 2007157) (lf 6567779557548658819084) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 8043744272225569259548) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650899) (lf 747674510333100044) (lf 16577650899) (lf 16577650899)) (node (lf 8389615675) (lf 9002758786880050085908) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1080983764853276739) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 7527091332868290822190) (lf 8120705081) (lf 8120705081)) (node (lf 1892581) (lf 882803389875388466) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 9002920925262728740900) (lf 8658034753) (lf 8658034753))) (node (node (lf 778255) (lf 100059182366744) (lf 778255) (lf 778255)) (node (lf 15503843529) (lf 927853678659469376) (lf 15503843529) (lf 15503843529)) (node (lf 16846250155) (lf 6567779555349635563528) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 7969903268128231079992) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 9002983993249698086980) (lf 1138821)) (node (lf 10805813393) (lf 927841584031383576) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852041) (lf 1080983764853276736) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091597) (lf 765686708812726280) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2885787659) (lf 3539313) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578863022218) (lf 1134992876326191132) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388905489) (lf 1117012562409111636) (lf 44535388905489) (lf 44535388905489)) (node (lf 1117027414004498612) (lf 801717704855011340) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805715085) (lf 837765199141748782) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 1080963973643681836) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043081) (lf 1062930883168428052) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711438235534573676) (lf 8707773011286746021908) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 6107389979) (lf 702640712344371216) (lf 6107389979) (lf 6107389979)) (node (lf 16845856923) (lf 1080962874132299828) (lf 16845856923) (lf 16845856923)) (node (lf 7852564517) (lf 945866978798223434) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 8707691956389057855526) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 9003074076237361938520) (lf 2483134469)) (node (lf 98967120789636) (lf 136347495432216) (lf 98967120789636) (lf 98967120789636)) (node (lf 129206509478091) (lf 963880277192114248) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 9002839845076273135624) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 85767544635420) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 105014367084580) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 7969903243938975268876) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 112161125400640) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 109956800512044) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 972867685841567780) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980549869) (lf 747687703466000420) (lf 16980549869) (lf 16980549869))) (node (node (lf 1279039888305635348) (lf 8855337954478412857360) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 516143) (lf 900819986669961270) (lf 516143) (lf 516143)) (node (lf 2023655) (lf 1062968266563772504) (lf 2023655) (lf 2023655)) (node (lf 3375389) (lf 7969822195638356869162) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 1135019264605519896) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 9150512914241415659596) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 9002983960264349253640) (lf 7852679219) (lf 7852679219))) (node (node (lf 918813498284261508) (lf 927831143100301328) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617462112403) (lf 8043699236229295472668) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135043605) (lf 909801897895477256) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641107641) (lf 7231862348601457147924) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99516339626131) (lf 1080976071694614604) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558553) (lf 136347495596076) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777825) (lf 1062954526560845862) (lf 1777825) (lf 1777825)) (node (lf 2056439) (lf 7453313358275015016484) (lf 2056439) (lf 2056439))) (node (node (lf 10537312397) (lf 819740897712504856) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115941660810297348) (lf 8855337977568157040698) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 6272559592575707807752) (lf 7449976939) (lf 7449976939)) (node (lf 3457321) (lf 1062947375842721842) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1677795333) (lf 3309923) (lf 1677795333) (lf 1677795333)) (node (lf 1333096278577676296) (lf 1117024657037197336) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1062962225558880396) (lf 9298276018015710412876) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329169461) (lf 7748371178268217606156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706439) (lf 927831143905607708) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 8855419025868775440412) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 909804096918732812) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 6789203541226405904404) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 1135026963804553306) (lf 14429905047) (lf 14429905047)) (node (lf 12416630964) (lf 9150566940944269787182) (lf 12416630964) (lf 12416630964)) (node (lf 1925351) (lf 882806686598291512) (lf 1925351) (lf 1925351)) (node (lf 2105597) (lf 1098968476817162276) (lf 2105597) (lf 2105597))) (node (node (lf 1319055) (lf 113254932512792) (lf 1319055) (lf 1319055)) (node (lf 15503794311) (lf 1080976068271767616) (lf 15503794311) (lf 15503794311)) (node (lf 68726792478765) (lf 738665111048454152) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 1098979471933440056) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1062960569982255178) (lf 1204359)) (node (lf 303139) (lf 1116992771199516696) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 1135043453861691456) (lf 13490495625) (lf 13490495625)) (node (lf 1080994218402152652) (lf 6789203534629336137736) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9597722763) (lf 3309941) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 9150395794262824747036) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396576851988690042896) (lf 8855419057754612645974) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147507) (lf 828739302619283468) (lf 8121147507) (lf 8121147507))) (node (node (lf 1543675923) (lf 95668451049518) (lf 1543675923) (lf 1543675923)) (node (lf 16443154597) (lf 963872580610506796) (lf 16443154597) (lf 16443154597)) (node (lf 67626072694859) (lf 860285396368900132) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599029) (lf 1062930883168305172) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698127515) (lf 1080943082922672144) (lf 14698127515) (lf 14698127515)) (node (lf 16980074677) (lf 9150548929844295155764) (lf 16980074677) (lf 16980074677)) (node (lf 15906676901) (lf 1098989367538212938) (lf 15906676901) (lf 15906676901)) (node (lf 3440913) (lf 8707745999584586399782) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 109956800512024) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410416439435) (lf 1135017065582329928) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 7969876220142187741192) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174669969) (lf 1134992876326354972) (lf 16174669969) (lf 16174669969)) (node (lf 133055269986450) (lf 107764958093380) (lf 133055269986450) (lf 133055269986450)) (node (lf 8121147509) (lf 972854491232206860) (lf 8121147509) (lf 8121147509))) (node (node (lf 7748434236364146507923) (lf 918844280247222307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1117002666804314156) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794205) (lf 1098983323445657636) (lf 1794205) (lf 1794205)) (node (lf 1056887) (lf 6789167521225479897124) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 9298077826646756917264) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047669792) (lf 9150503894947532996662) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 925799) (lf 5460866824533992112136) (lf 925799) (lf 925799)) (node (lf 3490077) (lf 8707746001783609655338) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3227993) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 1117005965339246616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 1080976068271833164) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 7231790286609372577804) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 10939105304) (lf 3154255887) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 927827290783072284) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 972882532000006152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 7969732111551181389844) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 98966516703378) (lf 113260637093966) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279136281) (lf 1117010363385823276) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 860288695306485802) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 8707691955289546227748) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 927827290380009496) (lf 270351) (lf 270351)) (node (lf 125907571875973) (lf 918844280247222336) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181262891) (lf 7453151213295266594824) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 9003074055346641010738) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899151881) (lf 3309929) (lf 4899151881) (lf 4899151881)) (node (lf 58827831877675) (lf 810733698323677212) (lf 58827831877675) (lf 58827831877675)) (node (lf 12322920488879407095822) (lf 1135020364117213262) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 112434676543674628493180980) (lf 6272640659568023879692) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143082815497) (lf 95668450738220) (lf 18143082815497) (lf 18143082815497)) (node (lf 12416622771) (lf 900815587817930796) (lf 12416622771) (lf 12416622771)) (node (lf 66526426882121) (lf 972854491702034444) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 7231952420594004721684) (lf 16846315739) (lf 16846315739))) (node (node (lf 31338296188949) (lf 810727101253746704) (lf 31338296188949) (lf 31338296188949)) (node (lf 16644513974) (lf 918833285130879028) (lf 16644513974) (lf 16644513974)) (node (lf 1925283) (lf 105015709139000) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 8707836070477622345764) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 131948911886360) (lf 1564827) (lf 1564827)) (node (lf 117661570236550) (lf 1080977167783411776) (lf 117661570236550) (lf 117661570236550)) (node (lf 68726792429613) (lf 9002749773083725561864) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522871) (lf 8707836081472738623544) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 972885277557784644) (lf 90119)) (node (lf 1318945) (lf 918833285130780696) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 131948912214080) (lf 48933703852101) (lf 48933703852101)) (node (lf 110016824868412175078228012) (lf 7748380183268449107976) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 900799099506311300) (lf 3342701) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 918820090991181852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523156041) (lf 9150666037728258162766) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028069) (lf 9002758782482003574796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389081661512728584) (lf 113260637044780) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16443154611) (lf 1080962874132037676) (lf 16443154611) (lf 16443154611)) (node (lf 66526426865689) (lf 860278798225293332) (lf 66526426865689) (lf 66526426865689)) (node (lf 9298289549712696230074) (lf 8707691946493453205524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054144109948558278664) (lf 79170474541072) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11585104751532957909018) (lf 8043681235024925491252) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 958565) (lf 107758515519556) (lf 958565) (lf 958565)) (node (lf 3260675) (lf 6789203551122010554406) (lf 3260675) (lf 3260675)))) (node (node (node (lf 729663413244969092) (lf 3244363) (lf 1098993765584617552) (lf 729663413244969092)) (node (lf 1368227) (lf 109955995140120) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 9150503904843137646664) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 8707664918298619166728) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 1351139264859242508) (lf 9150404801462079504412) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1728595) (lf 9298276023513268551766) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 7453367388276404027404) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422773267) (lf 819754099167117364) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 5637668908) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698569931) (lf 909817291058266148) (lf 14698569931) (lf 14698569931)) (node (lf 141304224719085) (lf 8707836061681529323540) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 9150404794865009737744) (lf 14698373275) (lf 14698373275)) (node (lf 16912957596) (lf 918834384642506806) (lf 16912957596) (lf 16912957596)) (node (lf 909415) (lf 129749620613200) (lf 909415) (lf 909415)) (node (lf 3293461) (lf 9002956955159259398182) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 10000375941) (lf 10000375941)) (node (lf 3691307015) (lf 1135017065582231576) (lf 3691307015) (lf 3691307015)) (node (lf 1053962173398212746) (lf 9150566955237920948296) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8657969233) (lf 9002920909869565952008) (lf 8657969233) (lf 8657969233))) (node (node (lf 86321394720907) (lf 3539327) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 8043681221830785957916) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 630578720997998600) (lf 48933972369429) (lf 48933972369429)) (node (lf 8120901689) (lf 9002956940865608237068) (lf 8120901689) (lf 8120901689))) (node (node (lf 46730922074117) (lf 1080973869248479299) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 981896874993221676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072733) (lf 860288695038050342) (lf 2072733) (lf 2072733)) (node (lf 974959) (lf 7969759141945038684196) (lf 974959) (lf 974959))) (node (node (lf 1286299) (lf 8043744265628499492880) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 1135007169977679926) (lf 614467) (lf 614467)) (node (lf 8121000009) (lf 630578719991365640) (lf 8121000009) (lf 8121000009)) (node (lf 3490079) (lf 828760193340211250) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1171591) (lf 3391835) (lf 1171591) (lf 1171591)) (node (lf 3825524745) (lf 136347495596056) (lf 3825524745) (lf 3825524745)) (node (lf 15906480331) (lf 9150548943038434689100) (lf 15906480331) (lf 15906480331)) (node (lf 16846315699) (lf 9002677717688710758412) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 10939432984) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 963856087936303132) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 860277698176778252) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615731) (lf 747678907372978196) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 1135024764781297750) (lf 3691192343) (lf 3691192343)) (node (lf 8120639541) (lf 1135039055815114796) (lf 8120639541) (lf 8120639541)) (node (lf 876611) (lf 1062942977796333610) (lf 876611) (lf 876611)) (node (lf 8658067569) (lf 8707745998485074772004) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 1116978477548142616) (lf 188431) (lf 188431)) (node (lf 125357748953220) (lf 1080973869248479296) (lf 125357748953220) (lf 125357748953220)) (node (lf 16040943819) (lf 9002677715489687502856) (lf 16040943819) (lf 16040943819)) (node (lf 3506477) (lf 8707746009480191049784) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 8707809066472044118084) (lf 286739)) (node (lf 2214797329) (lf 100059853537304) (lf 2214797329) (lf 2214797329)) (node (lf 48933166948361) (lf 1080981565829988416) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639757) (lf 6789167505832317108232) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 981870486713892892) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523123217) (lf 1117010363385823316) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135043461982863588) (lf 7969759128750899150860) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956873) (lf 131952334995500) (lf 9731956873) (lf 9731956873)) (node (lf 12416622757) (lf 918834384642424876) (lf 12416622757) (lf 12416622757)) (node (lf 12691900403601495359512) (lf 945837291984273428) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020102025499227619436) (lf 7969876226739257507860) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1269787) (lf 7379400270195359711248) (lf 1269787) (lf 1269787)) (node (lf 16845856947) (lf 9150503893848021368884) (lf 16845856947) (lf 16845856947)) (node (lf 7315693637) (lf 1098986074036666436) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 7453313359374526644262) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 8707836095766389784658) (lf 2483101701)) (node (lf 3557138469) (lf 117653516058648) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233316286277107722) (lf 8043708267617806041160) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 7748461248061741924360) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 900805692213428252) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 9298276037806919712880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 8707745985290935238668) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 1116992774085738550) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 138546787123244) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 945860936114782244) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050861) (lf 6789149506826970382372) (lf 17249050861) (lf 17249050861))) (node (node (lf 18143888187405) (lf 7527172381168909221904) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 1116992771199598646) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 1062964968028889170) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 7231952432688632627242) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 56628003266567) (lf 981896874993221656) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535388921869) (lf 9298276015816687157320) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753663541484) (lf 8707809033486695284744) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 112710479126669) (lf 89619861864464) (lf 112710479126669) (lf 112710479126669)) (node (lf 92487031301390908245950482) (lf 7600977378459460927516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610181) (lf 860278797419986952) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775325369) (lf 6125057704176870785044) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980840614172431630340) (lf 963882481382768716) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 963883575726948396) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 105014501179430) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 8707664933691781955620) (lf 2105591) (lf 2105591))) (node (node (lf 10805813389) (lf 9150566924451595370512) (lf 10805813389) (lf 10805813389)) (node (lf 97926681115943860034904130) (lf 9150666024534118629430) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 991305) (lf 9002641686692668473352) (lf 991305) (lf 991305)) (node (lf 3260709) (lf 9002839868166017318962) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 466981) (lf 1135024762163740696) (lf 466981) (lf 466981)) (node (lf 13758931085) (lf 9298140910026889052236) (lf 13758931085) (lf 13758931085)) (node (lf 68727597867093) (lf 6789140486433576091660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 918820090991108124) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 8855401011470265925660) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 765688908842614796) (lf 14430134423) (lf 14430134423)) (node (lf 8255332443) (lf 6789167512429386874900) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 1117012562409111587) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023577) (lf 1116988373153087534) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 97862910869554) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 945846087204864036) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 4295327768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893181575) (lf 112155823800384) (lf 13893181575) (lf 13893181575)) (node (lf 15772246187) (lf 6789140484234552836104) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 8707773031077955321912) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 9003074065242245660740) (lf 1204357)) (node (lf 1319069) (lf 100061195714584) (lf 1319069) (lf 1319069)) (node (lf 5436416009) (lf 1117012562409111616) (lf 5436416009) (lf 5436416009)) (node (lf 139104127590605) (lf 7748398197666958622728) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033271307) (lf 3178869) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 810733699129049116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418129) (lf 1117024657037197396) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135041812513980596) (lf 9002812825677532119052) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10805715081) (lf 95668450885678) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025317) (lf 1116992771199516716) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885001) (lf 1098959680724262932) (lf 16711885001) (lf 16711885001)) (node (lf 1711436586065756268) (lf 9002920916466635718676) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10537361555) (lf 7895909104260166680592) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 1116991671688134708) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 972888583004946506) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 9002839861568947552294) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 125356406513826) (lf 138546787123224) (lf 125356406513826) (lf 125356406513826)) (node (lf 113813212455051) (lf 981894675970031688) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 7453367386077380771848) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217707533) (lf 3441021) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452263) (lf 963856087936139292) (lf 16040452263) (lf 16040452263)) (node (lf 120410953375891) (lf 105014769737770) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 8707773006888699510796) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 113260637044800) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 963880277192015916) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020317460381850) (lf 1062939679261188132) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072821) (lf 7969741127546529169444) (lf 2072821) (lf 2072821))) (node (node (lf 1279039888305635340) (lf 918813494458548240) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564859) (lf 8043681236124437119030) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1098997069152944216) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 8707691958588081111082) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 127005338427527) (lf 113255335444504) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162629) (lf 9298086866831360507980) (lf 59928820162629) (lf 59928820162629)) (node (lf 7718199347) (lf 9003074032256896827400) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379338) (lf 89619862028304) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 133602945179827) (lf 8855355975473992138780) (lf 133602945179827) (lf 133602945179827)) (node (lf 12544308436063486623764) (lf 74772159913992) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303956054201) (lf 7453223277486374420500) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 99516339626117) (lf 1080976068271767619) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023607) (lf 138546787287084) (lf 66524816023607) (lf 66524816023607)) (node (lf 2105505) (lf 1062940778773078054) (lf 2105505) (lf 2105505)) (node (lf 2056431) (lf 828752496758816804) (lf 2056431) (lf 2056431))) (node (node (lf 1286293) (lf 85766202163224) (lf 1286293) (lf 1286293)) (node (lf 97926681115943859833552900) (lf 1080966172667183162) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8255283307) (lf 6567707497755597504520) (lf 8255283307) (lf 8255283307)) (node (lf 3162411) (lf 1098976173398556722) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677860873) (lf 3342691) (lf 1677860873) (lf 1677860873)) (node (lf 1400875) (lf 1135039055815114776) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 963883575726997582) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 7969732107153134878732) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892968591) (lf 963859940924637212) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 9150566931048665137180) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106603593) (lf 76972189941772) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599019) (lf 801722102901522452) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 1135039058432458864) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136351858475188) (lf 6863008549512073887796) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990887) (lf 882806688410271800) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 7969939285930133831716) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 5637505048) (lf 1564833) (lf 1564833)) (node (lf 15503909071) (lf 1117004865827602496) (lf 15503909071) (lf 15503909071)) (node (lf 68727060930637) (lf 7748371176069194350600) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 7969939296925250109496) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 7969939306820854759498) (lf 1335431)) (node (lf 319523) (lf 1135007169977434136) (lf 319523) (lf 319523)) (node (lf 14564270217) (lf 7600977402648716738632) (lf 14564270217) (lf 14564270217)) (node (lf 1135039063399416012) (lf 7231925392399170682888) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10403029131) (lf 3342709) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 819740898383806492) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553901283135817486237712) (lf 9150566962934502342742) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 7748461250260765179916) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 963865988708352046) (lf 1812111379) (lf 1812111379)) (node (lf 16443154581) (lf 1080966172666970156) (lf 16443154581) (lf 16443154581)) (node (lf 12765696389844703002698) (lf 860288694903832612) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980599029) (lf 1098959680724140052) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627475) (lf 810727102059282448) (lf 12550627475) (lf 12550627475)) (node (lf 16980025501) (lf 9150566944242804670516) (lf 16980025501) (lf 16980025501)) (node (lf 16443547845) (lf 115455096930384) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 9002893904764476096550) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 963880277192015896) (lf 1368103) (lf 1368103)) (node (lf 1053962173398221003) (lf 8043744296414825070664) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8855513644349823500462) (lf 8707745983091911983112) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1425552) (lf 7527172387765978988572) (lf 1425552) (lf 1425552)) (node (lf 133055538421906) (lf 115461539487826) (lf 133055538421906) (lf 133055538421906)) (node (lf 8658034805) (lf 1062926485121794060) (lf 8658034805) (lf 8658034805))) (node (node (lf 1220629) (lf 918844286085726280) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1135017065582231596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980336845) (lf 1098968476817285156) (lf 16980336845) (lf 16980336845)) (node (lf 1056863) (lf 7231889378995314442276) (lf 1056863) (lf 1056863))) (node (node (lf 10537361557) (lf 927820693713305616) (lf 10537361557) (lf 10537361557)) (node (lf 1441222253865320504) (lf 9298077847537477845046) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 8121016393) (lf 6051162634893771505672) (lf 8121016393) (lf 8121016393)) (node (lf 3522845) (lf 1062942977796210730) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 1135020364117164056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124496039062568972) (lf 1117004865827668044) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662515) (lf 666609716033650700) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 95668450738200) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 7896134290838605381660) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856315822102) (lf 972852292678778888) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1121531563521802424) (lf 8707601874500905631764) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 98966046916740) (lf 963883580894396494) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543157) (lf 1135024762163740716) (lf 4362543157) (lf 4362543157)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 9002839860469435924516) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 85767544340504) (lf 778273) (lf 778273)) (node (lf 125907840311429) (lf 927851479636181056) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040960235) (lf 666607517010395144) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 7453367412465659838520) (lf 3326251) (lf 3326251)))) (node (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (node (lf 32438747488267) (lf 819740897712635932) (lf 32438747488267) (lf 32438747488267)) (node (lf 16040714443) (lf 8043744299713359953998) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187076642734132) (lf 6789149493632830849036) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 44531361882121) (lf 98966985670700) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 918829986595848236) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106505241) (lf 1062926485121916940) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846315707) (lf 7453313349478921994260) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 819734300642705424) (lf 31337759285257) (lf 31337759285257)) (node (lf 16644513972) (lf 98961684168756) (lf 16644513972) (lf 16644513972)) (node (lf 1990819) (lf 101161445752888) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 9002983975657512042532) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 136347495268376) (lf 1237135) (lf 1237135)) (node (lf 126457663258758) (lf 1117005965339246656) (lf 126457663258758) (lf 126457663258758)) (node (lf 68726792233005) (lf 6272640657369000624136) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359035) (lf 9002983986652628320312) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p34003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ffc2c1908f1eb6168c7f290af212e421440d878520a2220c7f680ad01463ed475085db053a4242831c221044642fc7da50518f12423c7ad85a31fca42bc828877f20c541462d18fe5078a1e2400a90591ffe15cc40b908120a1418e82c8fff0bb21e248478f5b0b463f9485783c5011e008400d85710ada208c421842f085a146c23b8403097e13642d18fe5078a15cc2b88ff720f21324257812902463f2c8318f04a11f17c43c49059045a16948479049883a1764824844d1fe1423e2f89059045a16943c4908d1ffe160c7f680a31d4200d41328f9321161f5c3bf87cb214a433c1788fcaa1171e247f680ad1f6a176c846821d011e006c2b9856d05061e96154825c8f1341647ff8063211e3d6c86287a51fca1e248598f9290930f1c2ec856a8f1341647ff80630ae6423c7ad90c50f4a3f9485b8f050072166c7fe821d0b0615bc2b6908b04ba3ed415485db053608c43e587cf0efe1e243eb828301363fb42308848a1a3194c32a8ff702763f2a424c849088942de8478f5b00c615cc2b68d8104ca3e4c12e82b5216d433e10e8035053e08c2865c5d90c0543162b982fb05e23c147e58041025e009a3d2c7a5089241647ff856f218a1f2c3bf8843219600fc0208ea11e0a114c26a8fed20ee1112865d0c50fa21e3440f908f1eb600f41e2806320b23ffc2c18573004e432c78284d5212e0f52865c11b0fa21e3440f87cb0efe210c1e290591ffe160c09781311f963fdc32a84c9095e0f5426c90caa18b1e94224908f1eb600f410e80630b0608c48458fb505323a8401f811301a91e968478f5b007a0f1410e806320b23ffc3d2803f00823a847829081103e1e343e8907b0532431a3d2d08f1eb600f403190591ffe160c2b9802721a2207440f87890f1a1e943e890c5218f422c7da50c5807a431c08d8d8105323a8486281131e0a034417d84d503560542863c21d046241ec1788f05025e3f2a847c0630ae6010c013859d1ffa168c7f290591ffe160c8638ea108ba00dc84790d1219e08d2868c3c521020f5c78284c902623fda867c2e70b463f942ce8ffd08ba15cc021802702363ffc2c1856f102e206c3bf87850fda220c1818fcb044619541688381052a3ed4866c5db053a180a865c56d21931014200508f8b3a423c7fe50c780c6044c0218082a18b07340e9812d02160342828d0511e09430e2ce859b1eb600f47f250c18722081285fd0a11f9542f61e986072177206c85cc8a1110507360e6811101a142d60e681c3040942ce2d182651eb542b62d18f5aa15715cc2b78292a0b316647fe90ab215a41642d08f5b0b3e3f9401e821d0b323ff42c185730ada3604859823105ce09941388f931c620184845825f04ba3ed415a90b71e0a0bbc7e583372172009c09b90b5040942e62ed83c50b0615cc2b88017007e0b8c750838108ba025414283d32127424c3eb50b78ae60104013812d216b045c04150b3a0b216847ad85991ffa15cc2b7829b1f6a0a4c15790b184ca3e4a845c5730ada099484550598b423d6c2cf8fe5007a0f142cc8ffd0b0642bc82c909707a541662d08f5b0b323ff4846808f003608742b9856d102e1dfc3eb82651f26097415782a920b23ed2857c45108ba3fb40518ea0a1571f443c6881f0b423d6c2cf8fe5007a0f142c190ad21560f4a856c59f212e3f92855c4571fe1212642484cd2153149c7fb4849909241da853c789113619f2852c21d0b0615cc2b8856d1b0241ec1188f0504e20994173804f025e38c47c982e305c2018419b825d071a009c077820503920562851c6b702ea0d0a850c5730ae20c0c1c582e2a13f0a7414c8ffd0b3a3d6a84ec5cd0c05426e7fb90998a4e12fa84bc4091fe142564119093915a205a848c603211f19147f8508b9f260abc12e50498b363ff42d18f5b211a160c2b6808f078e3fc4322908b0c064124216508d85360a7c7da80a11d41422e00d908988ee0ffa843c823115a1f2a842c3c521023c14010801507a600dc750908383aa056a840c593007613541eb507f88de0fa283ec4cd0246054283dc59505f608c283cc6b702ea13ca83bc51b0a4e3fdc1e48653024612c283ac88b0f4941ce41188ad0f21182602583e482c71ec443788a882bb058c00b815c811b0284068408b811a004c04546058c1215743025071825a0562837c5ef015a110a836c31d061e3c22835c0a1055e0a4a096c12d02560812834c4f10d71419e3f688ad112d419631e8484a0c70c24170488d91822232830c8ad10453d062ed85d91e81417e45687d6a0bb0c441bf505b85ce058282cc5db0505415e1129050a0ab1e24424505388da0fa243cc78110f1414618d8234862b089418a8234a09f209c4508846a09b20ac3ee504b8c0e412641188ad10fd411e2cf83e8a08b089411a5043825e0582415c78d105508e611282388fdf1fbc3ecc8a10fb14106112823ca07f04c40b0479f91261e7a311c16f02e6009a30fc6230ade187a458c17102da009a34cc06d04bd07ae0f581e30dda0e2438a86938ffe230445843c3875e0f0a1a8c0b302050d3e34c85710d250d2e1a5834f06d20d44507434f86962ebc1a78a3486970d8c1a58361143940f681e8fef08ba3f7a81ec45508a63f9a81dc06500d2081281cc04702c140de81b9039005600bc72c5039a06e374401a8dbca06f00b401980391b7d) (ReplayFast.packedGroup 6 0x3b967728f9ea2670ac40528292a2631e9c44e50538b36414a806c60b0c221602790c06d0b72100a787c0f301de009a1eac3c507a93c36892864e9dd33ba426284d3099e3c32774cee9099a13247874ee99e4213548064a119dd20dac5084f9b86d60d4c4ea4ee9944e0d645d24ee59dca3ba426a8f9a9dcb13342648ee4a25f0894021910d0ada08e2896c20d032206d2895c1a501ce08123dfc8150f7d44a60ca86f30952148a893c04507cd4496317862d0b01229645388a4941f0dc41ad836d141d448e0208082a1bb168c86e50158fda205a808cf13202a131c8085121878a00ec0a790e307a92ebe3349120943b2ebc50e4f9f9dda3e9c2658f9ea24304ec25e48238ee6208c88fd10b0b0114860c984a90a4144762f78580a0ff012c83f511b8086446603080828fbf201c3ef511788c20fa25d7c36b06b22eba88ac05107d1287650e83531469444e09884bea223442c886510f803a020a886c06104bd442e2db85b30ec10b3e11182cea2132d742548b62a20f04c425e48238ee6208a508ca1106a6289a882c59d0471440e0208088a2030d140b8808881bb037415650ff8bde02b414a50f5a1ea0a1287ec63b0c6e16021e8c3c507a10a161108095050943ee3bd8558a1f326bc55f80b31661424e14e9092a1a72e845cf90d3174543de208858907a943d682f8790a1e71d543a686e0a1e30edc32d865f073143be01b90eaa1db088404d8284847b089411e50eb8b1e0f5a849c45d0b1e176c1e28221012a00dc142909307ad207e436881e8477168c028823a8f4f21b43d34235809208d2874c3710cf508f6024823ca1cf166439a8690a1cb1cdc1a750e390421ea640387a8a1c31d5c3a690df8b3a193a86ec0510471436e2ba85770e0d43662b785710e0d1a662dc8698a1af052c0da42578eb21d5c12b82baa1ab03b424250d38ece1bac2fb87150c92434645988b5111d431e3b483c0a15b089419090aca18b0f1422b858f07a5430e04a8788a17f16442ed8221012a433c141905f0f9542de3f687a2a1671bd43b88760814f0aec05380f7088542be04d82828fdb22b43f650ad809a08ea854c0ed02310cae1d9832aa14b00c41e950a180ce03dc201425d844e01b415b825ca13f0cbc34c509ba00e117475e50918146110225bc4b718f1423e3118027032e08123f5c8c10fd542360fb820302311ede45a87b6911b223441846f58dee036e37a858081af035c00a80daa03b089c12e50038146110a34cc2270d313ace759900920ca400a759ceb308a6114475f4eb3a03a1174759508b9c72392c2288e42a10b078c082507783261492832c45508a23aa2831c0f720c941660518444a0a3012411c5049808e04b401348838de606541c34849876e1c0c411c62d0ec11f5e1db87050ec11e9617984d5024205423c6c36b06b22e9a3bfc113010515a60978286805715a4718802b10450a1e02381d302b100ae2b48e310b4600ac1358f930ada01b42118400805715a471885a31fca10443c6802b1fda0f1c2c1859d1ffa11441e988170efe210c3eb85d920b23ffc2b985710ada360426c88491106412417182e1070205d435b834500da42847da809b20c61e94143504986062122441c11b21a204ec7fb84c9095d21262b48e310b463f94208878d00563fb41e385830b3a3ff422883d3102e1dfc43890591ffe15cc2b68d811f96428c1118655109216ac34c8f928dc71bec3b046df8dc61d3c36f479583b203623c6c031005e42b47f2402b8ad238c401583c50f1900ae2b48e3100561e364418fe48f0b42e43e6478190a223043d5402ba0b23ffc3ca802b0ad238c4208878510321e0441c88170efe210c1e590490a36149c83b8ff71e0a194c258811b02523f2c8288ff10846308422b878ca0a3119c2a085a5009a0c240b05049805615a4718856f088a111c224846708d211dc7fe8ff11d4203fc322849e8f2b13542648f051fee04c484847858b0615bc1e983d5089213248548444805715a471890591ffe160c01080a31d4200ac8248fe5078a10443c2909107a91e162b48e310f0a1e367fe859d10451e1640d87850f2a15a471880a31d4202b47da909f011e1e32824c5691c62220e2d1882384e23d6a3c6cff10f1300ac22d80ff017d15a682c8fff0f12414432a8fcb0ad23f942d1859b1eb63ff4846878d1fda028c7508035214a1f2c3bf87d7211642c23c6c7890ad23f942cd90491ff915a682c8fff20a215a42b287890042160c4118fed015a028c8488fb51d42427c7f8845908121e341e78ffd103619143c288830c05208e411905b88963fc2411c78920b23ffc82886531fee15a42b2808f0042160c2b89097210a205c3bf8823085e146c25f5051a0b641447fe859b1fca423c3c450918ae2132484d508fa11e3a8422c8ff0a11f112400a811303b2036a82dd0511ffa166c7f283c50b3a3d6c10e8789011e008400d90591ffe160c2b69097210a205c3bf882310e21e3475080a301423fb47da85dd0ad610bc21685ab0a3611dc7c984030ae615c42b6825f097e41e23c6c58320b23ffc3c4859b1fca425c842881f0f1a1f4440d87850f2a16747ad90c30036416c7f690c7102e1dfc3eb859d1eb60874047801b0ae615b414c85dd04ca0a0c3d28f92a0b708740478021002a02b47da8299018641ec11881ab20b63c12828c78920b2)) (q (ReplayFast.packedGroup 6 0x2e0c1d58ba30a8a2e3c29e8b9f0dd61da458485ff0e2a22f44098a0d17230dac1df4b8b8b360f824d0c169031524ae3b483c28f5b1ce432741878f5a061a494c59d046d1d0e03d810689c316e4200410989c2151408446e983f60462084c1090eea0eaa270cb8f02121d8c5d0877517462e0c2fb84e11342084c24b83c31016203c445889122d113865d081090ec61d443a98b8f0eea13843a1912917422e8c2fb853d21a6189c3748b908e872e8408487630ea21d4c5c7877509c22e8c2fb848909262e445c586e981da121421283eb173a14f45cf8b970dd612a438a851f0b8b201c45d44e197062e8c2fb892b12522a741d29111101a202c40788551116224438c87150e821d0c37486eb0dce19245cf84970912124c2de85c5034e26845c88b8b10e208640768897040a0fac33d8165173a137c26284e0a2df0a7c86787850c0d04260848543021245b62a283aaa2a705140da47b3830e1ecc43551298b9a2e2a084c10922a62e2a888c20d22d504265c78ba1222204242a38a9c821344a44d0820b016a125c084879f101e2e0c8b5c76f078504260848077141944a68948a0ca2230eac5069111170545a638a87430c91459e319864e9f3f1e84408418d9f3e151c0c6516587860a9c3f2880ea2c7010c82051618146036244ac8131129456e3be8816831b283454e915b17163e7c03e818d06d62e0a8afc0b90bf60a9a0c6c2090a762e5c5cf81450a0a064c0c6915d836a1eb63db87aca2b72a7450682091f3e44a44d08b8322b220443de82090a862e5c5c78145016a06ea8acc36b077944a610482190ab213d4288853b172e2e745cf814502d2064c25481b50f721ed442a886509ba1d0429150f78f6220427cfd129141a01f41d58ba317060dfc3b4836b042222bc408880b100e222c87b823b046e41142d08043009a38d47158f9f1bb1455e2548522a2ab20c43cd51538b9a2e82156c6290559454682a881ca29f1bac2915129941a0eac5c18b8b22232e8c3b4821106d60f044088807101a1ebc10b910109ea14445cb8b9d02d2062c03780771342076429e854521522e7c5c78b910dd612a4213851ea203085c2ac50f79746076429e81d70a8a39bc5cf8ed3069e2e5c5c786eb1ebe1c5426684550a3d43be3ef87c8a1d701dc0598108a18f02940568484a187017402f8204a17f1e2c3e347e98e2a1fa445e50bd83de21d2857c03f01a2429600d8082a0f7164c89d50778c62193a835c6eb10dd419606f8106a023010c8224a1d9ba213346fe4a0f827619a41714823844e208a463c3c5217923161dc91009187089c88848c19dd24042290c54d0a410d461058350917f153489448b588ba43ba1dac03121ed03761da80dc9167283c50e48af875e431a456c3c521d5229e14f90be91430f14852489b8bba42ba449c29d218521be2a6907690db00e483d4869889a41920e6c03f03991e9601d87a4902b08a4835428384420a0a218c3c708610cb61d9832c855b0ed4156442d878e10b2118c21d04610b4611182d087830ebc1e043bf875e0efa1dec3af07790f4e1e283d2879f0f141e743d7878a0f5a257c3c9095d12ae1e484aa89670f2425944ad879212b2292c54d0a4911ee2a8847a8a3f153428f47c5902a1f12409c81510251ff640a87fc8fd320543f447b3902a1eca0f7c86f03dd1ef643787bc905f21bc417483590de20d2403c86f10d11e8643787a08f6321bc3d84011900e00423e9c8070fa51e6640387988fe7201c3f9478b90da1e2a430c86d10c120fe436883e8f2f21b43cb484b90da212a448c89311211f9644987e48fab224c3ea484f914e213a42ac8a710a9222e45a88b290cf22d44334801916a20023f1c8b50fc521ce46088728f1f23043c7486591822192428c8c110a120c646088308fff23043ff47f591821fd2444c88b1135217e445885e9077228441d48279142209a315c8af0c55216e457885a907322bc41c4871915a21c23bec8ad0ef9210e45688428e97231c3a5487791861d2a43ac8c50e9521ce45f874a8c572224315456b90e615aa438c8710ad51f2643b856a8f8f21d42b541ef8f8e07ba3e2c7c903dd1f063e281ee8f1f1f040f740118f1e00423c5c78b00211e1e3c380108f071e0c008477d8efa0042899c04f07d10e1e1d8838687130ec41c445238a9a148a26ec54f09b913862a784e089b7153c26d44df8a9e137a23ec55108f910ae1e3842a885f0f1c2174429878e10a2258c3c9096144761149132a21b089c88650ed8452447284fc5b9213d08d6112823484af177487640f381e6095a840c3c52101433e2c890ce91070ec44414315809a0c5215dc3bb057508de1128236851f08a4147429384520a4a148c22905210d061dc8340868b0ee41a2434787720d1a1ccc3b70731097e113825e84b7089c12d429584520a5216ec22b05b90b8611582e084b3089c12c433f87720cfa1a1c3b906850b9611582e485bf08ac16f42e384560b8a14bc229052d45362ce9050a1ff08a487f50ad8b4242b211dc2250475428e1dc90a2a297013c8235149916a22cc38950b7859e42dc0a8514780ca40728a2c1d702b91ebe45387aea28719147ab425d8b7209723e1c7c303dd450601d83d490af21bc42b47f7914e1fda89fd067059d44f689b867aa27719ec89cc3d5226f207c44e5135824244827cfc4d5172d) (ReplayFast.packedGroup 6 0x35641bb8d0709aa2c9a92cc281248b07646a0c3b70e6e0e9a140cd410502352458b8d1920a601149294d419aaa33ac3af87531a82353c327864508b62fd2910c6c109a619ea6a0d22b162e34642c582ed05ce0ddc683803904621f3485c84492442180a140cceb24b2350458b8d190b160bb417383771a0e00e411887cd21721f443cb87a7249e0edc1dd8afb16360a049228d5524b611242298d4d0e72178c1d38621035616640a884d51ab1496e58b8d190b160ddc683803905da0b9c11887d10f2e1f3485c92591a820edc58d83bb15f60a049228d55103e42049168d5903561cd41d35245876e117430392452459496658b8d190b160bb417383771a0e00e411887cd21721f443cb83b7077645f4148828f1aaa174c047845d0186181c922c1ab2489495e2cf907e9a0f341c17683112261495632782c0a263351c58b826f1a310dde58b8d1906ee350414c8ceb077644c492a447188e20fa292acb171a32494e1388cce86ef2c5c68c8b6f22fa0dda928c65d0d1d490632a92411a85493e09181211aa2350c926c3b70772492e09d866905c949262f18618a48f01141f252458e120e9a921c04b07d149061db83b90ca2194c172813b1aa148ae2ed922b1a8148f623883e4a46f30641ae8bac962f48cc58b521b8b4208e2898c113057d2dbe1db83bb24352c5e91b8d4705da0edc3a9875d07760c746ac8b1722621b6c3618bd316de09e46a0923585220a3c2b78015047144c667582ed0636341c019831d1ab20c0c6a192371a8e0b9c2c3913109aa48d258bc2ed063a356491b8d47077248f492086c306a62c5a920d2371a8e0ee491fcb2d06b62c2a91ec2ed063a48dc91dc7530eba1b6a91ccb2d06aa2c5a91bc30f05d948d686e8d48a4671d7c3a983bb05824534327517d876e0eec8be51318caa048489882cf0fe21fb43d38897029e0dbc33d513186ae0d5489850e98caa048491982cf0fe21fb43d3889721d2053a919c35906b644c60a791310cf548c60e983a0847b168c11e522f8cbe0b7a916c095018548ae1db83bb0ba6176414b80ad1a994896242840286f30ee436a8378a44319146a7521d876e0e8a90dc0a1051d48662cd921588da0f825bcc59f224d2dde271910696d7167c581c421224d0bb61768d43242a2c0a176c2ed1a320ee490e8b0387720eec90d8b6b076e2ddc1768d19160609e46a08291051e179405083779aaa0a7c67542eda346487c6a1823b1a9248ac90d83b91ab20bb46839225007613541bb8b790caa0b3c3f887ed0f4e225c0a7867b06de486290fc3b707720b7c16e8571002e41021bbd21505e6350a176cd59076e0ee48e292211a860bb46a3921f06ed48ae2c585891a3208ec6a4521b87720dd490d52298caa19ea913c735074548961db83b90236048416e8d42a437486c6a3835306b2280a911c3b906e948866ac83b9243e04241bb86c31a8d487e3a983b90eba0dd436d521ba42a350c1dc921b1a3248761749218a43748546a183b9243635641769218a43748546a183b9215a341c175921986ea351a90bc0430b42410290ac3b707720b7c16e91c50ae2197c00b8d072082356417d8d18a4270ee41dd91f780c209628c4c50123ed1fd63fa8808973b1dbc1098b9c8ccf199c8c452118dda1c52907c0b5041606da906c59f0c11482e10c90faa4131df43d1814ea40f07e429b52058ef21b72901c0e701d2009a900c35123ff3e7c1e051fd8d6a0d1a8fdc2190ab147e6352816b065947de0b486a109b947d6458802705aa0d0a824c0a1045241228f9c35d02ce1a8c19651f18d821b1c80051ef8bf21c628f6c6a10d9147ae09c8135040947a62fd85f716d1479e50085f713f947962fd8a76a3c704b4020815aa3c308443b48361078145de3b486eb22ed477e1db819b0409477603c9192a3570a4c31a91aaa3b705dc10251d99002202a8ebc0a123ab179414951d38326435a0c6c20b0f421ef40c651d1807e03423e0c7c10f5e06128e7c5990d21473603c818aa39717b414a51c98dd61c523dcc7b90375471e0b6833ea38b04bc16e5155a2aa041a8e1c7bf036d2e3e0c886ed171e06da437c6eb10de171438a51c18f7e1c4a8dfc04701a146f601b83d3237702fc8dcc799104146de43c881882bf04b40af51b58082430c01351b384de38d28d8d0c3010546be02283e2a35b1ebc40683c0a35717bc24251a98b6a10028d3c6150c9d4696020815ea347168411b51a19bea467e1328e04a33b05140d94525900e14928cdc20f00ee041a8ccc3c3036e465e3de8810a32b42141ea41998196423a0cbc1970332009a8c9c16703154646102833705752236446847aa31f1e64443518d8d5e1d828c5c4270c5211ea8c4c6630ec1461e0269040a30b20ac3e35183806e030a8c0c75b057545fe0c886ed071145f62f28290a2f7167c1f351798ed245de1e191758e2a45ce445880aa2e320d443a516990f22202894c04b07c5434e0c587af0f3942163e988209d1f1bcc21385249d1b0f0487b818a974722c41a24ba18e0a14da5cfc6a502d6137a5cec3c31f3e04123dcc7b90f5e06225cbc8650f692e3e38a87bf8f7e22f25c1c29f1d192c260ca86f307112a76747829f1f852836030901c831b42140db410982121dec0c68a0d1706151c54e820d0a8614ec5c78b9f1612064c05c81b70f6e202c13783bc941b))) (q (q (ReplayFast.packedGroup 6 0x9cc32981230ae215b494892a5253e0b8c951832f1ead4a962b8856d05c2097c951c2fd1e5d4a7e1358273253e1f74950c84b25354a7e1c08285253e0cbc80e82af1e794a7e1c08f39050a0e2c79642858bb60a74142529d8ca6048c94dc4af253313642004e6b9cd609c4139826b1cde39a494bc32f04bd4a5617e82e09cdb09ac7344e6b9cd60bcc17d8e6c9cd7194c09183c904d609c47348e6d1cf2097c80e8223064a0abc1678e6b0fda1fcc2ed88970f92170433d51b3a366373c949c2711cf546ce8d98f8104e2395a8d9c1230ae215bc2c18029002e00549498dfd053e383486787cb0fa21f3442187a7217205440d591b31c5248c428d84450a96391c38485d908aa181a8d9cdfd252a0bf48d95295a52e2e32706c2ef1c524a541328e0ca52f116c726529585ce0bd4170832f1c694a4e94882711ee94a4622d8417184110b622a842ca51f0cbc170528d8f52053a944c6530246087414f82fb10da1f2c3e78843111212bc33d84d90d761462943c3fb0806018c2115285807a08c2825c0970bb21154825842ca48b0c7c1db81d724894a0e2939112a4bf0edc92f5227876e0c4c9134183a4ee060a936c313069d498e10f8247049242fa872c3130daa4392927c20d233148c60949230a48b1cdc1d252318cae12c2911c7332263166434b50b78bc61882697c8131155347623491309a370b44673c7f30f91332e36488ab10260f0250bc76d0781227e293927f097d060e14b8d210306347c68e922319ce285c1db82e706220c4c6818d3d024200ec32a8ccb113a1e9c0a881ab113e0e9a665c5932511227e69e86550b2600ec09082e7078a339c65a8281075a1c2433e8b6f112e227444f8d1b0fda1e9c16782d102a2053c0b383830412016c3c787b5036d016e10f809900b6004250bd28506220c4c68184d51a790de618883788307339c0c19287199634bc942839f216e0c7c50b50b786920c8c83ac0471a7304c40ad4ccb89921cdc69e4ba98ade2dee2bd868e942f340c26a92451a79269693d868e83073474140832719ce060c2af858f0b2634e469e89a505d6285c68149a5876e1cd41d183a7063e06ac6818121007642da0c1cd1d05020c9c67383b90306340c50b89a516f62ea41b7831f1a3a285c1408327008e34f432a867b03a6225c0ad87ed02360b3a50bc3b705ce48c24d2c281064e0ee450b41839a3a0a041938ce7024200ec17592630306053c8909075103a0f5c69583b9092a26920c1cce7030605fc6998ccb007e018c20f924ea43f138c2004297a4ee487c6739285052e0c1c69e52638502044c1338ccaa49f05fc0428cca9ad7227440f9080852f49dc926921f1ad6339c94282e71a420a5c9318d03076e0ee417280170236008469784c90ca649b4927867aa4db00ec264889d0f4e207c0a890810356349622480d8852f493469784c90ca60b9c1e2857b052e346c9418d3924da11cc947867d112e210c258851b20b234942ee928ca51f11cc384927aa51b0a0410f928b8b5621c2941d28324db49b49455283a5064a2e1828d02a50715ec9268d2f0992194c1739283113a4a2633e8709250d4a0e3299282a50f0edc92d5285876e07641d05283903e4a0c2249080a507132c425881f0962420428d845120b2349290fc303243d363e1db83b90cbe0c2c16f4309876e0ee418491c49ad7161c93b8589058e34846b5830b1b1d4a062ed8602a4ff005c01080d2a4fb1ce4310527b8ae215ec3104297876e0eec14b5083808e420a93cc6c30cf549de132828099d711ac67547858f0a180a93ac5a320a1493e35d924ea4e7197425e52718cba1602937c0f901a549b609081231a3a4934697526b86ba0dbc58552698aea1882933c0130471341e2c585891a410a066838280a4cb1664347857b0c31498e1db83b9025e0b92930c16923da49660b18188a4a71664399868ea49f0ee4459837d1a3d4906444867aa45f149c25c513589aa44d26b5c3b70772363c9178d6a852f028414b522b812a02fa893c5270889427640f90b9213a0f4a6acc3b7077635562f780ad052d21d642b88749aa711343014d518bb621c26a7c3b9116535362ee842c9a33161c1798d189a9325fc1ab89809a3319549104d0787720eec2dc825a99d7178c82c42818502341a58bc41d224d165600d80d286ef018c04442ed8f961f443e690610f2e42e421680bf0922180a140cd4f05020bb46ac84d51a92354c2cd8d55245615bc1bb92610f9a42e42668d51162e34642ca86450c06112422d844d19d63534898c52720b1354e14082ed1ab213546a484d31aa62c5c68c8b0324a50bb617683132261351e2718d4380c61002667c09b0bba10ba5e2c09701850a069278b171a3200e414082ed05ce0ee493087cb0fa21f3c3f687a7111205440a792631a8635641898d4703060d541b78d53178a1a2c6674d438502083417682e7248219f433d876906de0f046a3880d05fa1fdc6a191f3059d333e92c8ccf24c62c5c68c803924c21f4440f8b031a920f542048d4ea4b32c5c68c8039249e0bb4173925924c1498e58b858b1a3149861bb8b171a3200e417682e70b1608c292fc73924b707641d352598fa21e9c0a7817f0626351a140c281162e34642c582ed05ce0ddc683803904621f3c44492591ab24904910925b1aa6352492ec04b08de106c1f1525ba4b2) (ReplayFast.packedGroup 6 0x47ba8eec20f23b9230e90988c2814f0eec0535323899e4c8a951c59725454bbe2cc92eea54b00dc952513f85e644fa371c3b70dc537b610e8dec8d7b161435e518b81ca462a747c1951d1d45661079158a653165c9945325853a4c92995c20d125522d61e288b4876b0f141da489b8442226a436c21d10d94ca601e83d29e770e8c1d5819b07313b3e11282271e763b3c26a8f30a58316249605327809611948b05325812a176c14153238b26103c1ea4161809a075c18d8160a64301042cf841d07cd4c7e031841f22050c0632f83010d290cae351832aa63b1d6c3ab866b22494c6e03583fca633179c22353178b620ffa98ac06704093f5e10a80e90409229e70a8dc71c96229c6fa47cf8f9e0bbc17d8fd68f9f1f3c78f53138cce0b8a988c0ed04094c3e1088188a61b089c2dc86f492f30834109821112f14c2e985930d16fe050c516530d82960514501530b93ae2a5c0a48ab4a61318d42c053078bf21d9c324530581be1244313847ca607197c3475301815614b422252a3807a4a8a97fc0a105294bf63b886d88a4b1bac8e491771176076c29252fb842a033c85451158b46445297cc655059d4bde2d0831d046d4bd62cc85e525dd4bce189837ea27f048432a913f1a314ab62d092aca5e3168c02892d6a42f0c7490b52ef8e6a186a976c29f0d7946fe0e991bea5d7173c33d52e9880a0f9a973c04304714b962028088a2c7133433d4e1b8fda088c43882d10ba6386a89dc30f0475170601d83d5102e1fb409082cf23e644822adc55b0ac6170c2e0913a861716841859162811b011c0e9808ca5c7028414952e18bca205296fc1d302b94b76030877f807e1dfa91ec59b009648f296dc04b07cd4b6602492d0a5af106c1f34d51844216146a852d5863608d2969c2e107314b461879044a59f012490d52cd8252195c68d52cb804200540ad52c990421e6491552c785ce0572962d1b901850c361868818a587418421652c18822228295fc1d7257b0c440ae52bb8cae0c9c1675057809a415a95cc31107554ade2f28294a56b46e41e95171a2e211f2959c0412563018404452af8bca186a186c8790ba104be32f812f061a0b8a942c59725094ab618b823688e3012c2cd84708f0f41543c352ab8ade0a52853d0a7103949a62b69268a55311b4953c59b22654a9622983d6a5470f5c8429284a51b4a3441052a1815a17bc22340e380360342070c0e101c61df294fd1730e214a7642d8818a53745cc38952998b3a4a5e1878236a527010c88251878b3a0c6c8c3529180c60ff2270c06d09c148863bb86e08dc71dcc37151b3a3d612f270dc381052937b614f886c9baf0a6470d47ef85a21fbc1424dd19bae0bc41798dd09baf375c17d8dec85db025c2ec82ec8f47210c3d150898eee3db636c8f4f8eb6193a735c7390745391e39c8dce9bbb145c87d4dd58d82142a6e9c5e324f9373e2f286208dd308643744d37855e475250ec5e308851e263bd864e8be717bc22241eb80960114028804f002e0054009856d0b0615bc2b8859f0b360f7c1ee81eb0be613343c48e57143a373c706829f219e1f3485c8d370aca39346dec45b0c8a180a69bd0cf0f9a42e43e58843053e048c72686bd1c8e111428d929909651e260098015002e17cc3c48d369a7b0abc80e4d37899a4a4a3c4c013002a005c2f984c7099a15bc1388f811efe1e2414e8f4905260abc1358f3a8f1334f42b785830ada1e247b684450a5609cc1358f5f1bba3cea3c4c7890f32221c35e8f748f13025c3c48f749a07025c22a80be8fbf005414945f38ada0f243ef8de51ba2379c6de86530be609946e9901d05520abc4538dd48fbf15bc2c1856d1a6e1f7c6818e5984e23b82681c56f0ada13141388ed71dba11142958d0304e609ac7698ecf1bbb097c80e82b7066624f62a987608fbf22741388ee10ca61f7c830882b10fe11542ec83c9127a1f1c2d58ecf1bba1af476c4ddd853a3b446a9c2af052524f649e84171db11f7e844842c8d7b17643228d5283d700a400b801503d61af43ef8d3784e239623efc7df113b09c476f47dfa52209c476c47cf85e23bda216c0970bb210b235ec5710ade160c1e48de51ba2379c6de829f0ca617cc86787cb0fa21f3c82f88430f2e222433e867b0e121b0c6ec86bd1bae48c428d84450a9637740d5809708aa030a35ec2fd05c60e041c582851ba917ce10e85710b060b9c17882f71bae376417082e3065e0e041c58dd31baa16ac2ed90ef050907ae2b885830ada00a400b8013024646cc32981eb0be637ec6df929b109a210c3ef88970d7a0b9c1798ded05c60e041c582851bd51af66fd8653244237e42a98df508b6191462e864f0c620ffa2f9c65302460f242f98dcd25360bec10e884d20aa210c3e9889710da19f433d85c10bea15aa2f9c2fb043a194c94e884d10861ea43e9889720fa21b433d85cf017230820f5c5830ada39ac94b82710ca6048c2c1856d03d61af417992a10be51af69488f4c8be72274329867b03d619f4948812307924a6c82a8f4d044617042e7856b0be630820f5c65302460f2469d8d371e9e0bcc95182cf05a24a7c44e867d0cf61d9437686bd253a21343d4907d029e06bc0d681790e2a22dc45d87f703de07ac02d86c306594a8e3f8929f90964a7294bc56d04e209cc135929f1eba4a5c79c529f84d6)) (q (ReplayFast.packedGroup 6 0x37ea81ac5e928152a7614d8a9ca06740cc8099017098a403a819d0350986133c8195035a06a1324817545f8076135483d499f8cd2267aa2ec7370645516e7d7829b1ea54e8e62593a314854f7e34685a489fb0ec49ef44f789ee13f2a2ccb3309122cc29a1d34309261234567534395ae121c57152398eda0644927516b8ede17ec8b58648a1d748e49a189fe954f051487549d593aa2a9aa2bc21106de509aa29cbf717fe30646048c1728a6304424484a9204951563af9423a3d612ea4eac36f13a9310600c802301b113f627e9423187613ec620545397ee30642fd8b2ca83b0e74a0e537d8ebe4df2a28c211041a2762a0ec75f0c724e3406c935b002e50729fdc7570eb64feaa27c35706de284aa26c76f0c914676104919ca89711cc08c54498ea21d6ca23c6890db545ae44a916aa88b032406688b0a88707cc0ff8118a88327c40a28b348f7f1bb40c887158f7e1c52553caa706aa279aa1fc211041a279aa1ec4531fd53a3e3b48e8f0b8a48428eec50923b947b616b90a282c705a40b191eca87717dc90846938d2645faa1cc3f10b0106ee0a181baa86f1b047fa54359fe21b0c81554338bbe1862a18c88b0e1d135e0a4867509ad267e09d84be92fb25f44cf89ad06d226024cfc36106c6262a4bec109133e0dbc4be4d49807e02124d3c9a71a920dbc1ae89a2934f26b44c58355134d50be00c802301a516560098594a85b1464905542b8f2e02fa4eac9d706ae2752a14c1750a314e3e099938ea84f1dbc1e054258b62100a91bca1b06ae28ca5e7cbcf246d508e2838501186913f651e8a3f09f2291227bc4f709fe14242828c8e89ef13f453384f714d950867248411200d4dbe01082e297034dbc5c0541f8b620feaa0ec1a9262106ee69791970375506e2f38442a7af08349eb5419813e027410253c38ebe4ffc9e190c0a82f019c1ff54158bd20a4aa09c0a9040950461818398837b06f406c540f8afe12faa06c013003603629e9c17527a60d1aa05c39d0521502606c802102b52fee5fd8bef090e2f82a03c35d27e550163b6836f03c1500e1b794028d271a4c90854038a0e4fd2a00c01b07fd4ffe2f4829090af215c40841e1828a07823dcc1450f714ff65f08145155d05de02f8176a7e71d949f953d58a0e4f529f9c2090a0e051433793f2a7f71a1433553f9803e0ffa697c20d078122be10688af1a5e4f729fbc14303c14f7e2a88e8f0de64f7a0f0c20903c20f029fac145042222bc0f0c80d10221ebc3de81e0a7e7059c3519258a7e309dc1cc53ef86c204229f6c1f309e5208e3af87570eb64494411822904564f9a9f5c343068205c480e53e7a7ce0d1a930c22324c14fa628b91faa7cf07e41cc53e58bbe186a9f1c22704560d029f0c5e925c507860f08188a7bf219c43b53098c724c229eec7650cde1b22791cf2309863c4258cc35516314f6e3af93d9825a056a9ebc76b0cde17dc38c91730781140e2818b3d13fe14145aa45038a0614242838b348a0727c428189f6a7ab05243399258a4d7011c0ad417389e605cc1ff5239a4d648e29e9c22b0cd216029e8c8dd0b014f3e4888580a68b004c00d9344a79b0b5c1a153cb8de606542914ed79daa3b5c2288edea793197434a53c78dda4f163378712a787029414953c1897a14da9dfc7130f7f1efc0da53bd82d23a329ddcc5f090e31ea9dcd3b906de0d8c4f553b993de0da458253b3817205149d953b7828a06e292cd2590d914ed61c58290a76717fc0dc87bf0e314ec605a8a84a75f144487d53ad85a6428a9d5c4111f754e860ba834682d705ac26e4dfd8ea21d6c9d047cf8f9e3dd476c82f31e9937466e88dfca7531b0c76053a79b8e104475453a5a746312c2828c96a74714242838c38979f0dbc1aa8bcea743145c36c539f8f02062a9cec50902d24e629cdc37d03f20d1a195c16706554e6635084dea72f059c0c45395915e45cc8e453939bea10447b05391807a0f5a9c7c1370409058e0b1818aa71b027c9ad9310a717062c0b186c8a71305d41a253878a261b829c2c01d01094e0e0f98558a7030834457537f90ce202a9bed1eb097d4dee0c991c3239137461168dd11bce0bbc714537987160c8a0dcc1b903b606ea0f0c1e103694dde51c8bdd06de309a9bac38b074d4dce0ec83aaa6e31db4746536f94660da460c536d86e228ca27ec4fd0a062982746c2111d194dae23783e2a6d311bc06c534d813e4d32507ca0f068d4cd699a8f6708b239e29b3c30f20214d9662e85f918c14d8e2fc8bf8a6c317e42fd8c28a6bf069c1cc535d80da40729a5c069269537f66e88dfc8feb1db410887f4a6b701ac2758400a6b30a4c9abc01526ab006c04453538eca4d46351816721794d3e030805f068d038e00980e2a69b070c068533b808e4cea9a5c33104bd11ee22a847aa69314044d05347813e4d160e180d88feb47cc3fa83c0a6870d5c4f6534187220a5299fc5f7165d4cf60ec80d6a677074c0ac9339804203423dcc2090f7103168f584c08183031400180c0a66f11a4801533588ae116c738533382660b82998c06307fd4cbe32a812105a14cb609092f8a59b006c14945258ed21492930c3c925990bb622682eca403084c90050e985f243a2875c50124c1082e10590ea918f163c46352798b0e49e2976c59125d9156e01e855a9b7b16146de51ef8ece) (q (ReplayFast.packedGroup 6 0x21a475b466ba3b619ac5fb51db86da0dc451451619f2209947ab5035a06a4486890845708b63a62890ce9d08ba3f8287ec29d1f6540d67f98fe708b23a8a802c29f1e793f0e16b91249f03107c1804f3f889a3f7a75fd2c907a53a1e74e8fb305323d5a335c36b14a5191e3ad864728160c043358d6b26ae0dcc1ce839f0ebe086429d8513021e06a473dd0c323b535ae00b801d0111191e32386330cd60c042d99121241519ae323920b06261d449f487571d7e0bf4180864702260c3c21093df09ea18cc81a8311080a16cc318862f0c5a0d2403780f90eb60df49a2941d02ca05b42a1853b097610fc3358e7b279e35ac5c14e7b8eae1d6c335862f0c5a39ec5c18eb327a24dc45914e7b8eae1d6c335862f0c5a35ac9e89371164e525c5914d6b8c823cfc2528839103235ac4a6931c9ad73b94a3d8e871cf64ca46b58f809e7f3adc22b8e709d7f192c3234b11807e3a2a323c3131622191c18080450a860f8a588c2c10ea22c448fd4b839706523c75f82991ee52c46180864726ae045c0758739073a0e7c3af853b1622022400e81a921852c461ce839f0ebe005c00c81a928ce0814273945496032c441208b008c8f51c43234e8b88d24582323c647293139c6738829f053a3cfa738ce8b053639c27dfc5e7087d191e160830100fe08642a18739291614ec2888517061e10849ef84f5080a0d2403782e701d651541be9345293605940898fc3062618dc21f863b0c8e40145c18eb31f7d4016a50864520093efe59189f326e24f3a323c647205a409475f8fbf20123dcc26482991c25191e31b843f1d6e401432385cb14a63a34a29500592aa43f275bceb7089e11648024eb79d5e112c75b54a188b6115c74053d3a7a641e2a4fc019003e0222a4ec063262d3e867b882651f41526e16b93fa9e4b230477484d109863c92a4cc75123f5525e772947b08b23a1c73d5495808a414aa49c04127b543de0c590f7077952062d8847f266116ce03085b2a6874d0ca40548d899a3aaa743c2651d0d51ee772826528e53b6e743947b1dc13a1e26484d51db539ee74382651cf53a0674082651ce144e62c9803b09aa44e433f4f41814611ac06c4a9d953a3d02753cea71e8d4d16a46837c86030c049a286310c5e524c10c9417a82e0462a49d345060218c410c93af023203a4a12549184320462a47cb831f7d52363ad8e50a90b0bfc1a3548195822b242448abea8d30864854542b975a0d6451950ef8bba43bc44d4895912a509a7d8c5d90bb63ec2753cf3d053a39ba5c1cea705362e0a753ce73053a3d0a6ebcdc31bae3a9c7964dc184d23702705c27304d2382a9b4ce3304d63e527e1c2b305813d1e7ae8ea305323eda6ebc29f1bad382670482651bf13a9e14e8e6c9b873a9c6e14dd784c6375a54eca9d1e8e0a7473b4ea7853a0a7c6f54d6b853a0a7c6b58f3e90d321a422d84571d4d3d067e18ec905323df275ac45b089a3ad23dcc45b0f7137ee7a094691bf53d061388f40a68b0c0410c82c1250b03ac08c519f80fa062a8cac5cf0b9a325a890c75b283a146244ac8952899353604d8d4c9ef750ac3ee4f4986fa37a2768c2651b81394617e83469c274a142cb803d2329380e2618f7a9ad73d2426a8ed086034d14a4280f92242043408a8301073e012c23793271ad6437431993e1268a1904202870901f20fa42c193691c26380c6fa8dfb089a37ca701d4691c0611348cf4e0384ca380a709d1a1094a20e44408e131ca237ea709d4690c0a180414d85d91c2551a61328e0aa6d34da48d082711e821134799c26b1e654da68d084a5107222041388e511e8309ac79c4e519e8218026b5c04b0c6616cc00d839f26d10c0631986310c5e4d746b5868d0d1251a4828801f284a0c046f44d6b8eb61d7c211862f0c664d743188641080a1c24173839f073a5204a1284e309d61454102941d068a22cc6f4905100920c6c1818583268e1124a44948d1c6a376471d8d6b1ca15236450881910721294a3654899f1a09ac7154f039dfa3c242648f02a243192ca4250858246132c8904defa50a42149944de9a91a52246f482691bdd52261379488a91b09cc138826b1e5d3916845844b08ae39122d9c5b32039522e2d982b7203952261328e00a90f00c483d54858ea252148fd841b26895216160863d022a04341ce839f268a108ca4085112849520ea4184d509963feaa41cfe9099a3f8aa40c75f00360074035940d040a51fe29f81a8a8fb011c9ec4e518cfa194c32a8e249c7738ec6ed8de10992379a71dce3b09aa132c7284e3b9c82133471d547b89963deaa3cc6550cf937fe1328dfea8ef194c33e547584d63b92a39cf631daa13347b453458a864d12a38c63d058151be459802aa8d31a3434291249c9339241388f7084c30984a34546d84e651ae1358f9084db2f741b58a3884c309b41308df484db099c1368f34a8d33e447ab82631c59519e17e830f27f6169487e54659f2209ac716541d86fa0bf49d043018eb60c041be817504ba0d1a8d0ce7d234109861308e04a68b1d4408a853b23f60e7c08685b1283a4d12a31cfe1082238b2a30cf9304d638c2a05c68925f94d163af935b262e4d1410253ab8b9e17346384f2d84d609c47964e7d84d609c479a4e119cfa38442048e149cfb105c9d54dc39b860a6c6df4dd7853639f26e6cdcd1bae) (ReplayFast.packedGroup 6 0x23c04d8cef05260abc1328ceca937160c3d1803d1b7615c422c83d3298a205c32090611ad2526c6ca87390c3e14e488991511a15537e39c861ea9371ce4233861e9ad315442a68d68a5d7342c68e8d0ea3c733e46728b7719f9001626a82fb0009454626a90838aa215342a78c3718f20fac645507d899e36b49418d989b7713246dd5003a0060f4a6ddc3d522a212aa6d8ccff1b3634746d744ab8a9a153c32984aa8f471024202841719a6022c202841719a6104c6c5856d1a86138c6c4933100c64d6c2c180ed0f46045c0318cbd080a34f46918db1099a478c6844db18ca615342a784ab1086225c6c8cd911b3b4c7c6844d9185f64baa3d1c653197a15cc2a6854f035608541028197005201040218d091a46133417d84ab0f4641f269fc0f91a91044601f90590902028c29682050222034a68bc6530a9a153c259811b0246420c6844d019ad6056a671cd6d213e352a662c0a3004d22b68818d08895b15342a784c90ca622b48a884aa811b023420284ad29363642256c409011b33140468d170a9a153c6718d910076116422b844b1a0236ec6ce85e31a3a36c409184cb095a415440e83d50b2e453469f549b998a1124a4d859b1b76116c8948d00a937331422483e099c7526c6718cc50892537a286c54f0302131c28686bd29ab210c42c549b998a11246adc41d235d027604e80a3090933166ad8d910aa21534a4d8ce3198a20dc83094d51a02537c2308d691b39537e88a82711a7d535613892751a7d534e2a8854d0bb210a2a4dc0631ab636440229439883a0222662ccc50aa24b0a6adc08d1a2e00ec6628d5b198a154440c92e990724b0e24d849d2553190407c82c49b73138c61a4d69812e10aa6adc58907a5331666284091b2134f60218088998b331420b8ce2998b10140228cc526d63402692c4a101f2519a662c08d1a2e1014022949b1b7615442a6854f07ce0f8ca4c856d1a7e104c322829f1b72018c6a184e31b62048c6629055096615946de846110fe4b0c6ce4cc58aa220f425080f9010d1af62a6854f024612b2046ccc51b22349469e8d9d1ab620dc2a88d691b76191404686bd093535a66628d911a4a34f46ce8d5b106e15442cd84710d7a340424e80ff162e338a6adc5510a9a4184214842b0bb2025c6dd84711a011af66628d91009e4ba2046cd3d1b3a34946628d910aa215342d1859b1a7e36ec2ec8429104a418441c887f09421af497680f9053634040468d689a7b34946628d91009e4aa42308dbb222e514c88a856d0b06534c69f88810c8a34f4a6a8d009a7b0a7c138928104ca338c6b48d5b00c634f21ecc3d92871536e6128c1f29af1dec83b54d3880a34942a894da9a4b534c6928d9ca9a733146c8844d29a53496a6b8d251a01535e6628d9108b6534e9548dba9a4b028c0ea8cc51b22013c6924cc5a9a634fc662827119c53316a6f94d708b2331468054d78082534c69f85512652206441c849d01f25372801d4bf093933160208cc50892115c2258dbb1b3a07542f180a32006034c076811127b153162a894c4a9a7534c67194d71a02013408994dd80c6020aa6bd4d719c65374a6fc407263e36e2a6ed4d719c600dc22c8551252636ec862881929b720e4a6cc6450935535e01b8459009a154420b80ff093a20e440c90c5220a36eaa69c4170aa2534ca6b8d0108b2127441c88192581535e01894d3082e1544a6b849d10722064862914d1b75535e026844b1b3a53560ea8e8aa9a7105c2a880f901fe3404a6992c1103220e424d914d0c8a36eaa69c44903aa035aa68c657059d431e31890c723a943be11090eea99f0ee435687608be702b42f954cd80da531aa65c6ab0db5532600c802301a94ec605b93b0a98f16e41ff51cb8726472a330c6650cc21d82a62d329297e126aa61ca3900ee26baa60c4a5297f20ec40d54bd8cb619643b04d818df60e623a1c6eb0e1d0ab6109848f0e85039607282ac8f03360410244dd828a13ec0c4878109b952ee3db880b077952e635486a70b0152de3bb900d0d4e1a0436d41078426041a7fbcff71ffe13247f254b58c7a43fc86a50739a0641cc21654b3842601dc083d1ff020d52c60b486a10eda0f0440687af10aa22949879189099a1b229ccc1690a024e628e6c20f239952be0118444a95b1a0497e54ab85020994699422f845e0a9aa54c7730c9d529e277806b080152962b6857102e612fc00e83fea9470feca0f94a18b6a1d82a4dc59b07cd52662d183e6a92f0c4c1d1548f844e0aea8c0d181068d019e03383fc96f716645bd861aa7f315e49fc547b8ada15d430d5471852a0aeaa33c063010d514e02783e2a3c31da494d91e0a893178430d4a0f8eae1d34327415382ea41e49ae8a0e829b1de42ac400582a600140a653e989aa384a9efc40d1fc141d60ea9074a79b1ac49e6432b86ba0caa991c03126454f3e3bc93e8a7131adc9c4535d8b724d72944c4cd2511346e1118d1aa3230eec8c84f81977a4c62180c30129312ef631e86310581191e1b58b2286030c0429d8f81073e045c0878647279d2e9e5de8ba717ed2ef61a9836d17794f3e9ab8d6b28920e7428c875f03522eee2758204974f0d6c5d34ba597760d6c1b68ba497772eec1a98be89f031d447c091faa68b0dac1b68a66a59316c42c051db84ca3e0a75bcf5d1d6709947ca48699d66))))) (q (q (q (ReplayFast.packedGroup 6 0x15b4237804b2252321c6fe93cf029a1de40fa82170db2034c2ca86ab01464892643c5510a9e321c1f58ca29bab0f746a986451baa337c089933d0aa21124232849b1b3220dc83094d29bab49741ee4d5780c650e26a9c5a30b3634ec1ee804b04e233840898d5290c3218469d4d05803a056a440d0751a2921862108d048a1f153c6ea43dd87ba143c3228861110211246ab48818a9a151429e8c2290c3166c28786450b46410a287c3dd0b36168c2b7858310c2220428790439a761074682c27119c1143e2a8849b107a217c2a78d670ce2107420d8ccd1a6a1b04287818103ae3412440c88108b6359e6b38ce89103154469d8cff089e366c44087d1107e128c07f841d19c1220644082fb03ae3452430c8610b360f7c6ab856f08b6113467a83e3002a07ac8938cf89aaf166c67f844f1b36355c1f148618a8a0f762cd85a30aa2218469d8ce90c8a116c24d8837107a418442f8d691a4e0f74821846107bd410e2d1854f083a106c6668d350d82143c2858181098a341469c8d3087bf1544a6d43dd8b3615b400983dd07be0ffc612847f0f1121862cd856d10c2410c0228d16a08733fc32285510a9a359c1f18449093620dc83094d304e233d46639331290210cc3c48c449acf107468bc271198d21862cd856f0b0619c468b8449089e366c6ab886111020b9c17d82f11a2a410c6b948618b0619c468b84490b36113c6cd88611aaf166c2b7801503d6449c6d7486187c6166c3e888610a9e106c6da86c10a1613142698daf1a72345268bc59b0b0619c42a88d170fa220fc24e80f901fe33840228d53883a519a68bc5830ce2154468b88372585345e2cd85830ade41846b48d9b11020b9c17d82f11a2a345c6b94881806a08c414c82651ace355c0568d528ce31544322845b053e126c4208839107e1f4c440887d219e180c30285610ce2174268bc04f20851e8e68480471d150016046800525d253646c6845b19e615bc2268d851a3a362422480a31a2e076442288390f46154432285a50946012493754d98f46167469194d919e6113c6c284490ae215bc2a887390c3e1904a7a94dd016e0a642518d5f106e02b489394e51b1153d6320844f1b0a15442a687d1107e218425194e901fe02dc6c58cd3083e4ec429e8b38a9b316746918449267a044ca7152e9800a023497494d8968315442a78b40a5d3167469187a30aa2153c97494f519e611cc5a0cb4516620fac5a054f58e721544a6e87cb0fa2418441f849b0c8235a430f84671b09537639c886d29b95396329854d0a9e210c25584b3099a04a46848d6d03ae0c140ae52e98e72167469187a30aa24ba46c284670c3e190424d88371086539467982991abe02b469b82651a9553962b794f4a5d31ce43d1856f0aa215349748d69085210ac67985dd011e11cc6af8293267a0af430f52e98aa24ba441254dd9a1209bc0eb94e4a9b3001404687a30aa23634a6e94f7106e5362a7bc56f20c2210ca698d8529eb347468b8d88a9bb00146c6808d0f4615c42a88cf329ba11d42d28645093620f442f94e91b161e8c2a88d8d0c8a126c42087990ade53cc66988931abe02b414982af04d6352aa79c04300c653c620f8088a9df03e407f8cd30086107ca3354dd800a363404687a30aa2537424e883720c2534c6c2883d10be21043cc88430ae215bc2a6854f0b4a1914a748d8b29da334c4498d5f015a449c6c48653095612cc266811b02c23422a76c41f184a5204a75c5530c9d53a62a786c10a16134c2628d0925063622a6ec00501f203fc66985a500865372a73c0150105412e8258675219d539695c8d76a9c709c46694cb5996a144461054e188d6434e05180d4a0fb154422b94d899db1b0486983d4996b153c62c4005811a1e8c2b885830aa2001465a8459006e4bac6dd83d3102e206483088391ad2126c322907d0b3a34c46938ced1a6941f66d78d9b1b6a33b629384e3097132d6002808d0f4615cc2b7858319da41f42648dbb095600a4018803b20aa20741e7844908ae112c65a859d1a2a330c67094e11b3532d62b9856f196a33346828d2729c3018c0ea80a3266e009c0958110a0fb02343d1800519da15c42b7858320fa16742398d311a3a349c22592eb1a6a153c5bb84e31a0a135462c507d811a1e8c0028ced0ade41f422b844b1b6141f62b885830aa2153c975907d09aa420440c8839093619146d78db509c612e429c8c58a5d7153c26786c1079e434e94e850aa0fb15c42c1855120fa0f3c40c883921a541f62b8855120fa434e24d86451b5e34545bb8db4a0fb15c42b785830aa2153441b883920c2206496083d3000610ac975907d21a6526e5bb8d94a1a715bc68e931f19b533b62b885830aa233a42ce8cff08ae191424d8839103242041e784cf162313248f14005811a1e8c11685a5293600120f6c04724fe056a002cced089611242c1803d1b7615bc39c861f0c822c44a7080d70356075497582fb007a15440ef81e903da13541ea855b104220643d488791072001413782710ba2128c08186c121a553862c1803d1b7615c42b78cf919ea449c2938021097d2c463208583007a36ec2b8855101f2128c41c881907aa133c26a91e303b215bc1388b1102263352588cd1d1622336a677d0751a1533b62c1803d07a6531440b864120c2537c2b785510a9a11cc2338cf50856) (ReplayFast.packedGroup 6 0x10a43e3808d0b0e112420484c910c6135427a855109c614fc320849b107220641e988a1006e49e229fc08d0b0e112420484c910c613540028cf91ba633948f181310af612ec29f861a99f3023426a80051b22342c30d8881826214fc25d486399f2374c6ca47c799e636146b488251072218c669841f00c61f1c6c484cd115910a6007842b183e26fc224808d085233cc6c28d691052209482a88390956218c6c487c719a510a60078c1f137e11240468587000a15442a68409079e205c40c9061108620e4255849b0c82220467a84290ba6420c29d861a910310241e788191072205c830854f1ba622046ca841f1b71307e233800e8f8f107c3e349bf8856003c046847308ce11242c389bf08264bac6798d851ad220a4412885f1072143c43184d3098a334c6848d890082151469c49bf9b1633f46cc84091ba510ae007846d085522064318d6919a9218e2a88417183d10ae2158db5000a218c67f804b25ad218e002842b1b6a2c0c6708417001e11242a880ff093a20dc8308d6908c2366a215c00f089200142a8841308da11bc2308cff1b3635a44128839093a03fc58b8ce0801f00142158881001e0fa488a8471008a33a2007c42b10c644540074863800a01141f4400f88562204953800e8e2b5354255400f801e10ac4408d170162001404683e9171600546d8844f0e2a26fc07f80b719be3324666850f10da1f4c43149bf8a9e26fc1f59469138126fe2a889bf143a4f3c6cc86c118f51c5622780151e8203fc38a8a1d1b32134c685471581620fac2a6854f28d2271c2a7853d0a76265c4e5874503ca077c39f854f1312051438a4f4199be134c6644db1811a1d142a681df0a9e31546318bf10a7645e46344c558aa215341f58c5118a614ec62b866f18aa1de46fe4d3b8bc6160268bc41b171533a668b8ce8983f03fc24e48818856001488a904307c1218688a886107c110ae007808d0b0e15342a78c1f0856220422c803725d6374c6dd8db51b3636bc29384e318c522060078c1f085602342c3800519fe22046dd803d20a234ea440ccff0b0e36bc6d88d9b08964bac6da8cb509aa22026d8c4251b5e36c4293857b2226454468a4dd3806e35a484a83d2968352fc1e9442b811a0014215845908962d0493e8dd30aa21ce499e861f01f219042514dd38b0e20dc41e88391086217c40c8d910956143c1ea803b210d364626784d50992421a5a0cdd319e92c4632587608857001404685510a9e2d046c8842b093a126c07c86410c3a174c2bd85e30a8e035c58880b321f22b3c1f58ad29623161c97585510a9a33d42149061102e420458883ce8857161c97585510a9a20dc41c906110320f4c4509081079e00a40018037099210ac6778f4124f349e467c4f418a8e3d0293cd1e3198e15dc67e8d47883e351a677ccf519de3652843c57b0bc636546cc8b771a153646046858725d600142a8854d0c42187c2e9857b0bc6190424d88371072418440c842921020f3c6cc8d0b0992526a60fc00f1b1a307c6c88cf3197a00142a6854f210e20dc830884324f2348c1129289089e36142f1861d0c42192c32687210ec216d49728580a51335a49445279a10e21043e99278a10f001497480ff19a64a4c6919279210e4b0a974c55109461274320844f0c3a178c6c252c3800a4b0a972c6510cce19846b68d89025212ca961ce471abe026c944cdd31b0949e6002808d29ba0a647238d5e9aa701246a98cd2813715442a6809b0bba10c26c8c005011a15442a6854f1b22174c2ba85df0bc617946c28d5f013610c4412883924f2085c2a3853d0c3e420c9d78ddd194219bc64f52798aa2035ca0680f921aa128c20186410a22487e30f8d9d8eea47ea6c8c5510a9a153c30e86210ef6151c06b91fb0a2214ec63f8ceb190f18c486a4c1f9b1a003c6438c1f229a33ca60fc0050aa215346c885df0bc636142278c1f1846435429e90f89b2336442a686211b3a14ec6114d9d8a8e153405c853b158d36462a68b311672113c6c285e30a761882643cd23190e538a6a9c2711a45321e046800f1a46321c6c58ce31aa63422671c4d30a1e216c44c826f1a3235dc1328ce2990f321c3e38d889aa709949598d4a990f02346ce86530b0e154426682fb095621144218839112e19ec2e5808b01f2128a007c005011a1014204841708260f846c68cd31b164a4c69187c71b12003c2668d9c8f8f018c65e8d4709c615dc94884b9097a068400b8135010a086498845c380860dda1eec2f924f1003e2558843112e194c2c38d90800b0234002859b07ba003c20b8ce100c60114972400f880a168c2c184170826354c90f81eb190e11240078cd51a4e36642378cf525124c7c685400f8ca60f242a6854f0bb2534c414882b20aa12cc00785c30f8d487e2d1856d2586487c22492e92872534c830887f25da11bc6638d4719f950e666a8d471b314ba62248d9529a6418443f92ed08de33e290fc56d243d354e2098417080a15b46a98461243f0f8c8d7801319be487c66d52c3999a34d46a38d309aa707ac2308c87880a0f8a1eec0050b4602341ee8d530c8a321c6ea82711a4e07649934dd58aa21134a69849b10722092643c08d000a0f742378005011a375464384f507ba482c99e526f8c6249763bb864ea44b1ddc6fec6ab0db1321e04686c109ea00146a9864507ba)) (q (ReplayFast.packedGroup 6 0x86c357875b010a19749c184f2810b18d400283eb07f202142cf83e700324b22042c631000a153404293090b3215ac43e88248d5f086c00284850a5e0fac1fb84350d5e17c4327887b10fb10242098d8a90f71534412c645188902162a68019128621148fd8084886b167c1f383e1003210d2357c0050ad616642f184670f8d15ae6c68db509a2130c68a91131b5d0f7e2cc8d3a84370014412848508660fac1ef83e10436210429785271076494a297d4bd0cba15aa10dc825090a10cc1f583df07c214bc0028457043514be1fc83f707d6121421d8433000a149c29785810d5e15ae32c820109e514be00c887b127e482c04288448437121421983eb07c20fdc65e94bd0d5e43b4113821b044a08ac6af8d4b1a4635b42ed85910ad63624276852f0ec115ae2a6854f0792195c09484b320aa16ac2b543df800a167c2cc864f10820f7c6c584130c8a149c521883b27490f7e002859f0b32210422b84090c8a0f7a420cd8d1b6a130c2938dae904b210443e8527104921f600288410cba18d431c887d0b012096002859f0b4224f44d988251b0a362c20986451ba92096204882529a6349c32294c4904b209441c907c936724f400285990b3e160c6cd8d8d1b6a10242688dd31a2a41d467f493d800a16642cf88ad90c6224e6cd844b1b1921063ad884090fb18c400c887d08920fa48fd91010a7650bca19847f10d121f631883eb0a7221ee4aa893f23f6126446944b591ae0fdc357875b261212d427946af88561d8424286af0876160238ac1e50e7e1c52431c44d08ae361242ec1a1004d05ce25a86af02e521164228d8b0816337a422c415080e334a420c75708fe20fe90384f283f707ec2408536907b0854854483b829a1aac9f64837a2ea0f023e3d4af0b011e8e2a7854d181a440457687a30f6e202c99547a38a9a153c53481e503be454c6454715816a493a380c715188a1c0461147158e2a273424989b88e2b125424c8c6a8947128c61b4701892e26ca21ac4350b01061e0a2818685db0bb486746fd834e2e820c3c1e503be07a40da807d030d19c62a8854f15a62b1456f8493092a2bbc64389968acf319c634866f18b11586636866f18dd143e613866f1851128e4e18499192510ae37e87010b0110a6318848487bb164c6dd41ed986a12544e0411189d602362408204801f0c0c8204005811a003c322842b07ba143c65e80050892113422d8d8519e6028c24d8d89085207b42748111094317ac2f3893c822313ac0518cbd266e4164240852d040a073c06981111aa507b66c280a3093636242f884a1266e416423f854f0aa614f40f6864f1a12133464644a18aea179c250843b080614f42ca44a18a9a153ca758c9c8937138c29391270af612e2214c42b0c8a076407c85510852211441c84a3082e044c6694429895613343d140058a1e0f74046800f085615342a7800519e615846c2849b106e210c2148d890ca612ac25981d9099a046c9358d08893710ac322855109361284202841701f2334c0318d488ac310ac322855129a637544128405082e20e466984a100c634fa002c50f07ba0234007842b0c8a15440028d8529a62094830883910fe128497694ef1a45001628783dd011a003c21586450b0e1544002849b0ce22104691879929e6334c4498d5f04d6352c29fc2af26b90016287808d001e10ac002841719a614fc9738d228a7f10ac20b8cd300c61014456842b082e334c29f84050c8a15446f687d1107e349229fc29f085619142c380150082342417d8ded0f961f3485c8dbd250215842b285671abe43fc1c58d6d0242386a287c3dd001e02342c3800508362c5c83f83e107ce1184014804f00a233a4287841719aa3324666829f05da37b2287c6450b0e37543388d2687bb0234007842b07ba143c2a78d8b1b12104c36084c50e2a142a287c3dd000a143c20b84130f8d143e0078645000a02342a88dd50a1e36b46cc84612266344c26684ab108a20e424d84a308b603e467e81d90096028c069450f801e19146ea8005011a143c26984c51a1e365423091328a1f0234360800f0c8a161c00285510a1e216442e885f10b6210c41d887b113212ac24d85d10892158c899867b1a1e0b9c17d823b1a610f760468587001e191429f84130aa20f7424d86c1107e21f42e8842b1baa20f442f85ab10c643742f8800520fe26fc693867119e926fe2a6854f08c2149c1ef8c5518c5218e28784d31b0a34246a594e90a4e45140988699257e47b425d43dd801e191429f84131baa0234360842b0b0e001422d88631b0a33cc2938d1d0af653a4889885f10b6342443d889909a6338c2e88d191a46158c6b6804907ba410417f8d7690c7003c22d8449000a218c88a8d6707c1218e224800524851f1e58b8cde8a7f0234007842b1b16001458b8cdf04e2437469a442b8c8a17c42c3840908ae41f4a628dd525d620e440c9081079e431445084c9005200dc93c8cef014614fc69a8d1319be10ac6d6453f879e1324450842919b611a4a76442989c610a2215c2250262018c01344298a9a153c234852718c5003e0468587001e112421584291b1a10249758db50a7e13542648d151b5e138c09884bb0a4e41d423a453f8b0e3634204844925d636d41e78817108612ac6d784e30a7215342a78c8a8853003c23989bf0856003c224808d183e) (q (ReplayFast.packedGroup 6 0x210406988630ce2155407693d883771d140f281df0e7e153c53585f703764efa47bc0050cda1d140f281df0e7e153c2df85cb14d522f600280850cda1d142a681e503be1cfc2a78ca10b7e29a2422c54d0a9e3034a018a68904b15342a78aed0a722b4a380c3e910d119c60028d1508b6115c67292571a11086e45e8813078506ee6d784cb1b19061e04280050cda1d142a681e503be1cfc2a781870436156488091fb03ea07dc2e386710f4629a46068aed138e32842a1868918c62e6c05a8361037519c604280050cda1d140f2873f0a9e14e429d87010ce229344f089892382483a338c085000a19b43a281e503be1cfc2a7867111ee2b4c55b8997092e47845778a9b0c621a0c3574701800a153c63489671396125c6528631297a1abe24283ed07be193a338c66d0b7d171e64f8a6d15e214ec2df8ca6843715342a78517193e14e429e8c670a76153c5788a6d0cda1cfc65393b316b9061e042821b0a7214f43578187010a00142a78a4d092a124c4c48a6b04ff03b42e34187810a001429c837904fe14f42a785190d960d6c6a1856d0c7214ec0c3867115a6120421a85c72491061e27a81868d5f0014336874503ca077c39f854f158a28fc2df853b188509fe29e80050cda1d140f281df0e7e153c29d887d158a28fc2df8c42843702142a6854f187e1534042854f14d20014336874503ca077c39f827f0b8e3274249821a8b8f18c432784850b321ccc23390b684ff0214002866d0e8a15340f281df0e7e153c07689c7092a086e63185450a862bb42df8ca0810b00142a6808503ea080c076821b04fe15642888513188e273c24c8ca90c6252f4929864e89070fac355800509e612fc00b917b28ce21121cbc5990c9d09fe04281f50ab213d428886bb043603d40768203000a1534241848109d252f43b092530e3a1a3c2cf864f0e0209fc23a8d4906b5086e04280ed040607d4002866d0e921d140f281df03d21cfc1cb94bd0a72156429e85110a2614ec27a9253069e1a3c3278481127a086c2e388250d5e264424c8ad681a7218c6c680d31127116467f486198522ecc51c8abf280e309a1cbc48301090d6e204841719a50d2e002859f10c1051e2b9857f0d1d02160a38085000a14e4288851306f20e5c1ad878708fe138c274834b086b10d443dccbd08ae330a431cdaf1b1a132c22c8d15008e33fa3c3c48510c624f4318943311250d6e0428513000a0e5c1a7835b0a22051c29e853909ea19b43a4874503ca077c0f4873f0f0e121431885c7104a1abc2e48ad6904b17245284787810a144c0028397069e0d6c0a385390a2214f427a866d0e921d140f281df0e7e11fc27485c70f0e29544ed8a29115e513c1dc84348f0f001433687490e8a07940ef81e90e7e1abc558868586de1a12357c66d028a49641a4835d0b7e2efc31ac3072145171e6148abf147216fe8e09152872f14ec0a3435b828e14ec04281470a7a0d6c00285390a220de4289847f09d2138c1cb434b8b321a3ca5e8cbf197a132c1a54397800a0d3c1cb84358a561d821cbc005197e32f4265831f19650d6e00285390a220de428984f5090a14ec318926506b50de62cf83e086b722b410dca53184e061c56c414787ee0214002854d028e086c24286350c620fac289837906b6311c4b88a7319524b2424984990b3231b44e7854508ea150c10c80cd27b62bdc6568b63028a17e468a43798b3e0f9c00c858086b7144c27a854d04fe0d6c49e849312d6160213fc0050a9a311413f8a4086b7153420484170b92334c5388c6b0aaa1514a498af5028a342210dc0850a22086a13fc35b04fd086e002814707ee10d404284f50a9a144c10d8943188e29041ef847f06b609fc3278c4486b716fc1b48307170d09fe2a68c47000a19b43a4874503be07a439f92590d9205144518ac71116151c62486450e1d086e23f821b010a13a41dc87610bd6051c002855502221c74125c3950e0d086e04285130aaa02142748409197a1d842f584eb028e00142a6811124a61c743278d8d0e0e19148ef839714e232a457a8bcb19560d6c9f941c18382056a0a3c08504361444289873f03d2077c2a687450e9200142e3865d0cbe19442a786af12de25cc5398379297a0eec1dc83b70502356465f8cb9196e0d2c5ba8bcd17b6092c09484b3028e09fc3c343798a9a18c42e68ca886b70dc41ad434b8cba197c328854d0a9e0ee41408cbf197232cc09484b306f2213465d87f306964aea357c73f03d2077c2a687450e9200142e785c686b70d24851835b14311a1636488a90f62105c0c545c78cbe13d433685131482311c2df86c927aa228c5c3888b0d0a1c4c624421b800a197432f808509ea19b43a487450a9a077c0f4873f20c6121431883eb0436311428986451482311c2df86c927aa228c5c3888b27f61c3c62445bf86920d748518bb684370014328854d136625a44b685131952102420b85c70b7e086c4128d8510c61aba412c5710ca22dac1f08cd508921abe2ec918529a5086e00284170812086c002865d0cbe15ec328840910f636146b686af104a113c67949b3800a197432f857b0ca2124c3228409082e086c43d8d6d0d5e209243dc571242920962a6854f1b0a362467981290966413c6b446af8a9a153c971923d1b0a36246af81290966413c04d421b9b1a2dac6704085800a) (ReplayFast.packedGroup 6 0x21020ddc00524ca149c336874503ca077c39f854f037621042fb845715de36246c584c7277d06ee002926504fd061e08880d30a7202143ba877b0ef207b43a880050a9e328c6538c67092e17dc4e490d50a4e494c2198c8e8223034c29c80850eea1dec3bc81ed000a0fac347837924ca04440c38c3b1896309c62785f7108224f20c3c00503da02143ba877901a61a3c3bd853907d606ec088800524ca19b43a281e503be1cfc29e8483127a149c83c8187187a128c5f04483957e30a451c85bf184106ee00281ed010a1dd43bc80d30d1e0fac29c877b022200149329377127a149c29e9079030e2ed41ab8be081a702143ba81bb0692120c35d80050a9a0d3c0698635086906ee241854f010a1dec2a68863010a1dec2a681bb09660fac62244b3837602143ba877b09061aec0f680050d1e001433687490a9a077c0f4873f0b3e04441ad84f500de4e2c53841bb810a1dd424186bb03da001433687490a9a077c0f4873f096613d428886c90d1e22ac2cf8813096a28c40dd8be4896b077c39f83c0896707b4002854d07d612cc25a859f0b3219142b58c36896b02143ba84830d7607b43478004896702143ba84830d7607b4259800489070214241854d0a9e1de464f448383da0214002854d0ef21dd424183eb188e12ce088868e8907154c04241ed810a154c0f64435886a0dbc1ab8a18886b28c41ae8baa83db02143bc81ed086a120a251c71322e6285a241c54f0a9a327c6068a6901a6153c2a684830a0e322a241c0050cda1d240ef873f199510d604287750ef61de40f680050cba1d443a783eb09e641e40ff8485086a21f42308378886b001433687490e8a153439f8c37188e31146248bb714820d7428386c911461914a1841fb88360de20f6c0850aa614e404280050e521dec3bc81ed0cba1d443a681fb090a15ec2b886190a7a001432e866d0e8a15340f281df03d21cfc2a7827f0b8e10cc3228a6b181e3194577850706de1ee2219c8411b6a36bc8a584c71a2909fe1a7854f1922323c6468c0318b229842fb836f0626360a0f6c085000a1ca432e85710ea21d343a281df07d607ec242843306f2154c83c87790ef614f4924887d030e30e461e8be10c8a45e20c3c00506f221f4420886108ae19149d18d8a822300142cf887c810b044404280050cda1d243a2854d0e7e153c64585390a7631646488187191a17dc24984970e1e30d44e088b7279e47ec4528a61191e13d41b886c8830f044404280050a9e061c13f89c0830f001431883970a9e0214088854d191614f4573853918b214ec4b280f9016a07b40c3865b0cba1964a5e81fd03ee32c429b8ddd24ae12cc21a41878c620e5c3478ddd03ea1aba088c0850906044429c86508223044425184830a2613d404281868947120c2898511000a0444042854d186e14e429d8cb506f2125c61c86310f0d120e1f5848322020444042854d158630dc5f085390e2a3082241c005080a120c29c837910f9120e0888559092a10140f980f9010a00142a684a318b618c42a1852f072e120c3474111810a00142a681110ab247ec0f981f503ee270c25a859f10fa0fac4d84111810a15342888513022230dc2e78c948ca315342898c950a2230dc53184f5000a19b43a481df03d21cfc3428c048223144c28884f5010a001433687490e8a1cfc29d8111147a30ec61e83710d92452445141118a2614e404281110b9e317a088c0050a2214e41bc853b0a260214249865102221e1e1cb868f096621eca5e4111800a144429c83790a76144c2aa89c524ca435443d852d02211946249800506f218c423f89c501da1e1a259c9a5000906ee9c5806f06b5061e002866d0e92077c0f4873f092a292c5f78c5f00f20dbc9c54085810a1cdc00240d38a9a153c606836f14d102160c386bb010a00142a7834f01a61a3c32d8659037612cc3b083b918262f241ab88448967153c0dd80850a9a328429e8af30a7231a406981870d7600141a78631286629bc0a2831f0ce106ee00281870d76034c34786590cba196c3289303069e0b9c042866d0e921d142a6873f0a9e1e8c29c853d0376209445e863128662bbc2fb84970e1e36bc6b98997116e04a48fd88a5096613d44f086c9109a0d743f994d0917b14f43a4873f0a9e1d843eb83b903ee2ab455b8aa30ab24f1c1ab84f5116e22949ee41bb800a061c35d80d30d1e196432e865b0ca24c0c1a782e70a9a153c0dd8761050232fc65c8129096621343f982cf064e21161898cba83771e8c00281870d76034c347865d0cb606ec2ac81f108fe14da1a5c357115d06ee42287a30a7218c40699433000a061c35d868f0cba0214336874503ca077c39f85bf000a19b42a78a6b037617dc1a548458f4614e404280050cda1d140f281df0e7e153c2df8a4c8f47061c04287a308921514422882490c7172c64e47a3800a0214431837908361e8a431c54d010a153c6318005030e1aec069868f0cb2196c2bd88630c621d84101887b197a1e1c67584591961218e2a6854f18c6001464e92650bee363422c844b19fe41646cd40d3810a00142a6854f0ade167c2cc907701a6151429e8ca1193a318c2fb893d1b1a416444940d3800a166483b8187010a153c06985cb15dd034e45e8539000a166483b859f030e02142a788f718d23294537893d10f619140a2843d0a4e)))) (q (q (ReplayFast.packedGroup 6 0xc822dfc36d26d90d3e53a836b18310c8610b853d0ab21d4c2a2856b083a181c31d80ed284617cc0a6861900fe12d42a385bf044e1a640cb820502260cc481a873f0e52403c363871520660d2c884834f0642120a394c4590e523b1239fd02520121ca626186c70e2b299c1b58c088b7f14f42a286070be6085c2ac87512416043c2df4711916640d231dd2870aea10fa303c5450ad6085c0a68619083a18ea2b0cfa10e1e181c38882ed1d86158476542ed806a0a7c17647119efe15847bb470fa6ca2d0a357c6af1d6a406c22a8ebc8d5f40a4764844f2041149621385248ca319c4328868516a214044fb46858bf617fc64c4671a3d22d942ff8cae8ca313e42838a6f0bfe27e231dc11310d1186630c863b18ce13ec529463b89f2141c5264619949631642808c5e8c0f407c2b090228b8f043c10245678afa15cc30c45618ace12a42b0456b8a8a12d410b85590ea214f42b585f30b8e4d5422045c7a41603b427085bf85760b022b5c2170ab21d4486a92908a1f08a4a4744b5842e15643a88545241614f40098015002e032c04080450082010c29780eb0a1e085c2ac87510e9e151429e814d0a8e01bc2b59063298e529499882bb0aea15dc14a84bf0d1e477c83c837d096915ae22285f30af60aec25f8557a0f21a62297d20b0581143e1fe840121aa15d42224509a6ba4e2225ac175096a22cc2899204896b187c0f9903509d6053425a8fff1d4a3d7c800829f0a0512d60f98165029a12d42778ee918be2fbc525850926e112d62878c2089670eec3bd86330ec1125e356834285ab0b5419f44839ce23ef47b382991d5d014602885a307c9090e121877c86b70d6c93b8d2086b71d7c3a983bb06b63344949925486b709ac1404059843e01640bf920886970d2c7939013099640ba1a5cf2309a2131c807427f8bb6181a0f6d293023107a611080950ef90796028949883bf006ca7341bb8246133432984b08343068477d84c91df1068626a84cb1fb105ce0d0813c81a7085c87d4085877618ec3b040058aa20014042854d01a6153c63f8511185e144c2e78c82800b14e40698085000a19b43a2855103ca077c39f854f0a7a14ec0b983790376144c616929106b506ee002854f0e7e077c0f285510e8a19b404280d30a7a14ec0b981bb1582173c57241bb81a614f429d81bb000a153c39f81df03ca15443a287490cda02140b9837909ea14bc98181e914ae297c52e8a2b115e0d2c1a490a3142907a6002853b0a9e1cfc0f481df03ca15443a287490cda0214069853d02e607b42df8c2b17f64eec1b784a283db31f46448c0106de09fa0ddc0050a9e1cfc0ef81e50aa21d14042856a82e7144425940d383da14e40f6853d010a15442a780d3092e2b7a069c00502e6167c0f683e9002a0214069855909061d3c3a6857b0cba110c41f40d382e600142cf81ed07d2011400c801506f2495c8a5853d0a76021433687450aa207940ef873f03e207dc10c855707e2034c2e381bb0969171e2158a1d0a6e197492985810d56177c3b040d393ba261452f8a49016a034a0f6c00502e6167c04287450aa215340f281df0e7e495c0f68c5307d2452c02285c70e6606ec52d45c782e600142cf873f03be07942a685510e8a02142a78c7f03da0fa4022914b06f2314c92b866d190a171c0a693af14b649940dd41ed98f219b42a185450ce232120b9c085000a19b43a285510a9a07940ef873f0a9e21f40b98c7f185e194464285c7029a4ebc63c81ed0a8a19c657085bf14b507b604280050aa215346299265115a1124042843f2122178c0f64651810a00142a8854d0a861ccc62988ad212207b22e3ca5b042e2b842df8c7882e714ec0b985c70a5f0214002866d0e8a15440f281df0e7e14e429780050b3215bc042893d266e07b22e3c005010a154429e887d1582108c0378ab30a9e2b7c336874903be07a439f89dd0b8e41e441d89d515ca4e2c2838adc8b8f14f4042855102e6149c29c893d159d05ce29e887d010a15442a781730b8e2b7c1f88ac08b8f14ec04280050cda1d142a881e503be1cfc24b83f1185630cc2df8a3a892f14ec04280050cda1d142a881e503be1cfc2a785c682e714f429d8085000a1d142a881e503be1cfc2a7849702e615ae56f8c8118ee19b42b54173800a196432e865b0af614ec042866d0e8a15440f281df0e7e20ec279817303f207cc9d785370a7a14e499b926503da12d62978ace892f14ec04280050cda1d142a881e503be1cfc2418217092e258c47a88e50b7e257224bc53b085616042a7873f03be07942a88745000a021425a848303ee19b434787790a4e14e424b852f115a177c3b086ab0b8f31dc640856b8b7e2962297cc57149216fc62844978ef2085c10c81f7010a15442a78adf13262b3c35584970ec218b457144b58906085c336853b0d1e20ec259cc77190229642df8ade890715640a687290d1d07b60f688931b1906960d2885c886700fc662427f828a141c92c41ed88b6115c67941bb8ce206ec22d8cc7030233f20ddcdb5030233820c3c7350c41044610d871081a7470c3894085810a154c0698539010a1dd43bd854f0222061c0dd8c6517e231a4002866d0e8a077c39f854f149a0dbc322929f142d06ee08880d30a7202143ba877b0ef207b4002854f0d1e49942cf893d0a7a06ec6488ca50c8a) (ReplayFast.packedGroup 6 0x16c6d983b71cd5058602d8db3230e52aa097d29319b9030e02d8db32956453467d405b87960edc1dc805b1b6e030c6b88d8f249a0a5c097865f1a6636ac22e8d1105be0a7c26582e72545030e0618161246634ca0b0c0c301620f2c11681828187030c6b285db0b1e0f141408cfb08ba00dc14e809502c234cc12181ab245a1e443cb905f0fa20a1499282450461090e0618d6519f605846998095053a00dc22e85db0b1e0f14140824320be0a149928245219e1f4484e87cc848b087c16582c910e2093c3be4243876e1f2c43f823104fe0b9c38483a482c333ec01b845d0186359402d8db70b1e05840d583b7063a0e820b0c29d076e48b43cc8887063a09fc38483a28187016c6db8d4100b636dc1dd83b71aaa365c1408b6f19f6058468884510402080c0fb81fd03561cdc1268781064e0914061829f07460c7469940c38242025c01b8451078a087c06182430f21093639b83b7292d09161dc83bb0a8a2db20b0c05b248a36da02dc58f078a0a0410f8cc1076e0eb41dd805b099213546d58d11249a04c46b8865502c20c24699803d048a35946aa8b6f1b2e33ec2ec8451012e0bb4867829f22de1f2c3e8870b0e1a41844388797085a16bc2d680bf01be45c2122c3091a6600f402d84d51a2213246d58131249a35c40b086550b1e0f14140821f0bb60a6c11887cb20be1fb4438824d25f2002c1228282849b0a04100820303ee07f41268327264a1e0467d8311050d0c2602d84c91b5613544b48d1082c30bc40b08d3280b7163c1e283b707720eec02d8d651aaa365c2ec845116de33ec01b88b5012e205c410881d20c21ea4444842f061234441c282e705e635c416f857b27690e1642185d90502087c66083ad04a235c49268dab0ca6048c25794770a3a21c433d814f0d424e6438685ad10e909463f6821f0caa0484438877d04a24be2184c7d30502087c1c28d33061235c432a928a870b0edc1dc90cf05ce0bc44b1405b80b625b46d5896f1285016e2ed858f19820a041d68d11070a117445a896500b634cc4b38d70870b34442ed858f0796330414083ad052e35c402d896f2101016e17981210caa00ec1e2821f102e208440e87ed10e21ea402d888925f20b442d687a5029e19ec33e8191070a08249a9496f88ae36824b6c13112da11742288cfb1b2e149c68e857b097d25b64b28d3312d304c40b0494392ca34cc4b38d710caa129c4a18969116a414467d49698bb6163c1e28281043e4a2c40b49678bb6163c1e583c50502087c184924d052e34446d58037012a22d40918653102e1df482f8871049e4c924b2c3b707720a6c95182e705f60bc46888963a38a35c24a1cdab0ca61324100875d09e615b42c783c5050216ac6a8881725820f3c66e84051a8524f633382e491ef02e492748f5856a407245ec38d05c922de10c80a321aa1d443af8639271a47ea457c5fb289922b65e78a7491571da4451c193249d224e10980df22aa4c1243ec6b1068a0d1c16b837e90f71d9ca1d48638ada15dc34b486184b609642ba92cc90bb0a747dc47f9851e029605294128fab1f543fc48458d5a1b82420c529097120fe78384cb1fcd209672d84cb1d310bb62c882ec8f73520c78147a38c72350a388c7111d9a3ac422b8ec08f0f0d941b881088e9310848d7474591c6009a39fc73f27de294a39fc36306de281a394c4a923111c5610891ac825304a4a6847118e22116422e902c8e23405c22d900a8e1f1d6c2d983448ce3178c2224651842252c2303c57d0ae618822e3c5c71d323a742258e9a8b8f171c7f0844f1fbd171e22c943c896b116401b83d3088346e405e4321837e08120b7c1d70a7a151410b85590e9e12d41908d5b0ea61d8c905814d0a8e05bc2e381750226059430f806f01f206ac220837d0e211366875923e8883187c30384410e1e2fbc5258c5b18c208448bb444189b22fdc5fc8bf5145217e42838f7d1d9240a480985970812110226cc4d918e231b45298c75042218ee2fc917689b3513c1df880b111613645288a550cde47ba303cb2316962d0c4f990eb09b3141c746416f896a08940b78063032d05be2a38217029a482c2a284b50642136429e85591ab61d4c112863b0c0e486c9b3810f0ea6430c30f8d5b040a08e469e817502de15bc2b888b307d610fc25f903d00563c9438791f118bd18ee08580c7038a430c0cc46078c3e486c31d85890c0e3b2c7608e671d9a134433846078c3e181c7318e5f1cca133c33846078c3e13543288ec90c0e1c3a338c4570e1d194626a803b081a33b231dc61f1d5a39747578eb10d82134c3388c5e8b8f13cc03185c70272503c0cb456b88b211747b943218a8a482c2a3861f0641158626184cf1d8d0c862b584050a8a14f407c81ab083a0c8431d85612052404c2c48651088300dc1e9882110321e6441c80bd093a023c04b8477088240822b0c56b0a8a085c0a684b5064218ec335841d00fe101407c8585022615847f88fe51d42191401b8b410949158610b85590e9e05341bf837d0ac207fc075935d1ca1158610b814d06fa0dfc1cd82e7042e14f42ac8753284616143a88545241605342a382c10a1e065c1028331057617cca5a92870ada15dc11c868f0ac118ee20e863b2052404c22c865182263b2231dc1130c0f426c22d84571d590c8610b8545241605342a386190ca2)) (q (ReplayFast.packedGroup 6 0x14f4303890503b20fa43e3886891a700146b148d1800a35ba467c14705520afa466c037245923262bf85730afa15e49e848a384d209bc79c488f9b020e822b3cf9f0205143e3b991a6892b4584221c26904de3cd2175cf4d1eae0bac76c43cd86020e820a3c3cd119a15cc011857d028e110c24a8543043203ac30d850f0ea215142ac8539088e223c08c85670162228c49c89030bf224ea451c8a311f225dc455896a91471dbc46488fb114625d2464c5f911d222ac486488f82262c0c23a474584fe146224ac3cd08860b12243c539088d110e4668227045218cc15d81f527f2007c2bc83e5a75e100a0a3c3cd119a089c114814707ca110c31982bb03ea121c00f8225044e006404191a0890f1dec2ac84f5090e235449b8213092a25049d78ddd12be23944ae89c112c1121e3bd855909ea122c24388cf11a24ebc6ee88d91192235c46d821113811c0611282270ca3271c7688dbe88870f94466857d0ae61874a6480230886006438043e58afa233401184430ae60af4075850f0c3a0f9462081130a8e159c328890f0bfe25da328c5fb0bee244a2b3c225044e37ea1f2c7510afa15cc30e821923f604643a48868828f0f34466894b028e0af4075850f0ea20f944aa8935004a007c011801923f6223c27a848d127e4f3c28889590cd61d144a68651129d051e1e681472992159c49f88d3003e0894114801911be28fc482807b1b8637342a3860691bf234c466894b127e123c447456791a623344a5893f091e23c4a178567111f08942b9857d045218745c189048acf23344a5893f091e007c00c8a3f120a01ec0598dc6828f234c1e682270452051c2b389550c660aec0fa88de8acf23c41e688cd1296124406f890501662e7449a414791a623344a585730032085c29e854712a2256c4a683e911be25542b386270922051c28b8767044a08a4a6489050bf24c1c2418a9d111e133c445874291d70daca5941478a8e085c46f856712aa25344ad814712b219bc466894b092240b42fc890491bf2534012801f004600646ee93af126a19ac3a289590c32253c10994b0919b03dc31e850e879b0b0446683cd07cb076462043cd879a233439c8606879b233448d88fd044a15cc114801911be24641f28483079a247246fc8df11d613d448ad20b057d23ae48b821111fa08941148a9d0a22145c48e891f1382248a466c5430a8a249447583a7158a23f448b87691242064c52b88cd15e615fc01282250452247425f932b122a45dc408880b053a0a7c3de888b1e8a06d4266871295e7245c10888de922b245c3b488ab12422b14579891495ef0a647774af5841e01dc0c24ac5834e2b12579c449041a0f0c40487ff10221ef40c880f90a862494376917f249e45e4896829d264a02540198f7a8c6f18dc15d473b8eda041a38ccaa30dbe1ab41ba47178e321cec38b47479062214423e874709bd2bc601d859321d12bbe13582711e6d2b963bb8f0c95c70abc1604adf8d961b443b049cd8c661c3a4e5c75b0ea21b62460cee91182272c4e64087808a021a56ec76925360efa562c22b04521c141cc4ab792f20ef2559c59307a92ab6a3a8e3a8d4b1e7c3524aa38eee1b62352c80f077905ae352816a95371dc4a2346c98d460d5c36448f7832623da251c765094529be108942682d712a40b54a6b8bf245e23c8c5f122f1130e3c884cf09863fea531c769020d29867af8fb905323a9252fc769077d2966106819303691c4e37587690e25295e059924e947f0af40434a1d8f023ab250cc29f1d412856356834093f311cc06c49e19f960bc47ff49cf84220daca1349cd9e52132c81849cb89ea3c924e4c33304bd271e1388e6c938b434498349c383ea0aea4e0c36f296126fe16984969373199425c49b38a2a4892396c72d0e421d824d2c4670909127ea5f849e93330b4c1bf49978b6a1adc6a149938e4649a24c4d0072056135478d497b9e3e132c81349738156111a4b8c5b50d56350a4b7c5290e0d25b6318949c92cf08640a649658b321b6228ec3f124e214722efc5df0bc21d824b1c6b727a51a5e32e8696849b418c126494384fe04ec83c488788a23faa302c81b2172181243ac7792201217632e84be8f9b1d6c3a886e08f53162c2c485851ecd1a0634086870b011e467f184c51fd11e062b08ec309923b2a33dc0ad08e916be2da86ab080516b622c803707a5155e01b91ba8a3b1aac279442f80760f4a073c0ed01ce110a1d6c65505a10e9673784591ead0e163608f5e864f0aa49ae4283806e025405f87910f32417c41082830aba0f4a184d0a31e410bb62808169273e4e62165c69905750b269e78082852f18c4a1241eb87c607ac1f042878ef2144c8fd4285850a01ec03e897a850b266403b89f084ff1adc9d0424fa0022174752424d8aae3c82097c45d08b604bc7e84245a7622662121c5eb0a561112101c0ad0bde0a4a100c661097d04be0978449222a116c1388f4c825f112422d8455025e107471141618cba4262097c3e1235e0f8c2b78e21002a07ac8938e24818715bc2bd869680b70d548c94059a956016486e835a80b30a04100820303ee07f41e2805b1b6652ac8be8d65018600dc04a81611a22090c17382451ae2048418e830f1b6e1e0426a8059025d091612194ab0402080c3a981f703fa0ee43ae8d8f05fe1e0436e88b28487) (q (ReplayFast.packedGroup 6 0x1e948718ab2962301048384af38cb62cec59885f7167d2b1617d93e88cb74d8461285ff1899030e2cc91310186196432d88ff0c35250e35585150dc1054e35b817502a6250c013920303460812530c75b0b6a43541ff4a578eca4f1251fc20d2976236a062c661018927e683191aa938323241ff460f844e1c6c393860f223d26fe3bc85131bf925de32290cc925f164c4974975861e0eaa4b5c6531aa11a562bb869492c3075c963494d802640722b4c3050ad124be17991348cef1c2433b492da102205c3f681210caa4cb42c99081121a20741ae92409227023c01349118076054487183d0921f162401d83d6921b420401d928c9217164c89e93908e7f1cfc5fb8a2906d22df2484c7350c3d1e463c8864e920f0edc3ba86fb01c9240e1f183e1002615b41ff4901a4ee25d231ac3130c6923fe3268b1091cf1834309858091bb00fc8d846838d161a0c2c044af8246132c25748d989ea43ea46ac2fb1de91b7635586dc919f14049de48cb8bee2252464c06b26291f1ea3490d50f8e1d4420f91fa8f8f51a43d1c7a321a91c5e313916a81eb03d4013469184a6460215cc399040a0ae48a3457f8ed217fc9ca457d8326453c9bf9380869b4d7483194cc829f0004004814e837b048c25841b59ca6404c2059028813f027c0de41598eb61d4436d40e58b625282068d38122e61c5a011d1690ba100660a382a9057e0064012857f0ae615f42bc802306b24f42011c0250046034407c815900320a040a382a90582240c46a892f11d21dcc180820d077a203440487f70fd647e4072890b120e321c0da86f90ec213a490541b58afe15cc2be85790a861f1a0acc14707360e7456288e912262434481820d265622ac8bb8193102220243de88070fd606d483580e5006641ca068c019004a051c15488ff069a0afc48188d5074223a4562820d121a0ef406888108033008c012801f044e006448088c911fe056413c88dd06ca1a44465808311b1232601282270456240413f890b028e0aa4464892d1222233c15f48d980ee3802467c02506e2140446a88e912060824a5889088047243c4738023028e0904012822b044e2324467890111b2240c4968823067e24440b2944300de23e2498c7cd24b924be46a83a6921f239c0a38241004a2404487892d0b962442496c22b044e0dcc50a4927881216b248ac3c50b5a00dc8ad48ed84ca3b4a1c1c38303dd239e0a38241004a007c1128227003224040ac82790d22020c6f4469191aa0e82068c7bd11b62422011c1470482009448088ed02b2009447f8227045615fc00f82250ae6008c00c8a1511ba239c04188cb01a24cec03b85470d223742476c1470552236415f88e7844a089c0898de891b30094113822b028e0904480827f121623740b482a906e60b0415f89031222208c13588f8904713d4905452f8242195468d4279828e0aa411582270af208a446c4025828e0aa401289150581056613c897706fd00960a382a90a5e0afc46a8279004a056441148e18ee61eb618087ac9047089c11482251e5a37fc6f54279828e0aa4160857f0ae60dd41bf83a107561ab441186e2804b051c15482bf05822354011801904f2036401283a70e030c042874025828e0aa4297827905820094115822704521c04470874f0e9a1ddc9cd839891c3007c46bc2970c9d1c060a382a9057e2354011801913f109e60a3827905520afc16088d5004a0894113822902b21c046eb8dfb0c96235c11382251bf60e74303801f0af2256c20148d7874e23b428780b9126119ce10890f68a5f089c1128de902b3006400f94f0804b051c2bf822b004a007c1128573044e08a400c827f0a5e0dd46f481590106044c04489610842145434a91a511ae09044708927125e24b43c3867314c1235e2b9857f0d2a08941138f2f1d9e1e1c47341598032007c11382251bd2020c0898961011214bc115827f028e0aa42bf802504520b0446a896b02b222cc7698f5b1e963cbc4a6824121ce44fc530452f844e051c154801f044a00644df88d71bd214bc04149bf844e007c1128019137e37a42888088937f089c115827f0a260df24a6c22504523a9a46bc227045609fc0a382a90626235c16048d9867e4fac0fc87550731235e912837c91ab151446a897711ae2364089894c92b309fc1be494d8a8e181c00c801f011208942b9822907d2120c4df88e312b22534283841f153926fe112822708ae116473c82651d09269601b83d092ef235c00f8019059202224bac28104d2347a4b5c6ab0a2a48824b0c26f044e08a44af829923b5257e1328e7e83fb07f43b0495d84fe50b246bc8d50a8e0894113822903b2375c46b8dfa92b703b44d248938922224a4aac281297925462298dd2855b037c15645e9856617a24a7c373137d252e18f91449083199442048bd826e22f216ac16d05a920ee289883a928311cc99e493f8d4e52b2002c0051a1924ee0028d869273001466c4937800a35fa49ac0051a5924960028cf6924700146d34921800a364a48fc0051b3d24760028da8923700146d149198552051c787491787664d42482c3cb1c8917a62f493c291fb0d849fb48fb8ed24f1a47cc36f26e1239632e91b291bf0d748ee48db841a474a3fac3550fe923662a388d5044a089c11491a102262e0c46bc5450c0d23562a3857f0ae615f42bc80190a8a) (ReplayFast.packedGroup 6 0x1f7c6d98d4b0a3a43746a9858f2242228440d90b910421e6497b86e9288619043ab862d027a08dc8228571002e0b841cc83cd074608542a487090232039c7d88600827b1d5c11280f906060c6c180931d027a369c11989129b7336cca21851d057a4d7423b90770e9e36dc6a0c3451a820dfa6dbc7df1b66147486e864101f20df44598d531a963544609c40b1825368e3ef8db30dd24234a21851d00263f5c11c904521c233843b983010c9d1fd698b87888fbf147415e8203190e1f7c6d187f50805368e009801b215608e23efc56d0aea1f7c11c47f58a3a43746d987f50a22108a3fac2bd0406321c6d9908d0432368a120c2410fe936d62048e2a9b6714740218db106ed369e1738303063633840d58825006e02f21f2d2e70ada018c08b82bd0406321c1f293308a3b0af49ae8db31bae36cca2187890c6218b43a8875b057a08a4a0a801b262e50946d38cbb0a2a1b642cf851c9b4f36cc15e878927fe510c3ad935d1b4d36ce3c4896d1b63107c9054dafa6ba37a26d6c575080536ae1d383ab1b530b4c1cc4da79e9226661a28999068d368e3748119138215d488e4da1857a080c64393310aea4d626cfc8390949366e23793469b33012c9b54d979ade39ca6cac26b1f05364e1358f849b2316b422c94c09b1f10849054d8d8ba246dc2d64d8b8db62dac3704d8983f233fc0638d878196359a6c2c33106f933861818ce09b07070c1c683a69b033ccc6f94d7f9eba09c47194305860a33826afd2b11abd35f65d583a6918b4ac4462494d846e41142b6894c9aef0c0c67d83a69ae715b42bb868e9ae309c47254d6f84e2371a24fc457093e43126b6c37106d62aea6b3c8b106f935961b8836b17d1358e1d583a705fa33ea6afd3571162330a6adce15053637d26aac2411765354e7f38e99053a3eba6a8cfb31d3a0a747f94d4b9c1e38cc14e8dc49a930a7c7f34c01919230041024d418d6e05d41a282ff04fd34fe1fd83fd0ada499a677c30319f517b62f683b919ca0e446774ced866a08123fcd4cd04fd17b61dc82910ff217b46764d3b84e637e269ccf471a720a748024d399cde0a6c7444a199ffa28647ad4d359bd2240469a428f851e0e444e04d35a216096a699c303061e0d0a698c253004d0a3e148828f0aea5002696c60b0c221bd46684d278e4617843104d258eee1c8c30886d71a11348e5238a2713b222ac5204d21a59646fa68bc6b1068534561d394110755073601f90a5039923760549340839b073446e4d138a724a82486c4d512193446276876099ff0eac67f83a69a1f0d1c43e8755201a338204fc047013d34360bf8f1c96eb0b4c1d3484985fa0c4409e44158bf22dd2203c3b70ec2212437f41b5836a105471f84071c95105620784152011342e86087f89a1352e436c4cff85fa0e6267ec6211b9e178c0574199818e0662672c5ed19c933ee382935e99f31ad46be840906b5237601f934d11b933dea0c80d899eb067c102813307310b6606480cf004e0e9c0cf82d899e752f48e74cef840a33b619a876099d323242014ce587260a42671c661097933861cc83a6886f10dc24249938d6a264c1ff408d89e2023266fc5410e0d3376464840099b740ec12c4cd98eaa0e3c1a347318e4a1cc266ac60b0ee6334e308872319a31ac43b04ccd8eaa0e3c1a142b985a60ae2665c3730d061b6a1e6c3cd074d33267af8f4b05e63b4a663c8c907f933160658c1899870d141a382fd06fd33062bb84bc99030e6c6404cbf93961f343418374997b1a0c36c4cbb88461454a124cb98d5a0dcc54d4cb78ee2533a61fd045046e004c61f4cb58c660aa40a383bb0eee52e43b04cb3a216097a658c76122161ac412f4caf86661d8216cc2d9073125963aa8965195b178437fc6ff0b011ace8c686b30b0132ae2098f609953166c6e74c0d8c660aa40a383bb0c223032653c3bb01ca4282652c4cb09aa3b1a651c6612365328672e8e6709923982398c7310ec132763608ea0992317fc8f24c898722070c1d346b581ca0ffa358c6b50d621602642c4e91e4117ae2f587609907141c9ee4c818ade4bfa63fc6cd0da61d8263ec2a9028e0eec14a8623218131de1c9876098eb0e4405492b698e30e7487f46d78d9e1b5c3b04c6f89d21ae2636c30127c913c603584f081b7036c3104c6b8eee1a0c634d4b90db5263e05c80b7131d319e0598aae98cb177c396862098c713ac2114c57a0de21a262ac6ad0db5209672d8e911d323a7c09088251221314e2ce92ae987f15b412f49c98b6e2722616cc0d0c35307e11f82810cce0ce42ef85809833097c0cb88b10409304e2c78457093e2282607c7550e9a1b6a4ded3930812105c6f849bb937626dc33789bc830f16640c34c0da97242ca602c7272979300627583fc8dc740742db86e324d12feea0c80d497b7488436f859929712f3e08a810d04091a5e2cf8696979b43d491548ad87564dd419145d3979e48dc45644b18aca174c258851b088d2f262f293b4977f217c2854bb78bd6111a299c53303f910e60d28439015d0ba65db82f505d23bda5dbcf0105de3f1a5d5c1a3033e009a278c4f123512e867eb940c973b05b409e4b9ba40604625c3c21523bd2dd60c987670b8b47242e2914e9233246415d4b6d855e080a5b1c13b0cd24a3a257c653095d2d062c99140962f0bcc99647a589aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9a13cc0010c26183430a83b904f21ac45d982db1a2e23fc685c38f21b615041d34279844e08ac13c833f074e033ca2142db8b022ecc16d8d1697675114a2142dba79a0b6c1d1452f86ee2dbc1dc8219057a000439c92691a7e14bc9d78bb323ae0764a06854b0806321c6b18d0a8a5f0ddc5b783b904320af4000873924d234fc2978cd29a7f40740098a032075342e1d583a705a633ec19f8ceb288533a686391d50036100a669d269077237a480e8013003601a450191d51fae33361d583a7199a36a25b7c37700022dbc10c82bd08e642343748cdb1e9132fea5e868e96df00045b7926906ee0df415e825b1bd1304e1d387d70a952ece10c86e916e351a46744b6f80021c8c3b9837706fa0af469a4a03a68e1ba24b1cee312bf09ac6ec47fb9aaa2dc23c3c589061a0f3a1b3c7870ff60d7c1b38a348d6b419c9144377857a4d74000837708ce1ad24aec0451aad1ad66d880010c9a045c0878377190e1854031920b0a8a0e9c1db86b5072a30023a9c3b9079a009c45887530409250e7c682651ea5244e134826f1e611fee084837106da280a1bbcdb106ed1fd64af8e6e8ea7065c0cf83a68af302bc0cb81a3074d15ce7d78e9905323d4a1f2c1690ce50e0e2cd924686ef0ddc020838307ca14be1bf82fd12b90f961bb804107064e24a1643cd87721934325860b19a50e0e00082bd26ae47546b581170c9a192c1be8305000249a49988c870bc6111431085710b320e0c17288bd076e02343eb4383864633ec1d143058e72000216ccb711766309c51c824117b9070e31985b2800f0edc10240018466001c00087770386012490d92d90db509ee20b84112011070e00382bd00021ddc32793e10c5e18b483b807504f6070a147c6d906261f3213dc1d900960f346cd8757022a2f3c46489c10732100c20d822b02ea32fa0e1c0010eee193c317862d0eae41dc03a8007022a04340898233057a4d740bd81f903860f341c681a7068e34d40128375062632fc2d2931d09c651520bdc8c91976270209ec1d3060a0eaa03ac7530ebe193a004c29b1c210006000837f06fa04f40038233057a4d74a0e8cc300d60a5c327874d0ee600946c4400180ea101409e8007022608cc15e935d0c8203e4147822521ba08d48288049243615b42c18009116600049b44009a7120d145d1806b0146321c2014001926e0004a3582e706360c0c6ca826b044235147c68ee31f2e3e1c1e28c130062115c4508121125e13540bd81790caa205ca4385c10fda03843fd838305a100061738e2d1c0209ec7158e350002002486288170606091c3f692f91c3901d6003811304660af49ae82d90026006c00f806b07ca08d42978ba300ea22cc9b4452fa90a0df203ac2bd26ba0f9486e800720a2160c16c801f002608cc00d8ba31166044c2a4813d00aa08d490d827b06060c6ca3582e7022a02c4297864f0ea61dcc46481c300ea0e9a297c2bd26ba0f9486e800720a2160c16c801f002608cc00d8ba31166044c2a4813d00aa08d490d827b06060c6ca3582e7022a02c43af83011192070c1e680759aee0e04691826b00ea3e347cb8ee31f0e43140909015075909ee1738e0f1c0238d471582210bb616ac1e28303063638746ec852f0caa00ec090827b217d1526a318515882e36d21f2c2d900d608cc15e935d051e330c1be42d9827a001c08a810d07ca089411a9051009215b487083ff080241dc64387530ee6028c84782d901b10f9611982bd26ba0a3c1be8cc3051e0df409e800702ea0a5c200864f0af21d343b98d88851f001c08982bd1b5d04f60038115021a0af45b7813d00d6342a09ec2bd000e2dbc0898229014204f49718575021a46ac201828f022a342a147c6230096318a09ec007057a4b8c5b78575021a02848d58115051d001e1f2877720ee193c0a983e50eee193c317862d20ee001c11982bd26ba37ec86e813d0db6152465d931682a718bc3168777057a4d7408b806312da5094040841f128626cc0a9857312c60c4c1ba41538ebe1a0c0a98cbe87cb14541f28601861e0dfa1f2c3e50a2a001c11982bd26ba190430088b3068a0d04a2187df86064042300d0dd1fce3e547518ff3081216242d585ad25ee09ac40c8d4b10f2018c2e88d3d23e2107c7fe43e58a2a43740038233057a4d74101923507ca11d443494430cd626641be93688a2b08cc15e935d0a2a0df430087df00c60a5c3c447dfa886330a300c51506fe08cc15e851da6ba507228ac007057a4d7428a88a31a71145611982bd26ba14741a29443000e080c6d0841d08ea21a433585148a3b001c45985159eba0af49ae8eb2800f08cc28e80070eee41dc327862d0c5e04f436d86d90a2a152420145158a2a0ffc2a4c01325a104f611285a10d0608da003cdb32886147411982bd26ba04f400342338e9e3d3a003c51d21ba36cc00382331a7e10143ef864101f20df44598d531a9644846a8858f29822282119cdb32886147415e935d08ee41dc6db874f027b0d141a382ff06fd001e6d994430a3a437415e935d1b4636e43fa842309d2350428e90dd1b66368c6dc87f50846138c20287df0dd203e41be88b31aa6352c890858f0062228497b881710421e6409e864f0e9a1dcc0038237208a0e8c2b8801725a5001e1e282e706060c6c6708da70f7206ac003800b104a07a44888eee827b) (ReplayFast.packedGroup 6 0x54a1a3c77702a600949ab8113068e11d4220854108e3193c83b931888831ddc1d583131ed90d1e3bb8019057a475430686131a120c4c5b74153804a0af41a383ab074e0bf40a9837d2416146435b827f269e16cc371878887eb069c2a54347821e045c012815306fa0ee4a168175033b071c1024153a416144c3bb802500c625b420092690c9d00969e7837f05fa0df415e802526ba09fa012d3cf004a054c0ce42d98dda2b720cec019057a08cc507819c804b009423680250b3618842f18c871b9e349c93d864d0c9617c40a993cf21ba10141a482bd0002190407c837f06fa0c4417e83b90ec21a6c35b8333104611c41f486e9206e005c67f8399278206ac8d08347013a0b645928b2d165e2bec58d8b290c521d9427e4347938e3cb404a80bb0f2620e4252844f04e2360216cc09d05b219cc0b48b1d16be2d647478b4e85b328044fa852513f5054e6c78024818b118c85b4025818a0dfc06283ab0746066c1db8215004a1ddc83b864f0c5e05ec01287770c9e41dc0a940c5804a0c3c18982fd1b62031400c82bd0466283c211935d05b206769ae837d198607fca2181711b124b8c05085752356100a062c019057a1ddc4d990770c9e01d42d28cbb263a006c00e806b097650546b1819d1fad02764f98b4502d227cc3398b22804b006415e864b004a48741d583a3042a066c04e842326ba23241bf82150d9e1b5c1ba838f068e07fc65e9442813b00941d183ab042a19343258019057a044c087807f01020dfc1ba87530bda533c2bc84670c9a0064934841f12c9009617e8db108824f3c04e8473057a006c8ea83f50dd2009204ec423057a4d74325864d279e0b6417e9299003202742da84c1022a04348eb8607019e03240668d6311fe0e9c0138d67018a0e5442444c1857a4d749e782fd288647f41be4441857a36c49ae842305fa4a6493493cf05b233a404e801300d6280c01286071741009603582bd26ba00648468fd700490b66274941c813b4a643258019057a33a42018c8705b20454303809d19d6358c0ce80cb1ace4c4216cc2bd26ba00643749443107a0096687837c8003000439c8024809b3594513836d14890096000802525264534a2182bd0b3a08dc8828013009a407412c85b71a650136012800121ba45342ce82bd088208dc187910500264a4ca2184c106060cfc459854905b2112497b804d0052190407c85af2416138c41245afa8d20ff216cc8b30c42178c2e382d88983009400091050026167411b830f25ee1104326822518d21b6c2f18a608883000439c80250002167411b830f25264534a2182bd21ba4d74181833f220a4bdc202908d0c9a01340148017044a190407c85af0892183463488b3088215dc1f880e505b61c1426088258f725194a4484a50b1252fc1eb4441804a0004882801325264534a21859d046e0c3c15e90dd26ba0c0c19f82250c9a4bdc2d7860d18d222cc2248423080a4234173804d0c9603e42c086610f7251a420184e9080e0e9c0d58825291211044b1800b122116be01290dd00024a4c211914d211a193488280130b3a49a493d86210bc6177c64385af18dd35063588998934b07e405788b0888300dc22089a4997b031c0658cbc9a0f02742014ce58c22182c32694b918d21c6c47f468f8b321a3a665c5e526b132f61dc88b1004e081409b8346976316bc2ef8cbc84f314ac38341c18d5a177c665402584f207040008025241608649e7851308ce11cc08c8c8701d20ff2581c3591761009600081c10c26183430a82790eee00945818d41293e2f6c6348b6f18d618bc289895b25212dbe1d583a3033643c48984b03857a0004309860d045245f467294b911fd00960e080010c2600945818279057a000435d86411a824d5c8ea8d5105020d6c683818316de16ac2048d8c9aa309e40e080010c2a009408b810f1a8235ac32586d70a2615141d583a706e60e5473d4d4b82ce19ca68bc3130185009600082790382184c3068615004a0c4c91380c2804b1ddc0128d088c0f02c40c143058b32489c68b41c18c0e000423880010c0e09e43bb82bd0382482c1828d4b0db6303c3568d349a9702c42cc86cb1a4e060c47f4ca98db6532c3ae837708010c1613c920b0d9e181c18287770002192c0ec8c128c0f0004303859b04f21ddc0e0864b1a4e533c15e8ca91a6935161708f3a995309e43bb80010c0e166c69381c10c9642343b086ab0dd20c149348ca919fe08545b846078432181c0e08001060a49a415e908d1a7e37a2303c27924161b3c00081c10c960c1493486070eee0af484694430dd2046469f86d70bbe33641ba831100a6480c4248513108133666658cd9074535069e782789a57349c56f4b718dd242345b84d179a4e31fa0e0c279279e043c08b8001060a49a413c877703821d543ac8d270b321b643fd935b04091fee1ca83a7033a43620e0c00104f21ddc15e935723aa0e0c32594cf038223fc140835b03062dbc20484590ff52dbe6b082991a55070613c81c10d9e482a0e0c27903821b2c90541c1860a000413c8777057a4d5c8ea927b0c96533c08b810f1ad61d743558e7b117a3cec1918041038114be424920286ef004c50188c884f30ddc0008b6f0a5e1854306827904320af42a2847302320e9ca2186e9223a33fc9ae8cd899bf2fac6278a47187a501456642db99be)) (q (ReplayFast.packedGroup 6 0x9a1dfc76d0ed22da21bbcaef1c110af610a80cf02310a4e3b683be84832cb44ff8a9327ea2da204ec04b1b3501d647f80258bbe166438d8620800301d4000854322d9000604e80010482080c03a8025057a0a4c86e8235046e2534a21859d046640d4661852e8527027403a802500320af44808de905260ddc1e683e686ef0af40128075013a0a4c2038de8852737a412c825b06ee006c00e85750aee07c410a829305c205ee44783aa813b02742a1807522da027603a9011022601bc00082410406009400c82bd02f61dcc22383cd0c9e1c3c2d981750fea4584411809d08b63ada223c20323ee14bc3fa916108b61ce475b417b804a01d48088901021e044c08b806f000209041018019057a0eac1d1819b23be430c223817510460274292903502f610847508ffd08b63fc2292c64b0dc61fd48b08459128601142cd8cfd1161111e8088901040647dc29787f522c2116422d89431d6e192c326927b24d2166c8348c648483009403a8241057a36bc9e7802500ea0904480877702264d5c6b585790a821ab436d85250bd2193c83b844708e9149601287770d5a1b8427a86db0002006415e85ed0c9e41dc317941b0a4917b61e6927b0bbe166493485808af31ddc6c582330bd20e0a2a0c113048224043bb82bd0af217a4119864f20ee11d436d84478c5a111c39b8541075517a63bb8019057a332c67286130c1a2dbc6344579848224043bb80190af225b432745799996339493d83a31a8a1c0c0c38c0e84831ddc97b823702b2437a0bdc019008a0e0c1198d5e80eb090403a817b004a0af4284942c880f0ee466983e7941e0af410c877b221634fa120cdb100ea009415e935d1bd20c0c19f834128864534119420384062cb41b589fe84070db41b889ee80eb080c9058241004a01d486e82bd0ef611b45078d3484830094905820300ea437415e8de904b2096c009856d07d101d686e81170e922dac022842101121514236834707ce01d41918571117a430a101c17b004a101c10182bd000222cc2a48b2115fa2cf4586824113e10dde6f4890104b2336c0098a0284070af4203935d080a05ec01280010c8203e4459837708921c0410c93af0a8a14e41d394651bd20edc25292f7063620e440c8579141e080c08690512846160c3dc83cf16023e322bcc2bd26ba37a429c877b0892101432080f90c96441400b802904022092101c2bd0dd211d41018ce086ef05ec15e840726ba009410c877b275e37a41bb807524be42321bbc377052e193c39c864b0c9a49a493d859d0d723192203cdb1021e045c037920b09ea05ec0128001116615e438085e900c61dec2a2840719f20e9c28c8759072a2eea2f4cb21161a352c4f845799b62482c0bd877b0f5a044c012857926ae146493493310c961dec643867109d214f460945c7832e35f22d7cf5b04e238c22bcc001116640d459885cf169514be57f8b2316962c3c12089f28a4b01bc0898a0d10d24e2459189f306d602721a3c0411a0105ee3bb802500320af4140864f0a4a482c9e7851302f60ee4a6786ad0bbe070460781871a16101c1a3417ba416144c9e7821900321ddc140864f0a4a14bc97b86cb02f6151420383a7076e23fc1ca8cc68a5f1ddc00c86db0d521a9c4738ca900321a9c35488e70eba0af40878d6b199639ec0e388bd074e33ec2a5417b920205ea292d4b70d522a6a140c62d0c5e1a0c0ac417b8d1634aa0b9c281221500960b9852506fe144c0128773003214941ba83cd02f60e8437d837f299e18bc83b93cf07f5149647080248a3b192c30587351a4913f6844868715c90d1e98d834682e700943b9801902e60dfc1be8301079a193a0b9c01902e60dd41808773281624fc32786a9201905ee2a3802482e71ab497e893f0e3e1a1c8928cb682a7039466e4025804a0af40a9817302f60eac90584fd06fa146435b851c89fb14e43bd821924160e9c4ba92b9075600642898407283e0edc36b864f072a26e4239846d28860464029852e89832cfc4f88b21150a11069fa8b34880f18c44ad9076868f4d748fe83fa82f715140b9c17b02e60df41dc837f02a6009415e920b04321dec28c86b7283a34fc3178c1282f705cc1bf837d02a60094a1686b7283a0af410a83b91a7e18bc934878882e7054c0b9817b068e00943bb864f043236642a594430bd2358a1a3c17b02a600943bb864f20ee01d40ec82150c5e1ba44e0417b82e600945c54173868e05cc3bb82bd0c9e05ec9f08d630a9505ee0b98347074e1ddc327862f20ee0edc0a9821902f50d1e0b98153042a1ddc327907700ea18bc0ec817b8dd205ea0b9c7770c96482c3678c1324161b3c934864b0eee054c00c82bd042a05cc1dc94cf0bbe34fc66c81ff288605c465e4173a41649ec94c864b0eee054c00c837506220bf41cd81d9042a1b3ca21908d00a6046436b85df24061c1c294817282a7009400c935702a60d1c1bf837d05fa101c02292b11ace357c8fe887d11ce08ca203c153004a4d5c08982bd080e11d410185451ac61dec2384407868e0df41dc8153004a043c08b80190c1a184c35888ff241615141d38395285208121a3c95d0eee054c012935702260af41a38475040611c42a08d62868f0d1c367877702a600946b5810f022e0064325861308820eac1d38373076e101c36b839518020fdc73d44418a8a) (q (ReplayFast.packedGroup 6 0x152c25f8467089221f43d48ae302ae140c2418b830826400a0abca9d0982173c0ab408580c6022402089df132e022c00082c1021e35ac9ab806f09ee350c2708577057612f48e588c1010a1d8c1f2894d0b9230d45f088cf14790fde01289df08e20df44cb851909d614b437f83f7293e4d5c6b5808b0226043c28c8117040a1694250819d0ac51bfe4ef899701160004160810f26ae4cc4a668575133251c2250c475094214e42a285530bce0fdc0d486ff15dd14b64ef808b000251ec30f895b2661128623a852d094113e623a852b176d11c6012808b0ef2259c28984f906ea0004160810f26ae277c2708471299d277e5de949c905f1bec65b44f9804a022c00082c1022e043c0898d6b26ae0dcc41789670ef2144c3678e7b09f2071c1d38395034e0e44461854b13be11d2417c02501164d5c4b38779105d277e15d8d631f01271e2bd89c6935730ec2e58c3892e7277c200482f80c6144c3d1840108ce090c07247199a2611d2250c475094225ca373c44b1d711b4e50782330965156e2ad86719db651ca2b1c553163a152a2adc2651dc914760b38bc087cb323c53383e5181113e6180873088bf117c28e84f90a0228b228eca3509f6302222fcc11145e141c60143cd8a8a187a0e8c0010c3d06f60a5814913b500960de81d1079a1b4c012843b857e459c16243d580020b021e6c41f03a2009484482c5037b4f3c0e8417782ee3da20c1c4c51d5505de7b284c51ec500964ae80250226060a012c1d1279e074420f8019058a14743bb80250c26183468b8d08804b018c0418029058a192c0e887770032147415f91230e32077c2f886bb083e2574202834924f649a4012830506ea44344fa89b305ce2ec465381770ce2418c21d82bb0a36109487f8d0911ba09dc1cd84bd0b0608144608207037a2d0c4cd8b57164e2a2c3c880d1016a0f320dec64100de1b9c1ea81bd05461f9c3f287bd0f42203c55b89ab156a483c0f1835087ab0f5405b82a508be20bc3f343d5932a02e474041bd87aa205c421830d04ca158c2ad8eed037a3e9a373c9b717de2b4463080b301a21e441e6ce810dce41ea094ca5d079a37bc3e587d10fda1e5c05f8eab02523a4a2b5d3350ad50f3652e823083a3018c1be81d105820b1408781170102107c0b791fb0e9e1d343a887750552051c1e683a719fe081414488b093bf436c07248498c7a50921e6c7310b8d0efe2f99062849b2ef4a1241d186fa107c4ae8063000200640ef8719010600fc0e890fb0ef614e40fa824c83a3107c87d81f503e6081c10b877b00c60004891871900320dfc1be895d069201bc15f86330c9e17c497982fd079a49ec1df918104fe09dc25e88c103a10efe00082bf0c66193c1be8019079a2724609424d877e192c309860d08ce21241008aef049a11c68e582ba877f11c423a41d183a2277c1df8c0918060bb451643bf956e202c3f18b4f077e2d545a888cf13ed2d3e05c82a493bf2b9c57582ed13bd2d168318f208ce319c49349063250d074662c8a4b05da317a0cec1d103390936126935c967b4e3c0134b25883e41e258ec42b0ec121163bc884496371ab436c4b0f8e56230a2f6cb3d0b962cea1afc5990bbe1c6c30d413386be04ca299c5e7087d0b7e893857b213104de29985ec8267281c1b58b7c800f04dc099800705bd2c3608485cf0b962e224dcd3ab13712c0e2f384449603172c529456b9ec215ac7394aff8ee21b6a2f5ca3d170a050c561435f86ca0d7c51445e78bce17aa25dc52709752bf62ed8bcc8aaf155c2d647a38f464a4257dc36f27dd2be665b83748e3b1c744fa4af1a99e32ca147c75b0ea20a3a52ec03d14b92bbe1dc8cd095cb0dac1a98a1e95bb090c3b0491189aa2442323c64713e52a6e1b589fc8b7f29441b58bf4869f16fc1a7424184822c2c1ac89ee94c32dd41914a5d806a00e472e4a0393fa2d6c27d8b5293eb1d543a686d8889b1dc422649ed953651ea4e3c5710c3527062e685cf15f126e661385cb184926b62e58ad892ef317c2e58c5c929b299464b894d180d25b65f78c5f149631643b688ce929b233c6464719802e443a186c5890619185e44d904d199d0c3618683d4804b1ddc1dc86ad299e0dcc01287188c1f185c307492d8b0a25da488c2f312591c5e2448716919f0dbc46744dd84121372292c74f0a4924063058c0c91cf000463647a580761e92364c76d0d91238626a8af0917b149c230856f088a00842b884be911f0c0c1c585710ade4dbc14a45818c22182c00c858082e708fc0b9488785f63832424c001057d13760b484dc907b141ca024837878e43ba412d3e323e9208e831935c8f5b3f9482d8fec8f1b2fdc5fc866f17dd1e261b889ac839b112462b41838162060c0e647538ea6115c44347539fde112c7f94487890e11d239bcfe11e0213547fa46a78f1a1a9a387c1450cde4efa383c34327c622c2380c36d06d629721d2c3a51ea51bd69f18ba28dc70da460446b386c60d8453346a794520d4c509468b8eee1b6a343cb03146d18a63b488368c0f465c0dc45eda3d608022f4d3b913fe4fbc59645798c221dcc80686f52319150689287608a5f1acc3b0405980b21132292c2270eaa1ac4461444da972342438d8760888f113471b4407871e0bf498943e787562e1c1d1424186d60d4c4f6415784822d520aac15502ae) (ReplayFast.packedGroup 6 0x70406b824112fe1a9a186c77b0032182c308818718d1091612290f885db1aac9c34281827a0b6c32c877b0032151430a86130c1a52e45ed851307560e9c1408c6b076e1d841c982bf13ea03cc1fe42db8a2e108a0e9ca67145a0d8c504413d80020404101813d03a61aa43354267871a0cfa0e9c65902020064224861311660d9c4ca8fc305b504f609e86588203040432c89312912074c22c94648203152432c898f0c965194186877b000237a4a4483bb03a616748c38239002e040487c94c30a7a37646108201099638ba080c6591bd2167411c8017230e027c4c781d307760c343bd80010a2e144467181010a8e160413389d4820332fc3ca82671376292c62f8c59020203fc176430d8cb21834309877b003237a418692f718d10c36320877b131e196430a86130a92519432583bb013e37a48c39105002e24a4173830d03a618342a285f1000213d400c84c10a3226a466f852f12f21b94314430da91223040e985490a2e144465f8ce30f2a1ee42c48ab31b22205c08080ff108638047178dd90b56421425782ed0619263e4988658848b263c12242db91660ee41b3877b0032112430a860d132a2bbc33382d305b5099e3dc8e3b04ce3b924d1c4bd0f7101d63bb86cb00e925fe0e980b712fe0dac4d149a998ce26a24eac2b11685268e1ac89a29303280458c8b2e82231da4088497f93020d4c4bf47538bb61d4a0e6c1cd0cd5270e6f184d51ca92696059835d93aa2a7c4eb835d1575266685d83d2932b006433588b30c1a25324c5c1ff13491c6e1f88cad0a5d1606602871b01ca1602498d14d1bd120fe67783aa8f2b3e5c1358e348d531aa405b89de8f133de42658ede8f0b20fc7fc44c389863fda3a9c5910f0a08c2383d345145a0dc460446a98d520dac3c446a993020db44c545038e0228aa1fbc01308010a163a98fe71e7e3f8204fc09f050a259c1624285813e1aa414282c5057e03ac2818219247a046204fc285013e00645ed85e50bc61dec37086ab21e60afc8318a9c813f0004354809f07ed1aa621190dd1bd20a1415f83bb056e277415a82c504322c7408c428580320eec1428659057e0b140da80eb043247ec025809d08de1d4410288c904aa233c343c0a10f29095634c825502ea341c458465b803a266232cc0010ef610ea142c285058a259c281c2850846027c2818203156918262e68b64850b108c000809f050a1824422922104821aac7158e31081a27c459b84fb1669182604f800108460fde14282030a0638c204fc3f70cb248641fb86590b36027c3bc86e1279e0064a5c85e5057e18241624659813e0fdc36f87790dc2108c35586a90cb21f340a6801903ea0f7c24283fa87ef027c3bc83f723f60b121fbc931013d0b2e572868685630ac405c80b713290ac656880b3136d027e1fb809f057e06d4162873905621dec2ac81f1220207cc666864b03ea0b2a304c3bb0c9643ec4ee89c285630fdc15f809f055e0ac4a4882c50ef644042ac8739074e07cc1c5833f116651841fb82bf05660abc1548147077618242f28de9220a167400a8237256e472c1ce8c530ef614bc27b46098846166c2368e4687ef027c15f86d3058a06d610c9284813f027c09e82c5043204346ce944b0c3d04f60008940813f2d3c15f86d3058a47ec6ce874d0ea24dcc0ec83a7013e0c0c82880491d16435409e934701b202841cc413da3f61d3c29c80c9294a1c1c27b946e813f0afc36982c503b247ec3a68d9d021a08641dd83f7281a06d404f9049027906d615f86d3058a07641fb940d1b3a0e9c9b991fb0ea204345a781b50c1248342b68a6126f2097c15d41b5857e1b4c1628d9d0cb60d3c335804d0bf606d232dc5490cb635fa1fbc2bf0da60b148fd8751021a2d3c234906307ee533415d43f7857e1b4c16280c9019a36740ec83a7021a08645a7828b18fa13dc1fb4b4f857e2d3c16289410da52d3e15f91fb021a3674211875126e6076486e804b24ae11bc06c92cb014229841654b1d800247ec3ba842308de187a52ed4cd14b91f5606c80a10fa92ade23980d684a7094c15f49dd8c9a277233dc67b004d0a3614682ba956b38c47f284110bd92a767908ca70c6d04de09b820494bb4e241fd931b0b6a0d12517c63d13e916bea108417081238f21fbc3f70b5d277600c84230b3616e434c935d13ba34b479080c520c527d607b82ba83a7074c4efc2731b8127761f88699183e428a430c2af10c1266600d81a92075265e0098d04929b1ac41a048cf857e0b1407582ba918300c401d8dd890fb29442fc8a548fab0afc162810d0575074e6e2826b1cfd056e0e983bb02b51d8e52185f9148d1bfe9b18bf485cb4e3c172415b808e34840ad810d022a04b233fc0a101b119e640e86c1177d157e33f855f0cf11bee4118f208ac7327475245319c5a09c47ab452d85665052250cfb31fe60a6c7ab4471a612435220ac7d506590fde1378d3a85c74e3c17143e5a6ce00921ead357090d009601283bb87760afe1ea82be8583292405a89dc82af43fc831402592ba0092042c4a90829009623892f308e20dfc1be80250116045c0878d6b26ae02141808d9d0a321dd429d85470d6e05d43b082050df606a2042c47106fa009404580010582045c087811301f235ac1a48063132e022401483f7010a05d427982050dfe11dc831853102de)))) (q (q (ReplayFast.packedGroup 6 0x122c54385430a72058c5458a95151e1a6c47d866f09e61d8454087430cc2080438185f1004204041ec848684ff037c475416395060dbc15c41058b9e2a141f58a890a2209fc543836f0422189c0b18105152a36744c6427f84fe29fc3518a8306de29bc40688a50573150c54a8c83151509fe541836f14de202c4458811106a201c406884f0422173c542851107d605d483c83f107e62a242539305131a47ec10c874d0eea2a540b18a870a722a2c547899f0a0e135c47d914f04fe29f4540818f0571058e3138489119503763128163150a0b0c549847d084e2a4400086310c6626345448a7b01be274403c820f20ca1e743cd87af10aa1fac46f939d01ba29fc546823f27120d2439d8a8288fb0b0c5498163150a11f454486310b922a42161c163150a1d7c3a882c313a211f454486310c722a4424c8493131a2a1c10c91fb050e150c29c84f5151a2a2c54a8a8f02d212a466e84db031e214c433914e88fb123c2468b68885710ac2a5447b81be41943a3879a85870b0c548842782c6173454242c382c62a1431280010c62263454480df13a201e410790650f3620c423e416382c62a442e58680820b037c107848906de515c44a88110f4220d423d810482c72a2c000898d13a218b434082c315121d6c28384a3150e035c24584270a762a543378163151a14449d7902b03e6061c27985270d5d058e337876500022634107837100ee058a213c9d105862a24000898d09462a1c24586810a0e18cc53d8a8f1f7e109c8c5901b1066144442a87291519128e29c8a8f0a8627443408a950cde1bac5418a9500022634107836f09451a063ad88e915261e7c28b862d0c5e2a8c340868307551e7e54989d1279e26341618a8915221d6c37080df09220d248cd879f101e29bc54142c38c622a441618b6b8b962a4a161c6310c7a4f3c1614b69952200044c64b5f9ea62d666a48e9896af045c087816f1b3a22b41d3812d051246d24ead1cb13a918de97a863725dd2d3e01b92b523050a0e7098f3d050639ba5a6c7b91dde3c1c72d90931df92d1e0218113220a40d259bc08b013d21f68f581608ac30bcc997425b8666096a0c1c56103063ac237fc6ff0bfe21f2591c53f06ed2c762fb8a788c13182471184111fa1241e4838ae4963309c46ef4ae587fe144420147418e824f724ddcacb17d2311c4558c4e91832f9c5648c451156313243ec5fb183503a60008c91000221f2073c0e901da36b4073478189ce46ca0bbc9bb118205da0c1c781030526ee4dd81768a6b0394200427f84fe47f420141fd815614d40fe49c193822b2c2e58ac8935746544d5415782ae160256ec22700da009a44ec89d1bc92ad67e0829b1ee92a767f9872f84e6392a29ac535088903d639787230e5a0adc07a4a9798422cd42fd8c388d2b15b434a4a2d856e32ba515c5850b0e405a304c4170812387a175c4171c7d0ba617482ea8bdb17b42e786089413138415d8a2f283d261e2c990a687230e841c8819f03460e34698918086bf1d543a6835e8d630eec67b457d823203ac15f45678b6a100a223cb4d150e2c8c2be8b468207079c08142db888e38fa0e7c0d7039e2fea14bc589079d071e1088213130d014e1f282db058a192c1dd8053003233541be405387ca014a0b8c2130acd014e1bf837d0772108c188855500a6071c1cd88c90a22151429e9269057e28242018333077d014e4a0929900a6108c2aa837d077200641d3877b0a2228ac2a5860d0c26119c35886fb198605c44c5829718ed28ae288877b074e0ee46b181a70bca232414b87d7223a33b2504c64d0c9623fc86c8c6493eb084c8ff810293bf372c1388e7693333e241358e22926324c408448578b5a11644cc46e18ef2145c37045318a6209cc1378df48b2b0ee442b44338b2a10ca496c0010c390fbe3a683ee8ccb116c49642ed8bc21992146c77905d903be077828c93bb085466240598ee2016215cc3b9057125961138c1884a30bcc12848578ee634b213dc59d04f51d763a68964880f08ac60f41638a02058a1f7c757080d02363ae808c81e318f41f780f08abf22242af41ff83f207fc42b49d58a5a1d824cdcf571bde3f8205ac0b5133526ee2678e02877f0efc51744bf8ce209c471d44b9933e12e425f827f056a47aa4d4c8b30f71266601b92c4932b108c0319122931f50d4363943692632a5c1b789d290eb145c43a44e58d324682043c061010d10de00b9384826f139c272813681e3009c07884368b6316c46a14433803249fc219479591921e5231fc931081218fa4bfcf0b0822377a380c6610e0125be3bc8d088b5f154c56e41cb8396265a20cc5af0826103420c8e388c7f105c72040f58c7e1d82078c0f101e924c680584111c9923067bb84c91efd0c86289837e8397072c190463f82e618fa332c7210cca25ba380d1130a5234443804857815e188a3a2c74506f91e5628b851307f91c0633091068d53215c9cc4603881a32aa003c00705c1160634c8a2e8a071c045ff83710a0514de4cc86028983005c01092ab047110ae2158536895f3284652948d1d610c3618d83aa850317fc33e41c1876e338c37e413d85363bc2080c017267101d63bd813d05da0a0416d8659061a49a408082172202071c03a923b19b901d61dd80748203196409e800100320a04186926902021dec1d383ab076e) (ReplayFast.packedGroup 6 0x353c037833b040a069460b86f30e0e117c0fb433b85920c6c040807f021e045c08980a501de0e04a4588b3067a353c39883a686370b240528001069e0c6c2818627032a0dc4055808100fe043c08b811301de151c60e85450cd610dc4e2887a86370654040807f05920294411841f02de080c212836700020d3c459834923f636743a7833b087a20920eed12b133d06561648001069e02ac2e58a348157020403f810f022e044c16480a5003200041a788b31a9e0db41b580ab13ce065c10288b10a7e02bc212819514e610e421e866b086e140c31382030e2e22bc0ee888c832b0b2445980190102045c0878d4f00fe0db41b580ab13ce0d24000834f06ce044c05280ef063629b40ca876f0406151c53c87070bf212a42e240ab8592020403f8117069222cc1b380ab104a1d3c20f855881570004164834f010201fc0878117022602940779111101e2244408880710120db41b583491a9e22cc1b38019063629b43b780ab14e614fc0d2836b00020d3c3b7836d087202bc335843d0a0610dc31386490a762c72055c7ff0a9e0ec445986f311062c2416382770156262c21285210e0d02ae4598d4f069208141a180ab0d36208c43986270a050c6e35b90a302ea209416382052256063c0cb8a7313ce1bcc88891d9070d03be00c83671166353c07782d30636009c09691eb033e2e7218dc36711660b4c000834f0346080c571839d015e33ec212839b06760c6c1b6943f14f218ec539431b946a28dc4eb8a310ed60c6a19dc36b06e235b460e8c170ece0c6e2fc886e81df03bc1b5837117a503be512836d14410296164834911660d9c04082d500fe006401380ef014a0e9c0e6c41f02dd03be15f831b05120b4c3ad875727cd0296164836700020c040528229119d029616483670602000446782bf05920d9c1808081069222cc16a807f004e02b486a8d4f0226045c08780ef097a02944a6868d06460e7c9ec40a5822e02041a482c911660d9c16a807f004e353c052833b015a36741648367060243546a7811308421cb40e644bda52643740e642c9810201fc16441cd88ea073221bc0010cd60d3c244850284b71d543a7817304b510ae3678518840f194c8b141f782d2082418b81450f6507c687987cd15e1078e3bd80190a5e078c30887330c1634220f1c52f03c64864934927b0ef615640fb81f503e24404000854b0a4e10a41618245166e14a40008ab7040e16643668540840f000491284bd086e33fc4ba853f0ca1078e93480010ef6440455b855903e2081c2f8883b08562c6c36f921903c6350c20c41e3869209140c189b1187a30d45618be1166a2ed44958769249e459440681e30fee480413191f8885749a493d80190b320f7c21545418032197429485408a5f13dc3bd855903ee00642af86110c161c84325852e8abf2e2c3bd91010a96157c3bd910124f600041228ab709ee1564103868f0c0a313c5228c3b17d22b2c49581450c0d181600082450c4a149c3028abf1472308441e8bdc8c4b41e45d2837d0ac518163608ec10dce3ac22afc0012432022c20c446388c62e2a06dc5e101b50c6e01080150512246217fc59f25b50be684082f90abe2072166c4d5168108ee17f832f187d06861d88223059a47cc35188710ffa1bc43a5412f8b36118c30e40e381c63d4409782711c5104be0718f5107ca09bc7e741018d5a2bfa071c23b1f9e1814808823b1f9e181418d86251fba010c0718e97025e08ec7e790dd04723f4c2b681a1102e417c1348f8b141a14fc15493251f59038e071823b1f9e044c30240e3858a0b9c18d8efb03b2038c080823b1f9e414486e856d0b0615c47e990af1c5201d40bf841104be421485184bd1fb11a0686e80748cc32504316c47303a31ce40e8462584763f3c949860584e638a228fc73909af11b430f423b861e24a411d830f26ce38a420884d684773f7496c8e97025e0c3c9b38e290b0a08ec7e982bf11420aa440b905f264a09ac7d6853f1f15135e11d8fd283433bec48784d10342351c7ed44a3807600dc73341d39d363fac20486450c0a16b2084c1d302121acc371410982120dbc5bf44919da63d4c2658f5887ef0f841f1856d07ed122e344851888fb1e041024427a31e233205ac0b51685060e0c18a1c870b1b1c1c243d98c8a102429b43b9879225aa18bc19322ad0bb60ea947c85874cc420c42b98002022a012c02513a1058e9349076820b1de4a6783b9279e435429584e112e60e3c50a4025820a263403b8a8306d608440128a8d02d2058c0c5827f8f561ebc428880d07821cf426f4163804a2a3427d8a8a820b2a0c1088025151a0004548836b14de20343d780dd150a4f3c5b540dd82d213fc8cf4025804a2a440828a9301ba2a149e7898d07d62a2424880df15061dbc47540dd820a2a4c06e82871319037620280251522041454985130d561de406e80f900f2053441d81f503ee2a0c253876111261b942948a89151e1214212851f10d6204c5378349166d00960828a9311d203740b18a850a261aac3bc814d107607dc3308761141e43cc36c92192446106418b802482c7144c3558779244237744d9864f107607dc63f82ed07e21d72082c10515221dec0b14105820a2a0a0b1c5cf150a14448fd898d041e03741f58a8911d2156454181f303ee1db41b783c1101a202c452888b04fe)) (q (ReplayFast.packedGroup 6 0x4040807f021e045c08980a5000e008c1dd800d080a162481a803707a6205c3f6822901f2002c23a80ad21fe009c1c0811b23d6023c16883ad0cae3fea047cd911f8d002e202803707a6206443c8023000e0294037800b1f9e3e1c2d585d10d82107c7e5400b8002254c52880f9001636447fa400b806e0f4c40c887910421e6440b808f001604840928127017a08248ae8184811f19543f682cf02ce023c12485a9082a09d2047c7ed0caa0b441c090ff059e0f1449b85d110e2386c35f85d90baa023c0d08feb048e2452006d0351fce3f147c68b590b0a16ac7a99011242e415c1738fe91dfa00cc09080af08ea3f7c04b800c815f3bf40908fe90caa08a405690ff004e0e048f583ad1fc61ee43f69261112e02a62fa867c801b0b9c4ab800d0bb217d47ef8c7118e5003632a822324c61f243f992f88007044c05290350046001c08b810f00fe020407c8405015202bc001808f012e024c048800d0b120f4c4108799018203d4052815f0b12001c0118081045201fc01391c7022640d449b8117021e01bc0b78709032e43fc0e98fee832f2eac1ce8205032e07740b281ef10220ef44f78b0502861f020b7c08100fe043c08b80a5004608a40138007238e05bc0d580a5000e044c81a840507560b9c055899a82df057c8f5812d045224dc2609011242e2eac1ce87b9040a05940cb81dd02de1dbc3b38b2e83bb082410689ee832f0ecc1d78b0a82df07bc40883c1164d03d608b810f022602a411480af011e009c04b815f23d604b481a80f9000616241e988210f3203048e380910126002c49b800101ea13044fe9011162a0e74104816707662d9c0f7881126562caa07ac58907a6206c85c8817108603e40b780f51eae3d742488f591b7a127c23b84b081eb162407a8dee82df3e3c1328f5482bf35646bc40f581f23644174400d800e008c040840500fe043c08b8113014a02a411480af011e009c8e380910126003400589371fce3e340e689431f8a045c087835b23d63f8c32b85ab0b0a35d400084c113fa404490b8b1507020e741cd82e71fd2059c1948d1b16ce00942eb85d50e1a082485e40afa06a000407c81971fc2073405780bf1b3e1e4a057c35b045240d40198efd025a19ec5a440a9a06a03e405481971fc23f9c7d7866502de22143cb80bf0066415c77e40a981f202547d98faf1f6e16243228d908047001c0528113022e043c03f808101f21014115841f12ba02a405780f502be008c0478027271e33c404a8d5c804740d401181cd032e3a743228ea2839b3f843228fe6832f16248de4023a06a05bc18581a500463e447f88fe1131e065c7fa4023839a3f9c7d78f8d1fca28ac7f486650b561b0401141cd8b12155a0d2ce7f1d423a642b18ea5032f16ac267878682df40d43d491610fea05b62ab894282bf1f7c69c40af883e001c03f808102de05b4115810f022e0eec9c780270226057c20181f90ada15d42bb80af25ce0e2c14882e3060e2d5a0b7c081045601fc0878117014a0eec4ae80a9022611d481a841f000e4e241f5815f03fe13bc1c583bb022e043c00082e50cbe1b7c261897682bf08ac1028bab02bd05b608983eb0f8d057e0af93890ace0d120afc2e5249615dc33184f3080502a60af841f000e01fc04083bb0456043c08b938f004e4a4c000816d01524bd45ab8bc882db043c089822b022e4e3c013816d04562eac1c580ae82bf119c0af416da71e0004467824d27120b9416e857111cd057e20f81298002487a07ac22b1ab202b459e40f1a5de3e5a055c6451d6d001e05580070102043c08b921300fe089c00082bf15c603c40fc8337039a05ea078c205032e0e42003c0ab2426089c08b810f00fe02040038205032e2eac1d04007814a2184055901102260004909807f04b2160412f80f51a72045c0878577000e03c48d982c90d2a16dc040815f291601bc0b281f902f61cc479d874d01de07dc3dc842102dd03c605580f121461a62078d213044e045c087807f01024e3c01380f104be15dc00340f1822e05d40ee8b248157484c1138117021e01fc04082bf01e20e741cf93d9025205b40d2938f004e0a0c0ba80ab16490a0e12f857705c9069619190a30e3e2c3a0b6c303214644ba094c081021e045c90980f1073e4f6403f82c929160294037812902da485c11c8b470ae246cc3dc854312d905b690987750e621c94a2e8339118504a62108d9c81e3020403f82c9057e0aa429f82e70226045c9098227014a043c00080f9080a171c10280f1242e0c1c18f8b7b1ae6097c19288b102ea262c0b6808f24e604a42cf9116825334e481a87a902523d4c248828281e3045c0879213010201fc16482270b8e08140b282bf0a7e0b9c052811300de03e420281a5252608e42d1830320ae44bc81a856d0b0615c4851832502da46cc4d1896d01e24a1c27a8545074e0e045a681f7049e354c1e78817103a20643f6888910722c5c7e38fc91f523f3425282070b760ee20fbcb5513ee23e459341a5822e043c909808100fe089c2e382bf0a7e522c2dc825f23220c8c0eb93d881eb16dc2ba80f528f50656137856a81df13d48fd40a58592080c040807f022e0b241b388b31a9e0d2415f80a5164a1adc8518175104a02ae16b912b0971029616480ab032a0dc4608831b1ada020403f810f022e044c05280ef0032) (q (ReplayFast.packedGroup 6 0xbde17b80f080b7084402d42e984124e5a0dec20d1451050e0d58143149606f45034143828605145c642e5899e134407842e380de027a16fc29b25010b762d192e685af011404140b993b228e405c89f0820701e43d887a102064732158c00115d2172c575426783f2099a05ac2b1016a0092168c715261d08a623082288593163c14e842725010af62c489268157044c0018001128645843fa80ab057a1ce4a3d9330857b057c51782be855703e46c840ab8812162407c80ab1b210a06271927284fb23b477142518ede34ba0f7c0612566000c891419d8eee459a04cd3671c7e0d6c18792970ada0afc1358f9d187e0ccc032934b056e0674398897481231044155405789c60262016c58d0caa00b414082cd28be1c34385881700ae2062040c4d500760f1432a812108ba09f445a890d01021c343858817103a08240d687ed11122c5c2b0922902ce45fc3518803100a20043fb81ef10ee0cb404885d504a10aee28d854a855700ec26a82808323012433f40e18a4e17ca04cc4bb0042126a02bc7a5125e08243f6856103222c5c32a81210446135401d83c501c20e242ed887100ae169c48b405780ae02643be40e18d460ecc0b38121044600ec1e28803100a20043fb81ef10ee170407085a70c861754155862a83d306449088b8f0d2622ec0f4805703dd0a8e0b4851c8523010c03185c30507000c0414281930e2aca0e7d347179e073a093c97f082e049a13ec58d0cfa44dc45a427b80923a2a13ac547268509668618d3c84ab012406c424f802a00849ab80a1173504f678e813d1db100be0178ed9005a37d2124c53b16cd08ae237933c845322f41f48015002e0b7a10fc591109a210c3e98897046217fca3b413b82760cbc334929483770bec2c68653099a06ec42688430fa6225c140886c81d31124074800123cd07fe1db8cf483ef000c3d141dd8b4609ea032c06511e9074e00182bc839b1d641f7415f8002057a0d2c3b70e35068611382548333089c4ee4197842a06620b7d177186d013e027903e82bf1ce430f8c53057e03ac0a892f50432512c00183e5068e22b20a8c547079904ce0018088825f04cc3358cb90d4d03162cd80c4824f10246ed4039956a40b2017c02f0072377a092c77711ad046e08d876f0ed231ca08dcbf50ece2fe207ac03f02265382078c0f1024a3b82078c0f51bce03c41358eec81e314fc77980f501e2027c1a48151025e3cac2ed815f1e2603c479480f51bce103c0cb858f1cce117414e8095118e2d3c38481ab12e903c60af8f13025e3cac2c78f1f0812115c322812701e23bcc08d8de704d614fc776412782de049c08d8de704d60d34776412782de057c08d8de704d63bb40938ee10d3208d437d8c6309d234ca093c12f1e56379c1358eed024e04bc795816f1e2e17640af8f131e3e115c0cb858f07b1065e0af8f13007a00c477080f51bcd05be78f81251dc204bc795815f1e26115c2c784090236379c322826b1dda09cc5b68f091de64b64078415f82be046c6f3416d8b16418443f85cd2195057e86e8e5882a341b411a412f8236379c13882731dc241b44944127853614fc779412584de09c478483e51bcd046e07a8ee104de0f9478440f5a022010c07a808900c23bb4134906c81eb000c1628043220a3cac86e8f1301ea115c78f40f581ea3bcc29f8eed07ca09a478440f58086441479585850c820ae420290dd1e2603c4808906d04d24b7477640f18bb6399c251829d0a6d030601f90d2817b428c203938880cf13845178067141102be9d684e1068102a67908340814b2f1c1aa8c0a811f0b1415f86330575020601d815121c60f5a03fc0010ec627c2011c9131285001e2cd842280070f944ae800325260294003807f1ead003601a82992455001e0019293000e029408987f5001a000c94980a50226008c13283a48047000c9498023014a045c08780f9080a01fc68f8f4b1ea6107c01b858907a63d6c40e888901023cf404a84b50356023c7af83850caa133c68c907b1da60b9c588408f8006001c08780010c6e0afa040d293022e043c00092f51ea63d2c68f8f5f070a19542678d1920f63b4c17381d7162101fe132800d80064a4c0118007014a044c00080f9080a39fc7978f911f0e107c4ae8f931f1a003422c85e501e2195417886c1099e242a006cf2f1f060a6404a858b02da11647c6400b8bc604ba001c95d000e029408980031cfe0994737921702260294003903500063a742028ea30c8a107c0d240038226029481a8023000e1014001800b1a72354c808921720ae0f142c4803705ce093c1e98817103a1fb4444800d1f6e3f347ca8f07012a158413e8250801b0f1414e8f831f523bbc10f85ab0caa135405488708017000c08980a5206a008c003840504ee002c0e68589006e0f4c40b881d0fda2224006829f0bf2450c808921720ae0b9c3228fc70e6e51e47fa400d8b123f347ca82651eba0a8c808921720ae1f8417390011e0e1ffc32a85610f4a13548bf867c8017029400183bb0226008c0038117021e01fc040800101f210140068589001636447f9400b8002020403f810f022e044c05280070046000c1dd800d080a162407c829f00160b9c808808e8017000c14f8001010201fc087811702260294003802307760034202858901f2002c90b808f9b223d5a005c003053e) (ReplayFast.packedGroup 6 0x12218c46107b90ff604d893b0aa210b4414905509561314164891b25e224d21eec749222a0eee1518938813700dc04d43538a4e316a027c2e70356013a164c42d105a1f4c2c6829f2095026e22e84ac801724743308353001624ec2c98405124a25444908467006e026c48d84cf0591026e202803707ba247c2c9895100ae2482005c353083611b448d8661124a166c1a9891d0016248404b83bb0d8210142a8854d0a9e142c42c885b20c2226404d843111a615742b286771b9d0eee26992a70009002e48d859b06a624742a6854f0bc6002c062877300323424360853b087e0fac64f4353a43224ec1dd800506a610e448e859305f613241fe891f088a110c5bb84e31102271a222c91d0b260d4c21c82fb0992247ca6f84438c9a192c25e44398cc224921fec353243219841fe891c852f153c360840d0a164a7414b43fd924a24ec48d8593099e0bea1a9c35312410eee90c83530cc20ed448e42c98a9e0b221dac925124224ec2c984d505f50d4e48e835308c624ea1a9c7390bc6119c310927b0b3a24d41a984d509920014941891e86a70d4c40e826f076a24dc1f2893886a7153c82a885f0956247c02b891b0d82103428542fb88a635a484a92a48593103433c8ab2858f144c3bc86dc856309c449c42a5a0ea001206bc00119d611ac29e80d6854709c449a426d88a2534a121c33d066a01d206dc6330552051c355877713660ca48b3839701b50656000854529be1514151824300064d5c089834904da0654028804508860eec45186f508b61ab4335419584860a441a4826d0a8a090c001811308860654299802284db151415182430006044c0d5834900c24ac4a458d3d008a0654335812f04da0a94158848d05920dac1638bec85932924163c28702090ac600085be854b0d240ca826f0b9a3dcc7398f610a7e0b247a142a3845e090c00185cd1421093e2db89ec8487076410a857c845f0004a15800106d60d4c50d41d38eae090c242419b836e0fec1a1819b21b506de1d283fc83170aa406e41658c22182c21c4119927e13f206ec5830ac6037408c876f000608649e7857d016205942a3853b0562493c0c985cb192905969e7870702ca062c2e58a6718be326c108857f0a7a32520c5c00103160864001857d057e02c49e7876f05620834888880b0fc6222c1528277036e1c5c47b85cb0af231ec64a81a70e0a36ac2c041b7800225da0c5c5fb26c9059600182190afa02c49e780cf0562172c64d88ab0a72325208cc0dd0006160c000856316e603ac10c8119016205940c58c5d03a614e417d418b8002059464c8a6506d608441de880b0fc620443de880d0fee03ac0018219023202c49e78c970d0a15fc11782a519262e5413b818b0a7a2ba20c5c211036e48e4314818f17ae1b941cc82c705a60cac5e1416580024f3c64b876d0a86151c29d8c5d056223dc64940dd8b06158c0a382bf000203741b585a914c90376075824f01ba059410885a882cb00042d485a3284e203c448880b0fc620343d7876f043200042e68c35185605944d0806f023202c40c58543187a17e413882a68317189c54b8c21091219220b2c4f512ce13da06ec00114ca30e410883bd101a1ebc0b280dd19190596127800114ca08441de880d187201f40b2800114ca13d44b393a482cb1ebca66800114ca084402d818b1786059435b82871985093e000824f14ca30e413f85a3191909fe108816901ba13fc13f424f843218f486a876f0b4e019c12790ff0bde16a41088a6f101a1ebc42a84df054616bc2a2853d088916be56180dd15cd137e00089aa854708444b384f511fa0a8c61a8b8502d22e7c4d084df176a01bc34d894f17661302151c07d01ba062c5c98165129e0a8a2d4c5cd1479169e00085a3850e26aa2c1c5630b4600045a993cf0b05168e0008b530ede27dc5c8880d0f5e08441b58b3501ba2d4414385838b962d522bccbd910f6326a23ec3290df211f22b1c56318124f3c5f080010b9a301a2b1c0010b96301a158d3cf0561157e28891fa8a8326944d340f38036472c07945378532226a29accc90a6a03c417780e28a6b0bc446a4533881209b2297c41f01150eee3fa826f04d239a20cac195206909661dd8258839f0eec0e7452987764f62176c3bb05d914861dd879483e30eec0f8451d8776275228dc3bb0a69140e1dd887c89e70eeca3e44c3877628b209bc3bb026d072e1dd81ca89830eec2d744bd87761c0225cc3bb19c512d61dd865a89630eec58144a587764e3a0cbc3bb032d0d7e1dd835e89470eec8d9449b877642d2248c3bb0bcd11f61dd853288bf0eec578444d877615e221cc3bb089910de1dd8cbe884f0eec73d41538776054a210c3bb0e6110561dd8cf2881f0eec4c94199877606621f7c3bb19650fa61dd86d687a70eec61643cf877640ea1e6c3bb18c90ee61dd8964876f0eec5e740c38776030a1d8c3bb0c1d0e961dd88c887230eec8d840e5877603921c5c3bb11fd0e261dd8ade870f0eec2ef4201877608021c2c3bb0e590db61dd893c86b70eeca114347877650621a2c3bb29790d0e1dd94a286770eec988433787762392196c3bb0ccd04b61dd812c86530eec3b042058776081218fc2b70b650c6e1dd8ca282e30dac14c817086170eec65841718ce645640f38170860f0eec23e42fb9926326460388ab15d1))))) (q (q (q (ReplayFast.packedGroup 6 0x22a43508ad127ba12a456d853b15a901660e580108047008c55f85cf0021008e0b1841d07d60fcc06d8991159e037c558801113b60dbc3b6805913ea144408393af03e60fc44bc83c1101a1fdc3d78809075e101447788f307ca020c148899500520594550869902ce47cc195805b048e008c13e80a70242141c1e8809322b505963bd88f10d6e14244e686d309661134372879115b5058e06d899100b2144421189db1562004401290dd15a2141c6fc8b2302e2386202cc0db00b1041e55880db12f200443b689db06de0f04408883513220fac567930515ad036e000807995ae004435d89ac80b3264403b89da80232b640ea80011322004455f8163159e123c4ed807901be036c02c8adb1562276c3b481070692075a0b1c0db00222afc3bc88f121f607d421490770bc62f6c1f292190831036e000899113b6083c0088abf00f213d42898ad302d2036c567863100b21de483b81630d960e5c1c3862082c700443bc89db000226441078abf00f213d42898ad302d2036c5679077171618c4568805902c6432400e89970972350c71d4163800226441078abf00f213d40b480db02c62b3a02cc9db000226440088abf00f2083c3bc88f100b213d42898ad302d2036c567863120ee182c30894b90709036e247847a80b3004455f89db15a2141447880590c6218bc4e5837905850166a54860b0c220162008c2bf0a2e23c431986d302ca1b4c2f8863311e200444ed8ab106d6145c0008991041e1de456d92690c52036c94386ed0a96414c0628aab002e0702008cddd03ea145c000926f08520fb42f182bf17b6240400841d595b22b5c0ea82c483af0d544228aa083ab4f3c2e68abe83970dc44ed41c7828a052c502405f828a052454c405d80ba017c0e541bb80022a944f283551571061e17e895882e73b7426a8f7e82c3126c745414185ea0bda09cc9e713ae0d8c4e9413182e64072084c3390b6e097c00e836c81c304340cb402da08e005c9394005800a00b2069c00503d102060028080816f00143e140a7800a1e3a04dc0050f89025e395871f0651015e261837c806b00d420f80d30bc600040c380c500a618842ce864b0756265415f88ad14c21a6405340358002031402985e30c421674934927b030e192c211807500da193406b80352602015c04b838b0dca14ac86c838f0a96075c1cd809b02121cfc2f4897d016e12ba04dc0010a6a1ee45bf8b99038e1e4204bc07509d2321435c84810486013e2aa8204806b303c22f4011818a014a005c2711bb1001600580050545002e0088938800b002c96780048067178ca70846b12590046031877f000b0044005894b0009004600880351246163c0058033123e197449285510a9a013c48d84d1081a0bec4908161245e149c25b83eb186d013e01a8923001600cc48f89250022163c32e828109c604e491788411242254420285530aaa054a01ac033123e00442c4800b0b3224943999251006a24844a88405081a104448d89390da2018c27188410a3500d623385e3224e00840b04033924a004400584cb0d7a211c82a8827103a22d44918033121e114c49085e3030d00ce2248d6908ce2482008c00b0022101449d8b7903ca0eea018c35f27ca0e245bd40118062249449d8035000a00cc0058551009e1124230846d1242248c1e380971ad220b43cc87d3013607945bc89351272087414f90cf178a41cc0a080710021026e002854d0a9e14e404d83eb19162bb40a28a68813715442a68ae118f2051452d404f8016167c0028551208e0f741bc8017008a246c49c81810a1a247c42e927307d614ec92882870582261201ac00b000a151482383dd002e011448d89390a1a247c29e885c8063002c49d93211272002c13890ad1269002e01a891d124a002c018891f009e24ec26a82a4809f247401a8925001611bc93a89350136013c002409b89a604c2018c4c9099a24ec002804b08de0754a04400b806a2494005893b08de012c1f19115013624d2005c91d0016248c2c68035124a15340188935007a06ec48f80e107ae205c830826d124211a41a940e18376247c22484511242149c0708d1d11a615ec14d9113000a2b1443684050fa2207c10f81d908a2248468e857b0892227a10fc451124234742ba84490a4e42440768057294e246c24d9323056224e20ddc03d0a9a12ac25681bb043e0014178856911a100c601a89250016248c48e8297127200c42c681d9076a0f5c40b906104da09ec49043b5809211441da4297806a249448e800b12460a5c00281d900920ac4840881720c209b41dace8b12410ac622484511242044c2194297806a4b54492413192361d24158409b84e2107449c404f806a056c4924035923a002c491809b123e013c48d8297126a00d449d83b5000a04c41fe892109c612ea1fec58d0aa20b2417d40358136247c114803512410a5e48e800b1246013c48d8297076a4bc449d43b58136247c027891b016215342a783cb09aa0ed429384e319150a5e48e800b1246026c48f89690009013e027893b08ba133c14b404f8136247c2a8854f04522484216882910be00d449a81e5080a25a400284d30a161b1489d8936806b1544216882d0fa61e6422a809b123e00d414f8ded219e2f1402780048137026c49d83fd124210c448d84c5095621343e98461222a24d46f690cf12c2) (ReplayFast.packedGroup 6 0xd8c53a415393ce0d8455d41318e3e1cac1f784c3026104ce0c582be81a711bc343400585e60012048c655006e0f14179812101220b343d280a9125e205c0d7876502f21fb40698560825b1da410d8712824b1d9c2fb87be820f0184044c2830111007e021911b00c204ca00ec013003e0074a068b9a81ff0574005805f80be17aa060c02b08264f7a05ec40526621522019c1d302a500ae1718e31005600cc7c98265024900ce7f880331ffa19140b18fe50182162484b82e31c6200ac9738f5b2652206c85c812c806700cc08382c480670b8c718802b024a00ac1718e3102ca3a8401f803302c63f9406090972652099440b8f9320c203fc2dc8f2103861a6432680bc82cb058c7f280c1212e0b8c718802b25ce3d6c1328f9302d63ed414c8def05ce193403081f10c96006434c85b9080e165420a89e082c70b8c718802b024a0b8c7188045020e4464858412d85be14fc7da4125a5ce3d6a060c3cb020e3fc41718e3108921eb422c80c11d41041e7f882e31c6200ac07c92e702263d6c75081070b16057c7da8299012a04947f2909708b2155a092c10705c638c4015800308da491a083c2e31c6200ac9738113000600047f88ffd0c8a286459d909712ba3f9207fcfed08ee418c6a691d71f6903d60df81c90409039e06388b10935026e04d886a80a3106c5c5841b01ea039c07f8051235e393a028c05104e23de207fc41b03d503d620d84e307ed039e20d805101ce07ac1f0856d07c6004c20084e31ede07ec20d80e7225207ac481847707c215b41f180130802138c81384e9002a3aec07a901908fe130207ac29f085a1154164816d1841039e20d805103f644a41f083e303d6514c3a490370ada15c4009840109c6039c07a8e751bee116c07f8645184a00044d740e788360f8c00983e10ada1004271857100a2514c3a49129206e07ac0fd80e701eb005c138864504ca37246f088871c0e0a7c22d853f0ea6385a073c4171bed023e57c837e800f001ca4a8739011e187c87d8217074e00d40fa84290c961dec93492870a961bf427687d6811f1ce407380190a8a11b423383a701ea184c87d877b0c9618340fa81a508523c8494380e50726023a07ac0e70589001e07380070846147c87d877b0c9611b40fa83cd057e16d432580070032027c07a8dcf011e01b44e440f58b2a24041be40e78002000c6ce84d70845036e1c78278818712d412f40878eee193c8448423051e411c34b80131076049201ec075222a37a2006ce5f1e16117478e400b9e02002c77e800d1bb2030c0068dd900163bf402282651dc6018406d8088801b002c0438efc8017002c320803d1e0e03d40738eff001a3bbc0af82c481cf16742f184670c390036005803d1e0e00346ec840b0b1203d408380e701e224a41818ef50caa088c4508817078a17742de8870820f03d422c81631cb503d601e81651e0d00f6322800b825a396c0058eef079603d4006812d1cb6002c77792e112c5002e0838ed3007a0a6c0058f06807b041c769803d0b2e059478384570bb60f620b2ced300170034005410782ca37640068f07025a396c1e581132236041a0b2c12d1cb601241358ee3046a0c0c0ec8e8b10460c2434c41638092115c2258f071dfe1674019412d82c600340968f0682c710242c48dd901fe3642096c2bd103642e43328eef025a257c29f8ee2825b0af440d90b90cca3bbc1e5853f020f3bf432284090b123b8c2d582651da6010c0838e5b0b5a206440d8879217217441558665243608e477780f10ade1b0478288dd0aaa0e42083c11303b242ba07acf0701ea028429f8ee312be044c82891d11902404207acefd08ae102432285851da609949948ee3103642e416f853f1ddd036e06d80871bb1036e02280032232021c6ec8ee304ca030e16e8ed2810f09c486e8ed2801b4a4c13e800d0892036a006c00d080a0e0c0838efc801b3c049498ed302d63bbc96e8e5b05320034043800312ba107c77e8f05025a058a043cb31070603d477e400d863e08fc0e0864d12aa05ac777822725263b4c96e8e5b0532021c202800d038e11243068bdb0d96362c0b280c2810f4a4c769816b1dde396c14c831f03823c0400080871dfa10240968b3108ce05c20e3c23f12aa1664006850f086d05961738def1df900362cc8227001a178c1ef85250c420fb423e400d9e0200040308eff089e00340b241c1838208fc0e3895512120ec45bd41c78e4e2dea0e0c35f00c21de422f400d801a1f7419385368187185406141719cb60a64780803d0b2e3bfc399800d0fa208c417380c2801b165c3cb881f105600342d6848f1a99036e0b58eef01b64b7472d416b82be077c69b416585ae3bf206dd2931da60a6404a858b292a119c77e8f011dfe0af42048def102e215c173905f03561ce406d825682c713d476980f10dbe1b0429f8af7169504b622484590896396c0608efe820f102478040f58896116477f80f51cb5039e97b82711da5036e1c083a881ab49ec8e740a98caa0bcca2f405f80be071c4ec40a78b7201b41dc4093808e04b456e408388ca012c051806d0b72089c99380d501c2045407383b880f3428c20185b50151016e527816b149901660e280cb018e22c41db40238026006c12986f48023004402c8079000226444ed820f00462b4c280807713421eac42891890f62)) (q (ReplayFast.packedGroup 6 0x3a401e415386aa2aa2044c041132e022209cc98900ae402c2698f0a826b24c409c836902a5006e00d80150111040e14280a3206903de24985d281e7343472540dfa116241416d40d782660b1206ac0ed04320bb4294804128d10316274842a811b5104012405785ca2622029cf9904d638e2027c103034a1dec02980df2532192c15f83e5009e418c07b80d70e72031493480570d324d2c1998135040a085c04682450aaa078c4ef408d8aaa106202bc04f00a60afc8318a2f18ea1dec0d283bf087a1474046853d0e72031406b83e52532037c328855508320912027c1a50c960354029877b036e013c02b840f07f603cc1a14057937e061c190404f836e1dec15f864b034a0ad402b8d270e4615b43fd934b009d06de02983e5034a4a640f194cd06ed0696029877b037e119c2a286130c1a185400c83a707560c4c17e8199057e06dc2ac896f03e606920dbc5550e8a32d44df8395036d06fe2338053069906f65908b3f22ee2ce20d7d177158d06966a0837c80a7014c0d0c46d02c9015e19483e900ae096a079c0f3057d05c6031851a82070b1406fc3e50cc205b203dc07b17dd02d62e180aa80f72d0c15f82a901ba26dc10980b501be00f403d80110d4a082a03dc07701be00f405a8c21057e0aa406e89b700f60b142a3821718c2297c531880d03ce1ebc46c91cc816b02d406fc36b007902d615f807718420aa406e89b7091e314483180f7058a1dec319821302e21a6427081750d6e12cc09a80df040a0f0410b8811082600f405a810282e30afc03b8c21055203744db848f18a2084c1df853d016a0ef4408803d0826040a06fc76d0ed2317c63085130e3901de01e8b4317de0afc1b582a901ba26dc16280770c66037c62f817124b9037e1088a17101a20443d787a1269231649d783eb042e314400880df06a1066683182be831b20fc1d340d586261cd418280d4831308443548a16830b07bc24a405380a605ae0e880010e7251ec239800302d608645b84149858a01f603e8b5b13fa2cac0a493cf16760dac13f414996ca27f45a9807d16b61a840a4814509f608240b4818509ba062425487b116c222a46418248830b0dc44fe414996562a6c4fe802500fa2d6c0b4819916ce1da40c68b5314060b440a48b0705b206120ccc547004906364fe8211004a01f45ad81690ed20f04408880716a6280c29e867505a22d8458384cd279606161cd8b1e80fb27f45958b53031a151c5b3876904220f0c406880b0f5e2294445819916ca1de429e8b610e2619b433a82c7160e0d241b98b1502ce01f474684d3030901f603e80771676157c4ce419986de295c2838740831b063414382c4831b2d4c5b28025107a2caa0c5c16d1b3a044c04f837f23f61d443a6837d05fa034c20c818b08d213dc86a87f88317198496c81130162062a069c09d01a633fa0c5c00115e637ec5718d631376172c4604179800605b610c857c82bb09ac7d24143a29a1962011c023104905062a2815c82131d3c0844135892207f2043c135010d008600a802081a7012c0694137841206f2096c59f279101ae03581a08233031c0cc40af85a602ba077c4d505f1034614e8afc817b04dc18d408b86ce22cc030c2d3067d00c620f82b9058a02f4958804500c2522c0f78d6b057e0aa41f2929300621ce42a9861f28f6151429c910d01ba08045308c55011502f6162810f022e057c15f82a907ca00c44678159292a1ce402e861f138e146429c938901ba4df44d440b384de3b62045c7b90ce20504586405d80ba440a018c59901161cd4018408b800214ba043c4ef1982529a02dc2b3052a1bdc194403d807a0b1402d808b14724f3c335405b811628e402d93cf010d016e05e801100b6292c52a8a530cde00f45288a290166034205ec08b147221d401e8b0114a102ce2fc89f2811700f42e68a5080b727cc514803d14a2151c00891111022022c51c805b13061264059818c80b7151c008805b032614ec527405b945200f452885470022444440887bd037a1dd452590d7140e03bc01e8a51011628e402d82870b92294a02dc301149a28a401e8a510a8e00448888811100e203442a87751496022c8fd853b0a32293c02d831714261b94a67408b807a294451485470eea004488888110f7a201c043855f0a7629345278a4b11b622fc503839d1445021e01e8a512552260a033c01102ba050a01ec001130628a4109806714a619ac50b88110f42021c51c82ad149200f4a6b40878ef6000404381650875021e514806713e6294c04380110002260c335876d0ef6022c52480df240201bc21185111e4201d4029843a8117535c15f90630e7200d2043c0011306084c29e85471496293c52a866f0259019e0438a3901161dec01e94d70c9e019c317816d017900f60b2803c80cf283c1f2811900ce106208cc77b0c9e283c1bc80671395021e47181710a2e0464119922107ca021a045c34902da1a9c35686e1007b00040458a3908320afc01e8a390002022c15f89831492533424781790da5019e3bb851329ae0d0a01ec03d0b9e294a01ed0630c62144c2708067007a0efc87f870507d105e68d0929900e905c628b800682db05b428b895d013d050e0a1800a82db01441bc86de82cb01440b2416b8a22001a0b2c0071715008601080a1123100ae01584d10015058e5c08afb1416) (q (ReplayFast.packedGroup 6 0x403e834f029e001401a8045029e15bc30081550a7e01bc46e811682ab43f47f94005800201f41a7814f005a0f2c089812d25b208d42d08ff51fe61524716815b00961cdc18180051f8d04b6089814f02a900e6250803906fe41741be82fd027a0c9409682cc82ab00b41e5853125e616920a7c04f02be16740a5ce870287044c29841418196039a030c2d5019e03245d98205067e0184a3f8d828277162421741318812120a07ac0f512f504b640b87ed162e3eac7ea829b1e99041e7ba8df51db23d3426a800481f714fc24a407986324b7a03ac41107ca392a003c007057d011601a8b830a7e125473e81b6800f001c3694035806a01d47394035802e3a7403c8044802f0c3c01a802d07960c548d19367046e411472f8ec11b8e4e9c2b88017027624bc19282e11d2900d609680fb062a00d207dc13101f500d672f812d006a371c0bf8e9d0282041c0168ec109aa03ec35d8dc702fe3a74096830f06f60c9401d83cb162e1fc440f93a71565050609680351b8e05fc9568e9c827700b4166826b102e3a0c3f6823b162e3a5201ac035025a03ec90b93a8825b03ec096813186e23a72096c0fb0d764bcc1f2802d07964e9c1f28dc701f61aec82e8ec1009e39cc0168e5f158a2e0c131853f1d0503ee07d83e501f63a741378e7300f3007c03c4123880a170a07dcd97005a371c1e580fb1d8201149d38123257e397a091c02d0152041e74a826b04763a0a07dcdc7255a3a740bf90ad1cbd01e61348e8280eb35bc137803587ca3a72003c0fb020e01e40278007006a49a420f841b00ea01b45724107809e00d4a668107034201d201ac007006200d206dc41f065213a40b84035806a18c409184e1009e193434c90a3065a001c274838b069a03ec2f180da824700d4027921900e900d607d8035033104761918155074d03ee0038019009e184430a87730c16014407d8631020e01d4036930d0615041e018800681f7001c30a8051009e03ec018807481f7001c3088c85261a0e2a003c04f0002001c59b4035806a01e607d8079009e01d420f800680f319343258613009e16e4036869900ca101c03c8467085103f61e5802c81f7414c1ed816481eb13542648f18817f0f9405f827101ea39046ed84d31c7903d617289c2817f06940b98f648177180c7b84037806e3afa05ac219029a19ac06040b394ba08640568ba7050e148494886e8815b533405a8548813b0f94a34409b8512147204ac0eb07cd020e56081e1185501ce039829f12960d2a039d03303060a7c0bb40718d8638b202ac1b71b8d00b6016801500aa0f9402a831106ea015489d91a10662015489d91a106224af407a80650ada05048994055a1ba0614298402d802a4374016404b9bbe09cc00540459d3a09cc6e3402d802a00b40228107005a0f9424a402f8166002a016c531057e00540418df5005e0aa48d082af056e012c016909f24ae1f3a016cf430442013c7b98ed91ce62e0c04d9325012a1f744258797005a3dbc1e481230f16015403880bb0356052c84f8f4d0f9e04c415d9230805b0b9c5b187cf005a1a5c09686ab012d012e8d082af1e8608846fa804f1ee63b6401782a9013a012c1158e73264a02543ee809b00e63dbc05680bf024204ec7a640bf8f2e02fc3c540ad878e02b205fce7300e2340c056c2291ed501ce3d38df50792048c3c58073029e131c0288e48813739cc992905f10fe1f743cb8095044216146948449219a02fc91685bd01fa01c407d81ad08c23dac1e38617106e1e2c377811d0246026c291404b856a0adc157804f1706012c162934d141e0674a548cff1b0a126a04ed1a1055e013c04e8b8308de012c15b934700d60eda04ec00123420abc7a1804f1ee61614154807d0b96027483f80f9044237d40278f731ce64c9404a87dd0fb61f643cb88891a063dac1148f6f0792048c10387831eea01cc18989ea813b15b49a581b5013a0eda041c04f005e0afc00a91a1055e02646b8859116320a6c138804f01060b9c1778375065e388a041c2af055208c445387cb20be226c0418e42813309c470a408f84e63852037d46d28ca09a470240538526203445286c880870c4496f4015802a3d84021826f1fc1010e1f28e39002a09c47b04015802a3f8402182691f31010e00f8e39002a09cc7f04015861e411400a82351d524ab480583151e164d9c71c804f2012010c15f806f058a03ac7dd944307ce472c296808e8087010c9b38e3900a6010c18a8f0b255a402c9b38e39009e40240a18ea90a7e01bc7dd4043a5ee3f84021929304e638e2021c143008621a423a8fe104661a2c3354043a0123f840a18ea90002026414e8fbb21fe02b429f86812022010c119868b0736008c2a040999fc208cc345820280df0264029c06f00a5026611d8fd105e6048432a87ef07020c3c15f8c3f07460adc19984208123013c6d280991e3a40b40ee826b1f4608ec0488fd482bb0c3c8228015046e15bc02790dd23460c540db853f111e0a541c0815d038607040df8da50132077404841c384d63b9a0dfc06f03820bcc0df41c180de26620dfc121075a1fc440f805308ba42020dbc04f069206dc9b390dd061e0c5471c8cd71c96468c11b8ddf0b1e0a747268e15111e388c040c2f3010106de02783e51bea0a7c72541178006045c12c41a585ca3b542698f68830f) (ReplayFast.packedGroup 6 0x13c7b9801f06220bf40834015857e000c00b8015045a00148d082af09ca02641b9829b0061005e0158017003f04341138005057e0dd40a0837f056e0eac41783a0802f08b400191a0802b001402780031ae1004e002804f069204b401c400da6ba03ac12e8115008e024c0358346800b000c298800d00460014000801320ae005430f80170081005682b800d0046005439c8040802b008c009812f01fa0054002845d0bf600d41018241259e040200bc36b002e1bfc32340178bf64cfa009c00d0046000c009817f20ae012a009c003000a172c037853f1c2a415c0018ddf001a008c00f83650026000c72580fd002a1624224800501f24bdc726913911c217e471180370606005a009c543044a00040b5859d28f6271c30d85e308e208e400983fe803f007c2248709001a03f400a80230006415c97b81270c7e05fc03880ee803f101407e8023002a00bc01d8449003d00ee0018215019e4beca0b402f800616e4037401f80060c341d58303063a182409389110c7d0036017803f044a03f400a8023000603e40ca800d20ae01bc025853f0076023c1d383ab031a0e04181801f02d61cbc34c806d01d2061c0688bb3006a0edc06685c6803f06540268a111a4602c400f400d801a150c01e400d807e4bdc82b8023032a0014001800d0086453439785fb13ed010e2248023032a03f400a8003006a117405c816b1539003622480fd002a010c01a80b902d6003426a87108087151c01f80fd002a043408a804925aa4b3c35880f500ae139c29d835a8083000c0794023800600fc037804121ba00540018005057e008c61f81b5259e172c021402380aa000c86e8001006214fc15b805d036a012411a914d0046032408189b880bb05ac0aa8035009208d40358d3280ab4d7434c833d0d6e16dc0328003006214fc04f851902d62d140aa803500920582020c00321ba005404f86bb00821ab43658c3f0087000c82b83030122002a020c003057e06d43bc92cf0db500fe0018530806300040a482030b962cb40008149000617b4018802d0b960f2c4ff8423139e14444068b5516ba1ebc42a816909b6132c9874031800217b400184f501fa108a015c00302d9006e322878480070f9400d802b051a08643bc814d000625c40fb8d430b621b6c260809710c6043c0158219029a000c02e80311ad6006c08985430a721514146877900820a4401f86ad299e362c46284f90026041201fc427007e06a2020c28d0b6100fe1c68323072a0e22015c00300560744040803f005f1734002402b8a8a0104015803f008201d4044800302260a44017804501190106001810f0432018c02a808b0802010c0208528808714e401f895d0246150c0008003022600d4087821900862dec5d484750a06520405480c1017641e426c80730e0d02a610c84eb0aa60cec06d83450495010e01f895d0246005405484e301ea037415480428153030409c8706811700fc09185b90929015601f81230006533424a403f92ba000c0008055266215d401f854328f6044c1ea403f80aa000c4ae808b27f24a440318219015213ac055810b032e00fa055c0a90006297400080ad01ee02ca054c00314ba000406085d3092602d201fc03f0d61022e02a808b00570afc1548003009a006c089895d0a8a022406e800b011a02a40af9293006200ac2b940a9890e1c642b792e71a71022e001808b01030134040408b806204a2040c11312ba000c00080a880ab2574001800100aa044c03a8081011602a681a89b88117000c026408180ea044c02a847712ba000c07c8449093a151406a883910320134001800b027602341488b5e80ab044c001895d00c634f402a801b010201d4098820280eb1ce403a408181da14fc4fc90ff011622cc1b384f1015d01564ae8063000600040898d3d00aa17b203acbbd0002256c30f405588122d7c0af857280874d7424a4017846a00d2002c00100fa005c02a804f00ea0f940408b83008604f40868115057e00b41e5800523420adc13884111ee602a472486d507d2041c25281cc8153000427a81810846290a040cd5b1c9501d602a801707ca14fc8d04055802e000403e805500ea03ec5c14075802e050a02ac005002e14c40188966802f000400c8005002e01540af859d12524a4c882914d11ce233c374857d0026085412783d304be178465c8daa80ab005c01680050d76015497b80810226415c181804b01220654117810100e902461e58ff50a9202a47e3408185220afc00b8055288602040008035000a01f40aa8303092e08ba040c2af00dd01d600b82bf01d6001403a811502264144024856f181e01bc40a83a71a2a07fc0d18adc80eb000401a805500fa00b42c48017000a415c18183a7003e08bc6bd8ff300163f1c7fa829d0101007e4a78a15003e510a02ac017057e001411b8235208a468c8088c0f0ada15f4009806f0dd2085412f82af0202345200bc00100fa0afc075802d079600141f292d9255a005c18a830f28861ba402a857d06ea08dc10a83e702ba0e843b8817b01220e3c261829d1b250016002800100fa0afc1a780eb0072013c0af8219029641440f64039805a0f2c055811707ca0dfc3008313007226f4708829b00e9045e250815520a200d2055c2bf055e045c05592e728c902ae01683cb0156098208bc2bf055e0f9430091a0800b)))) (q (q (ReplayFast.packedGroup 6 0x2abc104812517a2006c212801f17ca069c19d889d001a04ac1889038803f064c8358b970365006e10c90d50ea218e48fd935b07ea0cea00bc00d009e00142a387751b3a150c29d8017013a03b406a88b700a2074c062832909620c0402f801b17ba1914788844b1e29006e00b82190a76150c006809d1b3a1dd407688b703a603949ad833b031e151c06283290602017c00184b100a2095405880d5009e0d24a28942710221ef40d9801101be09c476b40178a86367427a800d069200140008275002e122401e8bdd00f61dbc0f040178a8e367427a800d069228ec5ef876f010500560028409000a000c175400d80160864001857d002a005c006801b0046007c06480cd0a86000c04f85191ae601b412f86b71049008e17f8023021a086415f82b7004e35cc0148119019601a40e7402980060074001809f0a3235cc31a825e804f000c04f848b09d2025a011c003004e001200dc017001a000c002801b2252008c013c3670a2a4dcc2a380fe8047005410c82bf056e056c1918023073a04242104023857e0adc29f810d1b06464434c401b821a086406780c9003e13cc00d401f819e150c1d5401b819a150c00a822704320c8c25280271b060f3a006c003013e0034288801508d21bea006c003013e14440b5810d002e005410c800100a20afc57182a901ba007c19b8b451e4201b42dc800d014611dc08c80d90052006c101866b069e17ec011826f0f11008e0b580031c7e09c47b3401b82d61014002800101f2006c3c2807d093e516a00fc003013e005415f800115c6144408682270432007c1ad84a3175e14ec67d8577168a01b40518119023a0eaa00fc003013e005415f82a901ba014400684be802f005414393cf09c100560018de8801f0d2459d8be7001e151c5218c4d0422151429e8c250afe3112007c00f17ce0d2406b8ac9041a0ef440687af002a0dcc5218bb9028a059c1748af509ea259c4da401595922f9c1a480d717120eac51f853b1889003e1bf8c4b01ae2f9c007839f159220f4521400f86260bf462580d7189a19bc071831101e204841a48be70526203445282e7128a251c59d800f07362f5452186ed274a0844641811100a61a7c34e85f50bfa339c167400f86260c4462580d7189a19bc0788ac9028a290a005c02b022a003c0058001046a4144180839d073e15b42b792ff119e14ec061400f801e4b64015400f801608940158049021a0454073800f046a0c0400a854304a900561a3833d0841003e015810d044a012407381150016000c000800f060201843ea400f801600ac9678101002a0434112804901ce02c40018001045a08f41d08267076e2ecc45880a3001e04d40b185e90e7e457c3f387e50f7a203c888930b0371003e14280668017000c00594910006002c0fa857c80170894024810d001e005c005838124b5002e0ec92cf0162002c0118001045a0e9c01781f9003e00c401a8037031a345401686e5181e174c3b385f90fd20a9a01bc0150162002c116853f032200e401b8f9b13ad00e629c802c806f09dc058800300020a843f2880f265628cc2fc8e0a806b000451b898114ee27a450f911106ae202c53c87e3181e4fc41504031805e007c00580310595007e0fc80490046000c1128bb30cfe34543aa801f068100c6018818d0a720642018c00b000200d401881bb032630541aa8bca806300d40ed82e7259e02c40058015000608b43b380310076009401b80388077047c0bf8145032610d401f803a806300d401781f9074e4b54967800b0046005400180310326010401fc5f916520d5458940318062009201ac02f03f20e9c96a92cf0162002c0118015045a00d401f8025037600c61ae85f9181e0e6429f82691dd500be1d392d500924b3c058800b00460054001822d044a0edc0c781a70b8e00bc0188035059600fc01281bb0bf201061398de4807f000410481b10f761edc3f2880b265600fc5858bad0bf20a9a01fc20903621eec3f287b510ca1edc00280010766059c05b803f0ba630540ac906b084a11e486a8bfc807f1d9c32282a726f62ca201ac035007e054c55e403f828a029201ac22d006a00e40a281328077389c72b83ad0b0e1ad201cc359153d00d60be8769006a00940dd80378bf2459201ac769233100c6129833e805f00040178a3314ee27944558a70805f00b40178a3713d21dbc927402f8ece17e415387e51172203c01791c9146100be2fc8767222247244f1402d804a27ec4f788ab1401002e0058023861e005e0018235057e510c04a400ba1ba000c005816c801f0c0c00783ab07ce15c40739332801741442b89057021a01249678225002e076400182bf05520454005809f00460e9c15f82a9033e171c1f989a301b9005e00a8003002e4da4828856d013e02c42a4800500022bcc06783a726b60edc0d386451181008e06e83072905007e15f82b700da01ac2e383b6802f0afc15b9057021a4b3c0058003013e154c00182bf0552045404f80dd017a520a00ac0150002167439c944902be000c31686e91a2900560008150802713a42b340058006001400992d902d9004e00a8005009e00b41e580130ad6000401a80030b1203e48d089bd15c6011401b8f428027005c0098030802f001415f82a9002a00b400b86d500f23dc476c84d101b9005e01683cb000600544de91a1000a) (ReplayFast.packedGroup 5 0x46c09b80150a2205d483c83b7094e063c0d38447249e1bfc5fc937b17e50056000811b007a4f3c006834900ee18640f0801e801f0aa40a3810d000603345d983b70b8e3224348400b8892000c0028009001a4f3c00d837d0626002c10c804f0a96003c2a9851100a2169415f83a7003a31046b188490e0a0a2c577400f80120034002800323f60094211400982f20016001816d000a002400b800d009e366432280148013003400180010056008c00780091b321062004c023001a0004007802b0016013c00185531b3200544de82bf018a0e9c03e809b0011008e0118001001a4f3c93680d7257e00ac00591fb017e00963a680d28047008c00693cf06fa00ac2a9800d074e358c0d380a10a3a0cd41db40238002003400193cf24da0df406b92bf0056002c10c854b08de0e9c05f810d0aa6144415f801906b62ecc55683b7072a130a00fc00d06922fdc09b803d0f1a01ec5538bf080370dfc0064017801a0d2400b801b0a8a007c5f58a47159a094440887bd0a7230f4624814514b1007e00d85390046007c5578ac7004a514431d40238432000c27a814d0315007e00680170ece0d2400f80270412008c143802917ca2f845f486eb03261c3a014c20927ea05ba013ca27148251448bb40238412008c0b78be0804708249fa81bd17c602145f2401f802e00341a485f900fe1104590401b804e007c00d8017001a0d240028a47004629bc04e88110f7a02c4523853d187a4edc5664027803e006c0068005004e122401489670a7a13d4016809d01da22dc0e98bbd07d100b60068349000a000451d8c2b27ea4d0a014c005004e1224001802928d2172c6184029803e14f40588027003651440148a3d001a0d244ec93d7148900a60068349284e20443de800113824edc4d540278036007c01380011371009e01e800d0692259c29e84f500f64fd4008401f8036005c002801f0046009c01e8c2304221bac5359458804f001400b801f0046006c0068349091228ec61782110afe2cca011cc33091230a200fc0170002008c579801e8047005c011800d013a02c400d83491292291c6248c4f14de06244088c430f7a0fe40708acd0326467461e401f802e007c011c00d013a22dc07682190ef20a1c2a581c50065007e006809d116e02c4076801b002e086400f80230196029c1df82be804751440d7401f8356172c4dd401b802e00145ee8a2717d612242fb8bdf003604fc9fe800d013a032c45b80ed1266086402781c50936074c5f09129010e0e94311834b0aa6146a00dc00d000a2f742448bdf013a0764006800517ba12245ef809d00064b64058801717d617dc5138219009e)) (q (ReplayFast.packedGroup 2 0x13cc00692d90a86367400180510eea013c00e8009057e16940008699261a130a000c00d057e0aa406e85431b3a014496c800109c6156a000c53b0a8636743ba8001057e09341df88cf0042241c009805a801300146ce90e5001900160068349000200149e7801b05fa0df400480b100160afc1d3800f0022) (q (ReplayFast.packedGroup 1 0x1de49e782870a7a066a002c02b00320434000849b018e361c00640038032000410a80032152003415f805906ea0e6c0ab4001800605b410c8005021a) (ReplayFast.packedGroup 0 0x382c5000600140008547042a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34003 : (runProg 6 (evenMask 217) (s34003,get4 s34003 0) p34003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h52 h76 h84 h86 h88 h94 h96 h99 h104 h106 h110 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7687,(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R (R Z4951 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5731 u96 96),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2774,Z6767,Z2774,Z2774⟩⟩,⟨⟨Z180,Z3811,Z180,Z180⟩,⟨Z1038,(R Z5076 u86 86),Z1038,Z1038⟩,⟨(R u99 Z2016 99),Z5827,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2992,Z6922,Z2992,Z2992⟩⟩,⟨⟨Z368,(R Z4262 u86 86),Z368,Z368⟩,⟨Z1318,(R (R Z5320 u86 86) u106 106),Z1318,Z1318⟩,⟨Z2252,Z6099,Z2252,Z2252⟩,⟨(R u127 Z3164 127),(R Z7111 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z580,(R (R Z4740 u76 76) u96 96),Z580,Z580⟩,⟨Z1447,(R Z5539 u96 96),Z1447,Z1447⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6474,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3320,Z7292,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,Z7810,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4991 u76 76) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1859,(R Z5754 u106 106),Z1859,Z1859⟩,⟨(R Z2804 u86 86),Z6810,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5118,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2054 u48 48),Z5856,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u63 Z3024 63),Z6977,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4350,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1334,(R (R Z5363 u86 86) u96 96),Z1334,Z1334⟩,⟨(R Z2317 u46 46),Z6194,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u110 Z3211 110),Z7158,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z657 79),Z4824,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5584,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2576 113),(R Z6634 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3397,(R Z7378 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z922 20),(R Z5016 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1919 u97 97),Z5777,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2859,Z6847,Z2859,Z2859⟩⟩,⟨⟨Z271,Z3881,Z271,Z271⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5149,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2135 u97 97),Z5935,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u52 Z3085 52),(R Z7021 u104 104),(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨Z465,Z4558,Z465,Z465⟩,⟨Z1389,(R Z5382 u86 86),Z1389,Z1389⟩,⟨(R u110 Z2383 110),Z6234,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3237 63),Z7194,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4883 u106 106),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1629 u30 30),(R Z5632 u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u52 (R u20 Z2656 20) 52),Z6715,(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,⟨Z3460,(R Z7473 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3730,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z972 20),(R (R Z5036 u76 76) u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u110 Z1955 110),(R Z5801 u106 106),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u113 Z2952 113),Z6895,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4070 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1285,Z5167,Z1285,Z1285⟩,⟨(R Z2215 u35 35),Z6023,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R Z3122 u116 116),Z7052,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z510 u106 106),Z4642,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1406,(R Z5409 u86 86),Z1406,Z1406⟩,⟨(R u49 Z2514 49),(R Z6322 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7250 u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4915 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z5710 u96 96) u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2731 113),Z6742,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3527,(R Z7645 u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R Z7752 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z4972 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u52 Z1830 52),(R (R Z5736 u96 96) u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2779,Z6774,Z2779,Z2779⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3820,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1063,(R Z5080 u86 86),Z1063,Z1063⟩,⟨Z2033,Z5837,Z2033,Z2033⟩,⟨Z3004,Z6934,Z3004,Z3004⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4286 u86 86) u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1322,(R Z5338 u86 86),Z1322,Z1322⟩,⟨Z2262,Z6131,Z2262,Z2262⟩,⟨Z3177,Z7117,Z3177,Z3177⟩⟩,⟨⟨Z588,(R Z4745 u76 76),Z588,Z588⟩,⟨(R Z1471 u30 30),Z5548,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u52 (R u49 Z2544 49) 52),Z6547,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3324,(R Z7325 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R Z7825 u104 104),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5003 u76 76) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,Z5760,Z1892,Z1892⟩,⟨(R u63 Z2826 63),Z6817,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,Z5126,Z1129,Z1129⟩,⟨Z2084,Z5866,Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z6994 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4413,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,(R (R Z5368 u86 86) u96 96),Z1356,Z1356⟩,⟨(R u110 Z2327 110),(R Z6205 u104 104),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u110 Z3215 110),Z7166,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z669,(R Z4849 u96 96),Z669,Z669⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5601 u96 96) u106 106),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u52 (R u49 Z2596 49) 52),(R Z6651 u104 104),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3420,Z7411,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3703,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z926 20),(R Z5021 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1924,Z5782,Z1924,Z1924⟩,⟨(R Z2883 u24 24),(R Z6864 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z277,(R Z3974 u76 76),Z277,Z277⟩,⟨Z1241,Z5154,Z1241,Z1241⟩,⟨Z2144,Z5959,Z2144,Z2144⟩,⟨Z3094,Z7029,Z3094,Z3094⟩⟩,⟨⟨Z475,Z4586,Z475,Z475⟩,⟨Z1394,(R Z5387 u86 86),Z1394,Z1394⟩,⟨(R u110 Z2394 110),Z6254,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u63 Z3242 63),Z7201,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4892,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5642,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 Z2664 52),Z6725,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3467,Z7572,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u52 (R u20 Z979 20) 52),(R Z5042 u76 76),(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨(R u110 Z1959 110),Z5806,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u113 Z2958 113),Z6901,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4126 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1290,(R Z5175 u106 106),Z1290,Z1290⟩,⟨(R u99 Z2223 99),Z6035,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u63 Z3126 63),Z7062,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4697,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1410,(R Z5417 u86 86),Z1410,Z1410⟩,⟨(R u49 Z2521 49),Z6347,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3268 63),Z7256,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4920 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z5715 u96 96),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2739 113),Z6748,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3534,Z7651,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,Z7758,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R Z4981 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u52 Z1834 52),(R Z5741 u96 96),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2790,Z6783,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1071 u86 86),(R Z5085 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,(R Z5842 u106 106),Z2040,Z2040⟩,⟨Z3013,Z6959,Z3013,Z3013⟩⟩,⟨⟨Z390,(R Z4306 u86 86),Z390,Z390⟩,⟨(R u94 Z1326 94),(R (R Z5345 u86 86) u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u112 Z2273 112),Z6150,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3199 u30 30),Z7135,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4759,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1481 94),Z5564,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2548 49),Z6567,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R Z7336 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,Z7836,(R u1 Z39 1)⟩,⟨Z889,(R (R Z5007 u76 76) u96 96),Z889,Z889⟩,⟨Z1897,Z5766,Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6824,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u88 Z1158 88),(R Z5139 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,Z5879,Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z7000,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4478,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z5373 u86 86),Z1375,Z1375⟩,⟨Z2339,Z6211,Z2339,Z2339⟩,⟨(R u110 (R u94 Z3219 94) 110),Z7178,(R u110 (R u94 Z3219 94) 110),(R u110 (R u94 Z3219 94) 110)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4861 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5607 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u99 Z2632 99) 113),Z6671,(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3437,Z7426,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z937,(R Z5026 u76 76),Z937,Z937⟩,⟨Z1930,(R Z5789 u106 106),Z1930,Z1930⟩,⟨Z2912,Z6873,Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),Z4010,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1260,(R Z5158 u106 106),Z1260,Z1260⟩,⟨Z2151,Z5990,Z2151,Z2151⟩,⟨Z3109,Z7038,Z3109,Z3109⟩⟩,⟨⟨Z484,Z4602,Z484,Z484⟩,⟨Z1398,(R (R Z5397 u86 86) u106 106),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6270,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z7226,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R (R Z4905 u76 76) u86 86),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨Z1734,(R Z5653 u96 96),Z1734,Z1734⟩,⟨(R u52 Z2668 52),Z6731,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3495,(R Z7590 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3765,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z5048 u76 76),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1969,Z5814,Z1969,Z1969⟩,⟨Z2978,Z6907,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),Z4154,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1297,Z5181,Z1297,Z1297⟩,⟨(R u99 Z2235 99),Z6054,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u63 Z3139 63),(R Z7075 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4702,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u20 Z1414 20),Z5464,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2527 113),Z6430,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R Z7273 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4942 u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u99 Z1799 99),(R Z5719 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2753,Z6754,Z2753,Z2753⟩,⟨Z3560,(R Z7668 u104 104),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7797 u104 104),(R u65 Z22 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4986 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u52 Z1838 52),(R Z5750 u96 96),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2800,Z6788,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z206 1),Z3843,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1082,Z5105,Z1082,Z1082⟩,⟨Z2049,(R Z5851 u106 106),Z2049,Z2049⟩,⟨(R Z3017 u106 106),Z6972,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z401 u104 104),Z4330,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1330,(R Z5351 u86 86),Z1330,Z1330⟩,⟨(R (R Z2292 u76 76) u106 106),Z6170,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z7152 u104 104),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4789 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R Z5571 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2572 113),Z6611,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R Z7355 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5012 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1906,(R Z5771 u106 106),Z1906,Z1906⟩,⟨(R u127 Z2849 127),(R Z6841 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z1167,(R Z5145 u96 96),Z1167,Z1167⟩,⟨(R (R Z2130 u97 97) u106 106),Z5903,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3068,Z7015,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),(R Z4542 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z5377 u86 86),Z1382,Z1382⟩,⟨(R u112 (R u110 Z2376 110) 112),Z6226,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨(R u110 (R u94 Z3223 94) 110),Z7186,(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4871,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5614,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u99 Z2636 99) 113),Z6687,(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3454,Z7433,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z964 u84 84),(R Z5030 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R Z5796 u106 106),Z1937,Z1937⟩,⟨(R u113 Z2940 113),Z6884,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4026,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1267,Z5163,Z1267,Z1267⟩,⟨Z2189,(R Z6003 u104 104),Z2189,Z2189⟩,⟨(R Z3118 u116 116),(R Z7046 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z506 u76 76),Z4614,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1402 20),(R Z5403 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6290,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3256 127),Z7232,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R Z4911 u76 76),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z1750,(R Z5691 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2706 49),Z6736,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,Z7622,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z159,Z3794,Z159,Z159⟩,⟨Z1025,(R Z5056 u76 76),Z1025,Z1025⟩,⟨Z1981,(R Z5818 u106 106),Z1981,Z1981⟩,⟨Z2988,Z6915,Z2988,Z2988⟩⟩,⟨⟨Z353,Z4178,Z353,Z353⟩,⟨Z1304,Z5190,Z1304,Z1304⟩,⟨Z2245,Z6079,Z2245,Z2245⟩,⟨(R u127 Z3153 127),Z7101,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z567,(R Z4733 u76 76),Z567,Z567⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5510 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2533 113),Z6462,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7281,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4946 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u99 Z1809 99),(R Z5724 u96 96),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨Z2768,Z6759,Z2768,Z2768⟩,⟨Z3577,Z7676,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7741 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R (R Z4968 u76 76) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R Z5732 u96 96) u106 106),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2776,Z6771,Z2776,Z2776⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3813,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1046,(R (R Z5077 u86 86) u96 96),Z1046,Z1046⟩,⟨(R u99 Z2022 99),Z5830,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2995,(R Z6925 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4270 u86 86) u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1319 94),(R Z5327 u86 86),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2256,Z6102,Z2256,Z2256⟩,⟨(R u127 Z3165 127),Z7112,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z581,(R Z4742 u76 76),Z581,Z581⟩,⟨Z1464,(R Z5540 u96 96),Z1464,Z1464⟩,⟨Z2541,Z6487,Z2541,Z2541⟩,⟨Z3321,Z7295,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7811,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4993 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5756,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2805 u86 86),(R Z6811 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5121,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2055 u48 48),Z5860,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z3025 63),Z6980,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4362,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1338,(R (R Z5364 u86 86) u96 96),Z1338,Z1338⟩,⟨(R Z2318 u46 46),Z6195,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u94 Z3212 94),Z7161,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4827 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),Z5586,(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2577 113),(R Z6635 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3412,(R Z7381 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z923 20),(R Z5018 u76 76),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1920 u97 97),Z5778,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u52 Z2860 52),(R Z6856 u104 104),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z272,Z3882,Z272,Z272⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5150 u106 106),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2138,Z5947,Z2138,Z2138⟩,⟨(R u52 Z3086 52),Z7022,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z471,Z4570,Z471,Z471⟩,⟨Z1390,(R (R Z5383 u86 86) u106 106),Z1390,Z1390⟩,⟨(R u112 (R u110 Z2388 110) 112),Z6242,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨(R u63 Z3238 63),(R Z7195 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4884 u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5635 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u52 (R u20 Z2657 20) 52),Z6716,(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩,⟨Z3462,Z7481,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3732,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u20 Z973 20),(R (R Z5037 u76 76) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1956,Z5802,Z1956,Z1956⟩,⟨(R u113 Z2953 113),Z6896,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4086 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1286,Z5169,Z1286,Z1286⟩,⟨(R u99 Z2217 99),Z6027,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3123 u116 116),Z7056,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4646,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1407,(R Z5410 u86 86),Z1407,Z1407⟩,⟨(R u49 Z2515 49),(R Z6323 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7251,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),(R Z4916 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z5711 u96 96),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2732 113),Z6743,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3528,Z7646,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z7753 u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4976 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1831,(R (R Z5737 u96 96) u106 106),Z1831,Z1831⟩,⟨Z2781,Z6777,Z2781,Z2781⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3823,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1064,(R (R Z5081 u86 86) u106 106),Z1064,Z1064⟩,⟨Z2034,(R Z5838 u106 106),Z2034,Z2034⟩,⟨Z3006,Z6936,Z3006,Z3006⟩⟩,⟨⟨Z380,(R Z4290 u86 86),Z380,Z380⟩,⟨Z1323,(R (R Z5341 u86 86) u96 96),Z1323,Z1323⟩,⟨(R Z2263 u48 48),Z6139,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3182,(R Z7130 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z590,(R Z4749 u76 76),Z590,Z590⟩,⟨(R u94 Z1478 94),Z5549,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u52 (R u49 Z2545 49) 52),Z6551,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3325,Z7331,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R Z7826 u104 104),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5004 u76 76) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,(R Z5761 u106 106),Z1893,Z1893⟩,⟨Z2829,Z6819,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1148,Z5129,Z1148,Z1148⟩,⟨Z2104,Z5867,Z2104,Z2104⟩,⟨(R u127 Z3050 127),Z6995,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4415,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R (R Z5370 u86 86) u96 96),Z1364,Z1364⟩,⟨(R u110 Z2329 110),(R Z6206 u104 104),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u94 Z3216 94),Z7172,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z671,(R (R Z4852 u96 96) u106 106),Z671,Z671⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5603 u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6654,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3432,(R Z7416 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R (R Z5022 u76 76) u106 106),Z934,Z934⟩,⟨Z1925,Z5786,Z1925,Z1925⟩,⟨(R u88 Z2889 88),(R Z6867 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z284,(R Z3986 u86 86),Z284,Z284⟩,⟨Z1242,Z5155,Z1242,Z1242⟩,⟨Z2145,Z5962,Z2145,Z2145⟩,⟨Z3100,Z7030,Z3100,Z3100⟩⟩,⟨⟨Z478,Z4590,Z478,Z478⟩,⟨Z1395,(R Z5388 u86 86),Z1395,Z1395⟩,⟨(R u110 (R Z2399 u106 106) 110),Z6255,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨(R u63 Z3247 63),Z7215,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u110 Z710 110),Z4893,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1712,Z5644,Z1712,Z1712⟩,⟨(R u52 (R u20 Z2665 20) 52),Z6726,(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3488,Z7573,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3741,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5044 u76 76),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1960,Z5808,Z1960,Z1960⟩,⟨Z2961,Z6902,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),Z4130,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1291,(R Z5176 u106 106),Z1291,Z1291⟩,⟨(R u99 Z2224 99),Z6038,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u63 Z3127 63),Z7066,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4698,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1411 20),Z5418,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z7265 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4938 u76 76) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u99 Z1796 99),(R Z5716 u96 96),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u113 Z2743 113),Z6749,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R Z7660 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7761,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4982 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u52 Z1835 52),(R Z5742 u96 96),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2791,Z6785,Z2791,Z2791⟩⟩,⟨⟨(R u1 Z199 1),Z3830,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1072 u86 86),(R Z5086 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2042,(R Z5844 u106 106),Z2042,Z2042⟩,⟨(R Z3014 u106 106),Z6961,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4310 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1327 94),(R Z5347 u86 86),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u112 Z2274 112),Z6151,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3200 u30 30) u46 46),Z7136,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z622 15),Z4760,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1482 94),(R Z5566 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2549 49),(R Z6603 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3373,Z7338,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3683,Z7842,(R u1 Z40 1)⟩,⟨Z910,(R (R Z5009 u76 76) u96 96),Z910,Z910⟩,⟨Z1899,Z5767,Z1899,Z1899⟩,⟨(R u127 Z2841 127),Z6827,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R u88 Z1159 88),(R Z5140 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,Z5883,Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z7009 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4514 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R Z5374 u86 86),Z1376,Z1376⟩,⟨Z2340,Z6214,Z2340,Z2340⟩,⟨(R u110 Z3220 110),Z7180,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R Z693 u46 46),Z4863,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5608,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6682,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,(R Z7427 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,⟨Z960,(R Z5027 u76 76),Z960,Z960⟩,⟨Z1931,Z5791,Z1931,Z1931⟩,⟨(R u49 Z2920 49),Z6876,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z295,Z4014,Z295,Z295⟩,⟨Z1262,Z5159,Z1262,Z1262⟩,⟨Z2152,Z5991,Z2152,Z2152⟩,⟨Z3110,Z7041,Z3110,Z3110⟩⟩,⟨⟨Z485,Z4609,Z485,Z485⟩,⟨(R u20 Z1399 20),(R (R Z5400 u86 86) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6274,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R u127 Z3252 127),Z7228,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4907 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1735,(R Z5661 u96 96),Z1735,Z1735⟩,⟨Z2700,Z6732,Z2700,Z2700⟩,⟨Z3496,Z7596,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3771,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u52 (R u20 Z990 20) 52),(R Z5049 u76 76),(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨(R u110 Z1970 110),Z5815,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2981,(R Z6910 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z343 79),Z4155,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,Z5182,Z1298,Z1298⟩,⟨(R Z2238 u111 111),Z6063,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3140 63),Z7081,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4703,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1424,(R Z5491 u106 106),Z1424,Z1424⟩,⟨(R u113 Z2529 113),Z6443,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z7276 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4943 u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u99 Z1800 99),(R Z5720 u96 96),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2761,Z6756,Z2761,Z2761⟩,⟨Z3561,(R Z7671 u104 104),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R Z7798 u104 104),(R u65 Z24 65)⟩,⟨Z811,(R Z4988 u76 76),Z811,Z811⟩,⟨(R u99 Z1846 99),(R Z5751 u96 96),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2801 u86 86),Z6791,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1083,Z5109,Z1083,Z1083⟩,⟨(R Z2051 u48 48),(R Z5852 u106 106),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3018,Z6974,Z3018,Z3018⟩⟩,⟨⟨Z406,Z4334,Z406,Z406⟩,⟨(R u94 Z1331 94),(R (R Z5352 u86 86) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨Z3208,(R Z7153 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4792 u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1532 94),Z5572,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2573 113),Z6623,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,Z7356,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z914 u84 84),(R Z5013 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1911,(R Z5772 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z6842,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z268,Z3878,Z268,Z268⟩,⟨Z1181,(R Z5146 u96 96),Z1181,Z1181⟩,⟨(R (R Z2131 u97 97) u106 106),Z5907,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3071,(R Z7016 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R Z4550 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R Z5379 u86 86),Z1383,Z1383⟩,⟨(R u112 (R u110 Z2377 110) 112),Z6227,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u63 Z3232 63),Z7187,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4874,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5615,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 Z2652 52),Z6711,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3455,(R Z7446 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z965 u84 84),(R Z5031 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1940,(R Z5797 u106 106),Z1940,Z1940⟩,⟨(R u113 Z2943 113),Z6889,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4042,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1274,Z5164,Z1274,Z1274⟩,⟨(R Z2211 u35 35),Z6007,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R Z3119 u116 116),Z7047,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4618,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R Z5405 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2509 49),Z6291,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7233,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4912 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1751,Z5700,Z1751,Z1751⟩,⟨(R u49 Z2707 49),Z6738,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3522,Z7626,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3797,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1031,(R Z5073 u86 86),Z1031,Z1031⟩,⟨Z2001,(R Z5821 u106 106),Z2001,Z2001⟩,⟨Z2989,Z6916,Z2989,Z2989⟩⟩,⟨⟨Z354,Z4186,Z354,Z354⟩,⟨Z1308,(R (R Z5316 u86 86) u96 96),Z1308,Z1308⟩,⟨Z2246,Z6082,Z2246,Z2246⟩,⟨(R u127 Z3154 127),Z7106,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,(R (R Z4735 u76 76) u86 86),Z576,Z576⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5514 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),(R Z6465 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7282,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4947 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R Z5725 u96 96) u106 106),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2769,Z6762,Z2769,Z2769⟩,⟨Z3578,Z7677,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z7746,(R u1 Z5 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4969 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1818,(R (R Z5733 u96 96) u106 106),Z1818,Z1818⟩,⟨Z2777,(R Z6772 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R Z189 u76 76),Z3816,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1048,(R Z5078 u86 86),Z1048,Z1048⟩,⟨(R (R Z2027 u104 104) u111 111),Z5831,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2998,Z6930,Z2998,Z2998⟩⟩,⟨⟨(R Z377 u24 24),(R Z4278 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 Z1320 94),(R (R Z5329 u86 86) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2257,Z6103,Z2257,Z2257⟩,⟨(R u127 Z3166 127),Z7113,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z586,(R Z4743 u76 76),Z586,Z586⟩,⟨Z1465,(R Z5544 u106 106),Z1465,Z1465⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6539,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3322,(R Z7300 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7821 u104 104),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5000 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z5758,Z1871,Z1871⟩,⟨Z2806,Z6812,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5124,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2056 u48 48),Z5861,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u63 Z3037 63),Z6981,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4366,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,(R (R Z5365 u86 86) u96 96),Z1341,Z1341⟩,⟨(R Z2319 u46 46),Z6202,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 (R u94 Z3213 94) 110),Z7162,(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4831 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5598 u96 96),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R Z2593 u116 116),(R Z6645 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3417,(R Z7382 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z924 20),(R Z5019 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1922 u97 97),Z5780,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u52 Z2871 52),Z6861,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z273,Z3885,Z273,Z273⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5151,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2139,Z5951,Z2139,Z2139⟩,⟨Z3087,Z7025,Z3087,Z3087⟩⟩,⟨⟨Z472,Z4577,Z472,Z472⟩,⟨Z1392,(R Z5384 u86 86),Z1392,Z1392⟩,⟨(R u112 (R u110 Z2389 110) 112),Z6245,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨(R u63 Z3239 63),Z7196,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4886 u106 106),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5636 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 (R u20 Z2660 20) 52),Z6719,(R u52 (R u20 Z2660 20) 52),(R u52 (R u20 Z2660 20) 52)⟩,⟨Z3463,Z7568,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z5039 u76 76) u106 106),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1957,Z5804,Z1957,Z1957⟩,⟨(R u113 Z2955 113),Z6899,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4090 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z5170,Z1287,Z1287⟩,⟨Z2218,Z6031,Z2218,Z2218⟩,⟨Z3124,Z7058,Z3124,Z3124⟩⟩,⟨⟨Z512,(R Z4650 u106 106),Z512,Z512⟩,⟨(R u20 Z1408 20),(R Z5415 u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2518 49),Z6330,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z7252,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4918 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1761 u97 97),(R Z5712 u96 96),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2733 113),Z6746,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,Z7647,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7754,(R u1 Z14 1)⟩,⟨(R u15 Z761 15),(R Z4977 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u52 Z1832 52),(R Z5738 u96 96),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2782,Z6778,Z2782,Z2782⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3826,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1065,(R Z5082 u86 86),Z1065,Z1065⟩,⟨Z2036,(R Z5840 u106 106),Z2036,Z2036⟩,⟨Z3009,(R Z6939 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u88 Z382 88),(R Z4294 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1324,(R Z5342 u86 86),Z1324,Z1324⟩,⟨(R Z2264 u48 48),(R Z6143 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3188,Z7131,Z3188,Z3188⟩⟩,⟨⟨Z591,(R Z4752 u86 86),Z591,Z591⟩,⟨(R u94 Z1479 94),(R Z5552 u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2546 49),Z6563,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7333,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R Z7832 u104 104),(R u1 Z37 1)⟩,⟨Z864,(R (R (R Z5005 u76 76) u96 96) u106 106),Z864,Z864⟩,⟨Z1894,Z5762,Z1894,Z1894⟩,⟨(R u127 Z2834 127),(R Z6822 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),Z5132,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,Z5868,Z2105,Z2105⟩,⟨(R u127 Z3051 127),Z6996,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4442 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R Z5371 u86 86) u96 96),Z1366,Z1366⟩,⟨(R u110 Z2330 110),(R Z6207 u104 104),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u110 Z3217 110),Z7173,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z676,(R Z4857 u96 96),Z676,Z676⟩,⟨Z1553,(R Z5605 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2607 49),Z6655,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3433,Z7422,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,(R Z5023 u76 76),Z935,Z935⟩,⟨Z1927,Z5787,Z1927,Z1927⟩,⟨(R u88 Z2900 88),(R Z6868 u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z286,Z3990,Z286,Z286⟩,⟨Z1248,Z5156,Z1248,Z1248⟩,⟨Z2146,Z5963,Z2146,Z2146⟩,⟨Z3101,Z7036,Z3101,Z3101⟩⟩,⟨⟨Z482,(R Z4594 u106 106),Z482,Z482⟩,⟨(R u20 Z1396 20),(R Z5389 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6262,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R Z7220 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4895,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1723,Z5645,Z1723,Z1723⟩,⟨(R u52 (R u20 Z2666 20) 52),Z6729,(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3491,Z7576,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3756,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u20 Z984 20),(R Z5045 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u110 Z1967 110),Z5809,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2965,Z6904,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),Z4142,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1292,Z5178,Z1292,Z1292⟩,⟨(R u99 Z2229 99),Z6039,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u63 Z3128 63),Z7067,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4699,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1412 20),Z5434,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2525 113),Z6411,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),Z7271,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4939 u76 76) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u99 Z1797 99),(R Z5717 u96 96),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u113 Z2744 113),Z6751,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,Z7662,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7762,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z4983 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1836,(R Z5744 u96 96),Z1836,Z1836⟩,⟨Z2793,(R Z6786 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R Z5087 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2043,(R Z5845 u106 106),Z2043,Z2043⟩,⟨(R Z3015 u106 106),(R Z6964 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z393 88),Z4322,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1328,(R Z5349 u86 86),Z1328,Z1328⟩,⟨Z2276,Z6163,Z2276,Z2276⟩,⟨(R (R Z3201 u30 30) u46 46),Z7150,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4761 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1483 94),(R Z5569 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2550 49),Z6607,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z7341,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,Z7848,(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5010 u76 76) u96 96),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1900,(R Z5768 u106 106),Z1900,Z1900⟩,⟨(R u127 Z2846 127),Z6828,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨(R u88 Z1161 88),(R (R Z5141 u96 96) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,Z5887,Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z7011,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4518 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,(R (R Z5375 u86 86) u106 106),Z1377,Z1377⟩,⟨Z2341,Z6215,Z2341,Z2341⟩,⟨(R u94 Z3221 94),(R Z7181 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4865,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5610 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u99 Z2634 99) 113),Z6683,(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3451,Z7429,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z961,(R Z5028 u76 76),Z961,Z961⟩,⟨Z1934,Z5794,Z1934,Z1934⟩,⟨(R u49 Z2921 49),Z6877,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z296 u86 86),Z4018,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1264,Z5160,Z1264,Z1264⟩,⟨Z2156,Z5999,Z2156,Z2156⟩,⟨Z3113,Z7043,Z3113,Z3113⟩⟩,⟨⟨Z491,Z4610,Z491,Z491⟩,⟨Z1400,(R (R Z5401 u86 86) u106 106),Z1400,Z1400⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6286,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R u127 Z3253 127),Z7230,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4908 u76 76),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1736,Z5669,Z1736,Z1736⟩,⟨(R u49 Z2701 49),Z6733,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3512,(R Z7616 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3773,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z5054 u76 76),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R Z1973 u104 104),Z5816,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2984,Z6911,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z344 79),Z4158,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,Z5184,Z1302,Z1302⟩,⟨Z2242,Z6071,Z2242,Z2242⟩,⟨(R u127 Z3151 127),Z7095,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4706,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5501,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2530 113),Z6453,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7277 u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4944 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u99 Z1801 99),(R Z5722 u96 96),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2762,(R Z6757 u104 104),Z2762,Z2762⟩,⟨Z3572,(R Z7672 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R Z7801 u104 104),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u99 Z1848 99),(R Z5752 u96 96),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2802 u86 86),Z6806,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,Z5113,Z1086,Z1086⟩,⟨(R Z2052 u48 48),Z5854,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u63 Z3019 63),(R Z6975 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4342 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1332 94),(R Z5357 u86 86),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2312,Z6182,Z2312,Z2312⟩,⟨(R u110 Z3209 110),(R Z7156 u104 104),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4796 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1533 94),Z5575,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2574 113),Z6627,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3394,Z7360,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u86 86),(R (R Z5014 u76 76) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1912,(R Z5773 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2852 127),Z6843,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z269,Z3879,Z269,Z269⟩,⟨(R u88 Z1218 88),(R Z5147 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z5915,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u52 Z3073 52),(R Z7017 u104 104),(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨Z455,Z4553,Z455,Z455⟩,⟨Z1387,(R Z5380 u86 86),Z1387,Z1387⟩,⟨(R u112 (R u110 Z2378 110) 112),Z6230,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R u63 Z3233 63),Z7190,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,Z4875,Z702,Z702⟩,⟨(R (R Z1627 u24 24) u30 30),Z5623,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u52 (R u20 Z2654 20) 52),Z6713,(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3456,Z7451,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3727,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z966 u84 84),(R Z5034 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1943,(R Z5799 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2946 113),Z6891,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4058 u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1282,(R Z5165 u106 106),Z1282,Z1282⟩,⟨Z2212,Z6010,Z2212,Z2212⟩,⟨Z3120,Z7048,Z3120,Z3120⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4622 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1404,(R Z5406 u86 86),Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z6302,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z7236,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4913 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1754,(R Z5708 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2719 49),Z6740,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,Z7632,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3799,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1032,(R Z5074 u86 86),Z1032,Z1032⟩,⟨(R Z2002 u35 35),(R Z5822 u106 106),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2990,Z6917,Z2990,Z2990⟩⟩,⟨⟨Z364,(R Z4254 u86 86),Z364,Z364⟩,⟨(R u94 Z1315 94),(R Z5317 u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2250,Z6083,Z2250,Z2250⟩,⟨(R u127 Z3162 127),Z7108,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z577,(R Z4737 u76 76),Z577,Z577⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5533 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2536 113),(R Z6466 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7285,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4949 u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z5729 u96 96),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2771,Z6763,Z2771,Z2771⟩,⟨Z3579,Z7680,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z7749 u104 104),(R u1 Z8 1)⟩,⟨Z758,(R Z4970 u76 76),Z758,Z758⟩,⟨Z1829,(R (R Z5735 u96 96) u106 106),Z1829,Z1829⟩,⟨Z2778,Z6773,Z2778,Z2778⟩⟩,⟨⟨(R Z190 u84 84),Z3817,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,(R Z5079 u86 86),Z1049,Z1049⟩,⟨Z2031,Z5835,Z2031,Z2031⟩,⟨Z3002,Z6931,Z3002,Z3002⟩⟩,⟨⟨(R Z378 u24 24),(R Z4282 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 Z1321 94),(R Z5337 u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2258,Z6106,Z2258,Z2258⟩,⟨Z3175,Z7116,Z3175,Z3175⟩⟩,⟨⟨Z587,(R (R Z4744 u76 76) u106 106),Z587,Z587⟩,⟨(R Z1470 u30 30),Z5546,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6543 u104 104),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3323,Z7320,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3665,(R Z7822 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5002 u76 76) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z5759,Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z6816,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5125,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z6993,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4370,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1343,Z1343⟩,⟨(R u110 Z2326 110),Z6203,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3214,Z7165,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),Z4836,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5599 u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u52 (R u49 Z2595 49) 52),(R Z6647 u104 104),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3418,Z7387,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z925 20),(R Z5020 u76 76),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1923 u97 97),Z5781,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u52 Z2876 52),Z6862,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z275,Z3886,Z275,Z275⟩,⟨Z1235,Z5152,Z1235,Z1235⟩,⟨Z2140,Z5955,Z2140,Z2140⟩,⟨(R u52 Z3091 52),Z7026,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨Z474,Z4579,Z474,Z474⟩,⟨Z1393,(R Z5385 u86 86),Z1393,Z1393⟩,⟨(R u112 (R u110 Z2390 110) 112),Z6246,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨(R u63 Z3241 63),Z7197,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z4889,(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5637 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 Z2661 52),(R Z6724 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3465,(R Z7571 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3735,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u20 Z978 20),(R (R Z5040 u76 76) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u110 Z1958 110),Z5805,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u113 Z2956 113),Z6900,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4094 u76 76) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1288,(R Z5172 u106 106),Z1288,Z1288⟩,⟨Z2219,Z6034,Z2219,Z2219⟩,⟨(R u63 Z3125 63),(R Z7061 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4690,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u20 Z1409 20),(R Z5416 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2519 49),Z6343,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3266 63),Z7255,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4919 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5714 u96 96),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2738 113),Z6747,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3533,Z7650,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,Z7757,(R u1 Z15 1)⟩,⟨(R u15 Z763 15),(R (R Z4980 u76 76) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1833,(R Z5740 u96 96),Z1833,Z1833⟩,⟨Z2787,Z6781,Z2787,Z2787⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R Z1070 u86 86),(R Z5083 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2037,(R Z5841 u106 106),Z2037,Z2037⟩,⟨(R Z3012 u106 106),Z6941,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4302 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u94 Z1325 94),(R Z5343 u86 86),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2267 u48 48),Z6147,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3198 u46 46),Z7132,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z618,Z4758,Z618,Z618⟩,⟨(R u94 Z1480 94),Z5557,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2547 49),Z6566,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7335,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z7835,(R u1 Z38 1)⟩,⟨(R u20 Z875 20),(R (R Z5006 u76 76) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1896,Z5763,Z1896,Z1896⟩,⟨(R u127 Z2837 127),Z6823,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨(R u88 Z1156 88),(R Z5138 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,Z5872,Z2107,Z2107⟩,⟨(R u127 Z3056 127),Z6999,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4462,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5372 u86 86) u96 96),Z1369,Z1369⟩,⟨Z2338,Z6210,Z2338,Z2338⟩,⟨(R u94 Z3218 94),Z7176,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z682,Z4859,Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5606 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),Z6667,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,Z7424,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R Z5024 u76 76),Z936,Z936⟩,⟨Z1928,Z5788,Z1928,Z1928⟩,⟨(R (R Z2906 u104 104) u116 116),Z6872,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z288,(R Z4006 u96 96),Z288,Z288⟩,⟨Z1259,Z5157,Z1259,Z1259⟩,⟨Z2150,Z5966,Z2150,Z2150⟩,⟨Z3107,Z7037,Z3107,Z3107⟩⟩,⟨⟨Z483,Z4598,Z483,Z483⟩,⟨Z1397,(R Z5391 u86 86),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6266 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z7225,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u110 Z712 110),Z4896,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1733,Z5650,Z1733,Z1733⟩,⟨(R u52 (R u20 Z2667 20) 52),Z6730,(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3493,Z7577,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u52 (R u20 Z985 20) 52),(R Z5046 u76 76),(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨(R u110 Z1968 110),Z5810,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2977,Z6905,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),Z4153,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1296,Z5180,Z1296,Z1296⟩,⟨(R u99 Z2230 99),Z6043,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u63 Z3136 63),Z7070,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4701,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1413,(R Z5462 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2526 113),(R Z6423 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z7272 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u99 Z1798 99),(R (R Z5718 u96 96) u106 106),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u113 Z2745 113),Z6752,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,Z7665,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7768,(R u65 Z21 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4984 u76 76) u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u52 Z1837 52),(R Z5745 u96 96),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2796,Z6787,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z201 1),Z3842,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,(R Z5104 u96 96),Z1075,Z1075⟩,⟨Z2046,(R Z5850 u106 106),Z2046,Z2046⟩,⟨(R Z3016 u106 106),Z6970,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4326 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1329,(R Z5350 u86 86),Z1329,Z1329⟩,⟨(R u112 Z2285 112),Z6167,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3202 u30 30) u46 46),Z7151,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z645 79),Z4762,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R Z5570 u106 106),Z1492,Z1492⟩,⟨(R u49 Z2551 49),Z6610,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,Z7342,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5011 u76 76) u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1901,(R Z5769 u106 106),Z1901,Z1901⟩,⟨(R u127 Z2847 127),Z6840,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z263,Z3876,Z263,Z263⟩,⟨(R u88 Z1162 88),(R Z5142 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2122,Z5895,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z7014,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4522 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z5376 u86 86),Z1381,Z1381⟩,⟨(R Z2347 u111 111),Z6225,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u110 (R u94 Z3222 94) 110),Z7183,(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4869 u106 106),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5612,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6686,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,Z7432,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z962,(R (R Z5029 u76 76) u106 106),Z962,Z962⟩,⟨Z1936,Z5795,Z1936,Z1936⟩,⟨(R u49 Z2932 49),Z6883,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4022 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1265,Z5162,Z1265,Z1265⟩,⟨(R Z2159 u46 46),(R Z6001 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3116,Z7045,Z3116,Z3116⟩⟩,⟨⟨Z502,Z4611,Z502,Z502⟩,⟨Z1401,(R (R Z5402 u86 86) u106 106),Z1401,Z1401⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6287,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨(R u127 Z3254 127),(R Z7231 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R (R Z4910 u76 76) u96 96),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z1737,(R Z5690 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2705 49),Z6735,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3517,(R Z7617 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3774,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1023,(R Z5055 u76 76),Z1023,Z1023⟩,⟨Z1977,(R Z5817 u106 106),Z1977,Z1977⟩,⟨Z2986,Z6912,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z346 79),Z4166,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,Z5185,Z1303,Z1303⟩,⟨Z2244,(R Z6075 u104 104),Z2244,Z2244⟩,⟨(R u127 Z3152 127),(R Z7100 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4726,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5509,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2531 113),Z6455,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z7278,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u99 Z1808 99),(R Z5723 u96 96),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2767,Z6758,Z2767,Z2767⟩,⟨Z3575,Z7673,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,Z7803,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4990 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u99 Z1853 99),Z5753,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2803 u86 86),Z6808,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3849,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,(R Z5116 u96 96),Z1095,Z1095⟩,⟨Z2053,Z5855,Z2053,Z2053⟩,⟨(R u63 Z3023 63),Z6976,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4346,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1333 94),(R Z5360 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2316 u46 46),Z6186,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u94 Z3210 94),(R Z7157 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4815 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1545 94),Z5579,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2575 113),(R Z6631 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,Z7361,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5015 u76 76),Z917,Z917⟩,⟨(R Z1918 u97 97),Z5774,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2855,Z6846,Z2855,Z2855⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z5148,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2134 u97 97) u106 106),Z5931,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u52 Z3082 52),(R Z7020 u104 104),(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨Z1388,(R Z5381 u86 86),Z1388,Z1388⟩,⟨(R u110 Z2382 110),Z6231,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3235 63),Z7192,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4876 u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5624,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u52 Z2655 52),Z6714,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3458,(R Z7472 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z967 u84 84),(R Z5035 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1949 u46 46),(R Z5800 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2947 113),(R Z6894 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4062 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1283,Z5166,Z1283,Z1283⟩,⟨(R Z2214 u35 35),Z6011,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z3121 u116 116),Z7051,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4626,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1405 20),(R Z5407 u86 86),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),Z7237,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4914 u76 76) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1757,(R Z5709 u96 96),Z1757,Z1757⟩,⟨(R u113 Z2727 113),(R Z6741 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,Z7644,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z174,Z3810,Z174,Z174⟩,⟨Z1037,(R Z5075 u86 86),Z1037,Z1037⟩,⟨(R u99 Z2015 99),Z5823,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2991,Z6920,Z2991,Z2991⟩⟩,⟨⟨Z366,(R Z4258 u86 86),Z366,Z366⟩,⟨Z1316,(R Z5318 u86 86),Z1316,Z1316⟩,⟨Z2251,Z6095,Z2251,Z2251⟩,⟨(R u127 Z3163 127),Z7110,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,(R Z4738 u76 76),Z579,Z579⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5535 u96 96) u106 106),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6467 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z7286,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4950 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z5730 u96 96),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2773,Z6764,Z2773,Z2773⟩,⟨Z3589,Z7681,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34003 ok34003)
