import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s22995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135012667535679552) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 1117015860944044076) (lf 11745419399) (lf 11745419399)) (node (lf 1513271053890732048) (lf 103360469073980) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1056863) (lf 1098968476817227812) (lf 1056863) (lf 1056863))) (node (node (lf 85771370446980) (lf 7084387473004291375120) (lf 85771370446980) (lf 85771370446980)) (node (lf 16308953267) (lf 1080973874617516096) (lf 16308953267) (lf 16308953267)) (node (lf 16980353181) (lf 13154484232) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 1098981670956892220) (lf 3391773) (lf 3391773))) (node (node (lf 12282159239) (lf 9150422813661565763608) (lf 12282159239) (lf 12282159239)) (node (lf 16711622839) (lf 13154902111) (lf 16711622839) (lf 16711622839)) (node (lf 876587) (lf 828752500785348644) (lf 876587) (lf 876587)) (lf 3178841)) (node (node (lf 778273) (lf 9298023790048298139676) (lf 778273) (lf 778273)) (node (lf 11806492703664705568800) (lf 860278799299035172) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 738671709728833556) (lf 2007269) (lf 2007269)) (lf 109964250251288))) (node (node (node (lf 1204363) (lf 1117005968225271886) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 7084387493895012302902) (lf 129205167055019) (lf 129205167055019)) (node (lf 14161584277) (lf 14765555903) (lf 14161584277) (lf 14161584277)) (node (lf 2023615) (lf 9002839863767970807850) (lf 2023615) (lf 2023615))) (node (node (lf 7600842263877932630150) (lf 8265069165716397735952) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685090981) (lf 9150593972437638709312) (lf 12685090981) (lf 12685090981)) (node (lf 1153045214564941984) (lf 90165859352584) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326247)) (node (node (lf 828750302635278484) (lf 7896134288639582126104) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 108864469516296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449927727) (lf 1098969577939697702) (lf 7449927727) (lf 7449927727)) (lf 3178857)) (node (node (lf 1826967) (lf 9150593952646429409308) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1099000915631702052) (lf 1630279) (lf 1630279)) (node (lf 70926621122617) (lf 882806691966943252) (lf 70926621122617) (lf 70926621122617)) (lf 1080953531236483100))) (node (node (node (lf 1543577607) (lf 684626311150501904) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810447) (lf 8265105215404137693238) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951430) (lf 13557555288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050865) (lf 1098976173398753330) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013723795) (lf 6715317487938654404632) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1117015866312949856) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 111063022895112) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 14698127515) (lf 9150666008041444212760) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 93467884380202) (lf 68723839311931) (lf 68723839311931)) (node (lf 17181843694) (lf 111063023583288) (lf 17181843694) (lf 17181843694)) (lf 3506553)) (node (node (lf 12953329821) (lf 864793387331960876) (lf 12953329821) (lf 12953329821)) (node (lf 13490503876) (lf 120959098208294) (lf 13490503876) (lf 13490503876)) (node (lf 2056315) (lf 1098986071150985236) (lf 2056315) (lf 2056315)) (lf 131952334995500))) (node (node (node (lf 2885902347) (lf 819734300642869264) (lf 2885902347) (lf 2885902347)) (node (lf 1974447) (lf 1008916280176803898) (lf 1974447) (lf 1974447)) (node (lf 138003542139083) (lf 12818645080) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178761) (lf 1098989372101787704) (lf 3178761) (lf 3178761))) (node (node (lf 10537345173) (lf 1080947480969183256) (lf 10537345173) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 8265123247394833252438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986815079) (lf 6980042760) (lf 7986815079) (lf 7986815079)) (lf 3440961)) (node (node (lf 103914386186381) (lf 8264961085922410414108) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 1004393986301149204) (lf 16980091037) (lf 16980091037)) (node (lf 13724936103172250681444) (lf 13557137496) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 89619861700624)) (node (node (lf 1400995) (lf 119860189937708) (lf 1400995) (lf 1400995)) (node (lf 131405532717199) (lf 122610311905330) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298289549712696230074) (lf 765702103586127908) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 864793393975787578)))) (node (node (node (node (lf 548869) (lf 123158725681248) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 1135043453861691436) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512451469747699730) (lf 103361073111100) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 115457138689183988937637950) (lf 6936741474914936373286) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3154239499) (lf 7600923328666862616592) (lf 3154239499) (lf 3154239499)) (node (lf 133603213631667) (lf 8043708263219759530048) (lf 133603213631667) (lf 133603213631667)) (node (lf 778331) (lf 9396092936) (lf 778331) (lf 778331)) (node (lf 3440927) (lf 13557596264) (lf 3440927) (lf 3440927))) (node (node (lf 1253401) (lf 8043645190834743672856) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 122605478772744) (lf 1515673) (lf 1515673)) (node (lf 16846250155) (lf 90169349439524) (lf 16846250155) (lf 16846250155)) (lf 3391835)) (node (node (lf 86441664369572614215221262) (lf 1080973872201596956) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953526433) (lf 1004403882979688484) (lf 12953526433) (lf 12953526433)) (node (lf 16712130803) (lf 882796796362145812) (lf 16712130803) (lf 16712130803)) (lf 963877532842246168))) (node (node (node (lf 7158066364012550996100) (lf 1008923977362178134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 900825490804703286) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443285653) (lf 13154189407) (lf 16443285653) (lf 16443285653)) (node (lf 2105473) (lf 107763548749866) (lf 2105473) (lf 2105473))) (node (node (lf 10805715085) (lf 8265105194513416765456) (lf 10805715085) (lf 10805715085)) (node (lf 16443187365) (lf 9298276011418640646208) (lf 16443187365) (lf 16443187365)) (node (lf 876647) (lf 91265370996744) (lf 876647) (lf 876647)) (lf 3391789)) (node (node (lf 101165808427158) (lf 9150512885654113337368) (lf 101165808427158) (lf 101165808427158)) (node (lf 103916399583387) (lf 12818513928) (lf 103916399583387) (lf 103916399583387)) (node (lf 16175194319) (lf 107763549175850) (lf 16175194319) (lf 16175194319)) (lf 3342697)) (node (node (lf 2214830105) (lf 9298275991627431346204) (lf 2214830105) (lf 2214830105)) (node (lf 118211393167559) (lf 1004400584578973734) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500640313) (lf 990893083023835156) (lf 66527500640313) (lf 66527500640313)) (lf 100066497314860))) (node (node (node (lf 11208351879) (lf 7600743184681767469072) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 9150593966940080570422) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 14967079114) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018081) (lf 846777890921480248) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161436819) (lf 8264843990133075312664) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 1135043458961997944) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876069) (lf 103359999082504) (lf 1876069) (lf 1876069)) (lf 3211577)) (node (node (lf 14698111115) (lf 819740897712635932) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 122608835199046) (lf 35738221912093) (lf 35738221912093)) (node (lf 7718199347) (lf 101164465848376) (lf 7718199347) (lf 7718199347)) (lf 3391869)) (node (node (lf 15100813465) (lf 1080966172666970156) (lf 15100813465) (lf 15100813465)) (node (lf 1646788) (lf 1099000915765919782) (lf 1646788) (lf 1646788)) (node (lf 8389615675) (lf 120956211888148) (lf 8389615675) (lf 8389615675)) (lf 864786790463569966))) (node (node (node (lf 13624254603) (lf 927820693310373904) (lf 13624254603) (lf 13624254603)) (node (lf 1974465) (lf 8265069188806141919290) (lf 1974465) (lf 1974465)) (node (lf 9224371956933029675162) (lf 134155384815704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326217) (lf 1098979471933505592) (lf 3326217) (lf 3326217))) (node (node (lf 1220741) (lf 900815593186639896) (lf 1220741) (lf 1220741)) (node (lf 66524279136281) (lf 9150593984532266614870) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 747678911399510036) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 103914654638221) (lf 7084387479601361141788) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 107764958527508) (lf 516155) (lf 516155)) (node (lf 16712114419) (lf 14765097048) (lf 16712114419) (lf 16712114419)) (lf 864780748316999696)) (node (node (lf 1315106069726666786) (lf 138551887888428) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1071978770998018190) (lf 122608701341752) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 14020102025499227619388) (lf 828752497295687716) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 981886984287633466)))) (node (node (node (node (lf 1138821) (lf 131954818703472) (lf 1138821) (lf 1138821)) (node (lf 1515685) (lf 9298023799943902789678) (lf 1515685) (lf 1515685)) (node (lf 14430134419) (lf 13557596255) (lf 14430134419) (lf 14430134419)) (node (lf 2105567) (lf 846767995316830246) (lf 2105567) (lf 2105567))) (node (node (lf 9731956871) (lf 927851484065415184) (lf 9731956871) (lf 9731956871)) (node (lf 12416606357) (lf 9298086860234290741312) (lf 12416606357) (lf 12416606357)) (node (lf 1827035) (lf 828743699054886920) (lf 1827035) (lf 1827035)) (node (lf 3195173) (lf 115462277759058) (lf 3195173) (lf 3195173))) (node (node (lf 31337759285257) (lf 9298023787849274884120) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 122606686879752) (lf 1531963) (lf 1531963)) (node (lf 1024113) (lf 765703205513674790) (lf 1024113) (lf 1024113)) (lf 3408225)) (node (node (lf 1564833) (lf 8265069172313467502620) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 1004411579561197604) (lf 680003) (lf 680003)) (node (lf 16577880279) (lf 6789167512429386874900) (lf 16577880279) (lf 16577880279)) (lf 1116982327987077144))) (node (node (node (lf 10000375941) (lf 1135026963804553306) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898341) (lf 9298023804341949300790) (lf 33538124898341) (lf 33538124898341)) (node (lf 1098999269451923604) (lf 122609104109638) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8658067521) (lf 846774592386596914) (lf 8658067521) (lf 8658067521))) (node (node (lf 1812111379) (lf 8265123208911926280208) (lf 1812111379) (lf 1812111379)) (node (lf 16443220117) (lf 1135020369217814606) (lf 16443220117) (lf 16443220117)) (node (lf 1925349) (lf 828760191729549320) (lf 1925349) (lf 1925349)) (lf 3440943)) (node (node (lf 6107144219) (lf 9150548914451132366872) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 6980100104) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911023) (lf 1098971776962953258) (lf 16040911023) (lf 16040911023)) (lf 3178869)) (node (node (lf 2214797329) (lf 1080959575597105196) (lf 2214797329) (lf 2214797329)) (node (lf 118210990497927) (lf 107764958674982) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905775554745) (lf 909830488754454548) (lf 136905775554745) (lf 136905775554745)) (lf 105557613084716))) (node (node (node (lf 13356032135) (lf 9150269686876188377104) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 9298276005921082507318) (lf 11745419407) (lf 11745419407)) (node (lf 66526963769369) (lf 115455096979538) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248821441) (lf 111063829250104) (lf 17248821441) (lf 17248821441))) (node (node (lf 1243006692703223812) (lf 819738698689380376) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407757334) (lf 8265123242996786741326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 958565) (lf 13154058248) (lf 958565) (lf 958565)) (lf 3359035)) (node (node (lf 33537051025429) (lf 963856087935975452) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953559227) (lf 14966423640) (lf 12953559227) (lf 12953559227)) (node (lf 16443662515) (lf 120958896668732) (lf 16443662515) (lf 16443662515)) (lf 3408255)) (node (node (lf 8265006124671490523280) (lf 927847081589604396) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129207314768011) (lf 105014769680426) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980599019) (lf 1098959680724336660) (lf 16980599019) (lf 16980599019)) (lf 963865988708352046))) (node (node (node (lf 13624500363) (lf 1134986279256424464) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 9298167921729048674362) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103322218715) (lf 134153237332072) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178773) (lf 107764756840508) (lf 3178773) (lf 3178773))) (node (node (lf 3691175943) (lf 900819991233216536) (lf 3691175943) (lf 3691175943)) (node (lf 1405189058262908952) (lf 8855446081551400173658) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 15503777959) (lf 846758103201841172) (lf 15503777959) (lf 15503777959)) (lf 3293521)) (node (node (lf 121508719730829) (lf 8855274910680699322396) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 1004418175557320724) (lf 1564859) (lf 1564859)) (node (lf 16980582645) (lf 134155183685748) (lf 16980582645) (lf 16980582645)) (lf 963859940119330832)) (node (node (lf 1351813) (lf 1117005965339246636) (lf 1351813) (lf 1351813)) (node (lf 647185) (lf 122607895248952) (lf 647185) (lf 647185)) (node (lf 1153060609606975708) (lf 846766895805202468) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1135009371618508858)))) (node (node (node (node (lf 1138823) (lf 981897979403911246) (lf 1138823) (lf 1138823)) (node (lf 32438613270539) (lf 1135017068938100782) (lf 32438613270539) (lf 32438613270539)) (node (lf 14832787653) (lf 13154058303) (lf 14832787653) (lf 14832787653)) (node (lf 2056415) (lf 6936777505910978658346) (lf 2056415) (lf 2056415))) (node (node (lf 13892706443) (lf 1117002668415320080) (lf 13892706443) (lf 13892706443)) (node (lf 16443220147) (lf 8855419045659984740416) (lf 16443220147) (lf 16443220147)) (node (lf 12987084341976450662432) (lf 765702099425329160) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326245) (lf 120960372637778) (lf 3326245) (lf 3326245))) (node (node (lf 84628054252200188107210772) (lf 1008916277895102488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 105015708942344) (lf 67623924949035) (lf 67623924949035)) (node (lf 13429788193594113032236) (lf 107763280740390) (lf 13429788193594113032236) (lf 13429788193594113032236)) (lf 3539297)) (node (node (lf 1564827) (lf 8265105201110486532124) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 122606553071652) (lf 1728707) (lf 1728707)) (node (lf 16577650871) (lf 6789203541226405904404) (lf 16577650871) (lf 16577650871)) (lf 864780749122306076))) (node (node (node (lf 13221798021) (lf 1135030262339436640) (lf 13221798021) (lf 13221798021)) (node (lf 1351112876580225060) (lf 1117002670965456950) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 103367511432038939215052822) (lf 122610312069190) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8657969249) (lf 120958225154098) (lf 8657969249) (lf 8657969249))) (node (node (lf 5570453523) (lf 9150666003643397701648) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675520901268) (lf 1008926176720978010) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1925351) (lf 97863514603528) (lf 1925351) (lf 1925351)) (lf 3227955)) (node (node (lf 85232590957988797898440714) (lf 9298140881439586730008) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227823600260169882) (lf 81373256474644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 925807) (lf 97865930833970) (lf 925807) (lf 925807)) (lf 3252619)) (node (node (lf 6509830161) (lf 1008906378532012076) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 945860936248999974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153058410315284664) (lf 846758100785922068) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 117658683621420))) (node (node (node (lf 1188963496369373188) (lf 7084252365015470014480) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384971407) (lf 8855301948771138011194) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694811) (lf 1098993765584724050) (lf 67626072694811) (lf 67626072694811)) (node (lf 3219847) (lf 1098986073566904376) (lf 3219847) (lf 3219847))) (node (node (lf 10537312403) (lf 927825091356885016) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 8855446074954330406990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369543845) (lf 13556711432) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 1279055281468424212) (lf 1116978477548273692) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 16980091067) (lf 14966423656) (lf 16980091067) (lf 16980091067)) (node (lf 16309182643) (lf 13154484312) (lf 16309182643) (lf 16309182643)) (lf 89619861889040)) (node (node (lf 352291) (lf 1116998268757737516) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 891817741525762098) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315707) (lf 6789167521225479897124) (lf 16846315707) (lf 16846315707)) (lf 864791194952532022))) (node (node (node (lf 702640716170477700) (lf 7084369458605781860368) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 927851487286640704) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103053766813) (lf 93467883945992) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424537) (lf 120958896242748) (lf 3424537) (lf 3424537))) (node (node (lf 12282175639) (lf 9297978751853001097240) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 9298240000213807661152) (lf 12416639129) (lf 12416639129)) (node (lf 1621361843598311524) (lf 1098959682335047700) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3342675)) (node (node (lf 8117414157133615939724) (lf 7600923335263932383260) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806208975238779568160) (lf 105013293416468) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2040053) (lf 6789140490831622602772) (lf 2040053) (lf 2040053)) (lf 1134996725959720976)) (node (node (lf 30239724199943) (lf 1117010363385823276) (lf 30239724199943) (lf 30239724199943)) (node (lf 925793) (lf 1099000916973879352) (lf 925793) (lf 925793)) (node (lf 1139548161054572732) (lf 107763146096676) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1008913531800387648))))) (node (node (node (node (node (lf 90117) (lf 1135014321366990912) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 1135030259721961516) (lf 15503581351) (lf 15503581351)) (node (lf 1728595) (lf 120959098388540) (lf 1728595) (lf 1728595)) (node (lf 1007727) (lf 1098968476817358884) (lf 1007727) (lf 1007727))) (node (node (lf 85771571798148) (lf 8855274904083629555728) (lf 85771571798148) (lf 85771571798148)) (node (lf 12550824083) (lf 1117002671636545600) (lf 12550824083) (lf 12550824083)) (node (lf 1135030266232520860) (lf 115458116829192) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490077) (lf 111063963566150) (lf 3490077) (lf 3490077))) (node (node (lf 14429642887) (lf 9297996766251510611992) (lf 14429642887) (lf 14429642887)) (node (lf 1581241) (lf 12818571352) (lf 1581241) (lf 1581241)) (node (lf 16040943819) (lf 846766899294863396) (lf 16040943819) (lf 16040943819)) (lf 3211609)) (node (node (lf 221207) (lf 927851484870721564) (lf 221207) (lf 221207)) (node (lf 12953559225) (lf 1004393987374891044) (lf 12953559225) (lf 12953559225)) (node (lf 8121147479) (lf 9002749779680795328532) (lf 8121147479) (lf 8121147479)) (lf 927831143637172248))) (node (node (node (lf 1335435) (lf 1117005970372755534) (lf 1335435) (lf 1335435)) (node (lf 129204361715851) (lf 8264979114614571089974) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482309) (lf 14765555807) (lf 16443482309) (lf 16443482309)) (node (lf 1958111) (lf 882808892466626602) (lf 1958111) (lf 1958111))) (node (node (lf 1187857) (lf 8855364976076177129488) (lf 1187857) (lf 1187857)) (node (lf 12685090965) (lf 9298167925027583557696) (lf 12685090965) (lf 12685090965)) (node (lf 140752589668512) (lf 90166933094408) (lf 140752589668512) (lf 140752589668512)) (lf 3162411)) (node (node (lf 87971199107220) (lf 8043708241229526974488) (lf 87971199107220) (lf 87971199107220)) (node (lf 103916399648939) (lf 122608834625544) (lf 103916399648939) (lf 103916399648939)) (node (lf 7449731119) (lf 801734201555959850) (lf 7449731119) (lf 7449731119)) (lf 3211625)) (node (node (lf 1564815) (lf 9298167905236374257692) (lf 1564815) (lf 1564815)) (node (lf 12027664488512300269574) (lf 860280998456541222) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528306077785) (lf 7305739396888977145876) (lf 66528306077785) (lf 66528306077785)) (lf 1116982328255512604))) (node (node (node (lf 2617319431) (lf 6715299469142098378768) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 8855401025763917086774) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 999917328870719638) (lf 13556768856) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050849) (lf 882808893406150712) (lf 17249050849) (lf 17249050849))) (node (node (lf 14161207443) (lf 6862891440528599253016) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 1135030264822464608) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925283) (lf 101160975794184) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 12550627475) (lf 9298239960631389061144) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 13154902156) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990771) (lf 945857086213472312) (lf 1990771) (lf 1990771)) (lf 3539321)) (node (node (lf 15100813469) (lf 109963645501484) (lf 15100813469) (lf 15100813469)) (node (lf 13490503876) (lf 122610311807014) (lf 13490503876) (lf 13490503876)) (node (lf 8389615731) (lf 9002902902068126203924) (lf 8389615731) (lf 8389615731)) (lf 136350381572140))) (node (node (node (lf 9597722763) (lf 837748699420786704) (lf 9597722763) (lf 9597722763)) (node (lf 12953444497) (lf 1080973874214862906) (lf 12953444497) (lf 12953444497)) (node (lf 138003407855819) (lf 6980100184) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 945857082723811384) (lf 3211529) (lf 3211529))) (node (node (lf 1253525) (lf 1116976278525018136) (lf 1253525) (lf 1253525)) (node (lf 1515577) (lf 8855419057754612645974) (lf 1515577) (lf 1515577)) (node (lf 7047274567) (lf 134148203937800) (lf 7047274567) (lf 7047274567)) (lf 3473729)) (node (node (lf 121506572230797) (lf 8855256896282189807644) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 1004400583371014164) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1675405039932162148) (lf 14765605004) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 783715955024183312)) (node (node (lf 1466531) (lf 123158724870188) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 105015306682418) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2072701) (lf 801730899531415588) (lf 2072701) (lf 2072701)) (lf 109964250529850)))) (node (node (node (node (lf 155655) (lf 131954818023459) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 900825490267832366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668770955282) (lf 108864806051910) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2105595) (lf 9002812839971183280166) (lf 2105595) (lf 2105595))) (node (node (lf 3154239495) (lf 8265006115321614434320) (lf 3154239495) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 8265069192104676802624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 134149814779912) (lf 778327) (lf 778327)) (node (lf 3473695) (lf 115461874974802) (lf 3473695) (lf 3473695))) (node (node (lf 13745439023113) (lf 8265006119719660945432) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 105014366601224) (lf 2039993) (lf 2039993)) (node (lf 15772246187) (lf 120957286055972) (lf 15772246187) (lf 15772246187)) (lf 3490139)) (node (node (lf 1319067) (lf 1135017067730141212) (lf 1319067) (lf 1319067)) (node (lf 17248559289) (lf 107764958658596) (lf 17248559289) (lf 17248559289)) (node (lf 16712130791) (lf 990883187419037716) (lf 16712130791) (lf 16712130791)) (lf 1008895936929988632))) (node (node (node (lf 1409359877) (lf 1080981569252753494) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 7600923349557583544374) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134155184259268) (lf 134153573490804) (lf 134155184259268) (lf 134155184259268)) (node (lf 8658067577) (lf 120957688283178) (lf 8658067577) (lf 8658067577))) (node (node (lf 87970662170764) (lf 8855401004873196158992) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443187349) (lf 1008919579651211342) (lf 16443187349) (lf 16443187349)) (node (lf 942183) (lf 828755793682972680) (lf 942183) (lf 942183)) (lf 3457325)) (node (node (lf 101165808427156) (lf 9298086838244058185752) (lf 101165808427156) (lf 101165808427156)) (node (lf 138001394393259) (lf 6376062984) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040943823) (lf 111062084059178) (lf 16040943823) (lf 16040943823)) (lf 3244397)) (node (node (lf 2214830097) (lf 819750793317302316) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 860288695038050342) (lf 127007486189767) (lf 127007486189767)) (node (lf 113643749955258445950943288) (lf 828743702276407316) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 102265520603180))) (node (node (node (lf 13355835527) (lf 7895891089861657165840) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 9298167919530025418806) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 13556842591) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018049) (lf 990895284463042616) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 8855139800492854706200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 8265105228598277226574) (lf 30239992635415) (lf 30239992635415)) (node (lf 860261) (lf 120958896013320) (lf 860261) (lf 860261)) (lf 3277113)) (node (node (lf 14698373275) (lf 864776894657429532) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 115458116935762) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577896691) (lf 1098979473544347704) (lf 16577896691) (lf 16577896691)) (lf 3416479)) (node (node (lf 12953329809) (lf 1116994970222805036) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 801734198536060970) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266907) (lf 81370840498196) (lf 8255266907) (lf 8255266907)) (lf 109962841055278))) (node (node (node (lf 11476787339) (lf 1008885487811002384) (lf 11476787339) (lf 11476787339)) (node (lf 1974417) (lf 8265123232001670463546) (lf 1974417) (lf 1974417)) (node (lf 9224371956933029609626) (lf 14764802143) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375377) (lf 120958627938360) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 8855220865286147522584) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 9298167937122211463254) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911015) (lf 765693309909024788) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 103914386137229) (lf 900822190524940316) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 122608701046804) (lf 516151) (lf 516151)) (node (lf 16980549875) (lf 9396093016) (lf 16980549875) (lf 16980549875)) (lf 878307490117713936)) (node (node (lf 10773348923200854310916) (lf 981897974504865836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8781650092016033906830) (lf 1004411580903374904) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139105067049149) (lf 828752498369429540) (lf 139105067049149) (lf 139105067049149)) (lf 1008908582051905594)))) (node (node (node (node (lf 1204357) (lf 136352864600099) (lf 1204357) (lf 1204357)) (node (lf 12349391012) (lf 927851486078681134) (lf 12349391012) (lf 12349391012)) (node (lf 16309248211) (lf 115461875818578) (lf 16309248211) (lf 16309248211)) (node (lf 2105535) (lf 107763280314406) (lf 2105535) (lf 2105535))) (node (node (lf 11745239183) (lf 981894679593959440) (lf 11745239183) (lf 11745239183)) (node (lf 16443187379) (lf 8043744292016778559552) (lf 16443187379) (lf 16443187379)) (node (lf 1827031) (lf 846758097832804360) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 13556842584) (lf 3227941) (lf 3227941))) (node (node (lf 48929945329673) (lf 927851484602286104) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064487979) (lf 105014769303560) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389533741) (lf 801732002532704294) (lf 8389533741) (lf 8389533741)) (lf 3440993)) (node (node (lf 1826977) (lf 8855364982673246896156) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 111061681037348) (lf 1614019) (lf 1614019)) (node (lf 16577880247) (lf 6936741465019331723284) (lf 16577880247) (lf 16577880247)) (lf 1134996726496591896))) (node (node (node (lf 11074117765) (lf 1080987066810892384) (lf 11074117765) (lf 11074117765)) (node (lf 3020251173) (lf 927851486615552054) (lf 3020251173) (lf 3020251173)) (node (lf 134155184144532) (lf 1004418178912763974) (lf 134155184144532) (lf 134155184144532)) (node (lf 8658034801) (lf 9002857882564526833714) (lf 8658034801) (lf 8658034801))) (node (node (lf 3422724115) (lf 8855446040869469945872) (lf 3422724115) (lf 3422724115)) (node (lf 16443023509) (lf 1008923977697722454) (lf 16443023509) (lf 16443023509)) (node (lf 1990885) (lf 846774590507466760) (lf 1990885) (lf 1990885)) (lf 3457327)) (node (node (lf 3959644179) (lf 9298122867041077215256) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029098) (lf 134153237331976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040714415) (lf 828760197366743090) (lf 16040714415) (lf 16040714415)) (lf 3277173)) (node (node (lf 4362346521) (lf 837769590141796396) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 122608701194278) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303956283577) (lf 7748479269057321205780) (lf 141303956283577) (lf 141303956283577)) (lf 13423108140))) (node (node (node (lf 891803995751956615) (lf 9297843639466133225488) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16040452263) (lf 900825491073138746) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956297302) (lf 120960372695122) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9482761497348356702400) (lf 107764488273976) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1243008891726479364) (lf 837753097467297816) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93696104730988573316399126) (lf 8855419053356566134862) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 827429) (lf 13154189320) (lf 827429) (lf 827429)) (lf 3391803)) (node (node (lf 10478020867438799962132) (lf 981870486713892892) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115557187741) (lf 14765097055) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577880275) (lf 103363489103932) (lf 16577880275) (lf 16577880275)) (lf 3441023)) (node (node (lf 1335331) (lf 963875879145439276) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212802) (lf 1098983323848310826) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980599003) (lf 6272640672762163413028) (lf 16980599003) (lf 16980599003)) (lf 1008901984982138926))) (node (node (node (lf 7453250302387237781643) (lf 7600842263873569800208) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 9150666026733141884986) (lf 63225878437907) (lf 63225878437907)) (node (lf 123709890977949) (lf 81373255860232) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195157) (lf 111063291592764) (lf 3195157) (lf 3195157))) (node (node (lf 5838921751) (lf 7600878297068635340824) (lf 5838921751) (lf 5838921751)) (node (lf 1405189058732695576) (lf 9150666044325327929434) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1108016365720617126) (lf 107762072780820) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162451)) (node (node (lf 6936696433977169445004) (lf 9150422815860589019164) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 105013293285396) (lf 1564855) (lf 1564855)) (node (lf 16980582645) (lf 134149814780008) (lf 16980582645) (lf 16980582645)) (lf 981874338628845584)) (node (node (lf 1876133) (lf 1135020364117164076) (lf 1876133) (lf 1876133)) (node (lf 7584096335) (lf 122610311954488) (lf 7584096335) (lf 7584096335)) (node (lf 1153060609606975676) (lf 990895283120865316) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 927847087293972544)))) (node (node (node (node (lf 1204359) (lf 1008919577168183374) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 8265069182209072152622) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443482323) (lf 13154902104) (lf 16443482323) (lf 16443482323)) (node (lf 2056383) (lf 9002812842170206535722) (lf 2056383) (lf 2056383))) (node (node (lf 11745222791) (lf 1135017066924834832) (lf 11745222791) (lf 11745222791)) (node (lf 12013838485) (lf 9150566950839874437184) (lf 12013838485) (lf 12013838485)) (node (lf 140752589668572) (lf 828752495148040200) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 14764802136) (lf 3162407) (lf 3162407))) (node (node (lf 84628054252200188107210760) (lf 1080973871933161496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94902964506261946789871642) (lf 122607894986760) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1957999) (lf 945847190608822310) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 1826971) (lf 8855401011470265925660) (lf 1826971) (lf 1826971)) (node (lf 15369576645) (lf 120957285687332) (lf 15369576645) (lf 15369576645)) (node (lf 9150697582724241866934) (lf 801722104512135188) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878307490923020316))) (node (node (node (lf 882795696851353733) (lf 1117024659922944112) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1433647) (lf 1135017069474971702) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 108864469794886) (lf 135804116164807) (lf 135804116164807)) (node (lf 8657969217) (lf 1098976173398622258) (lf 8657969217) (lf 8657969217))) (node (node (lf 10134659219) (lf 9298239956233342550032) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476094877844) (lf 1080983770759037018) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1990887) (lf 1098976173398310920) (lf 1990887) (lf 1990887)) (lf 3277107)) (node (node (lf 10537361555) (lf 8855446045267516456984) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 122605479755796) (lf 1548349) (lf 1548349)) (node (lf 925801) (lf 1098976175009464370) (lf 925801) (lf 925801)) (lf 3375481)) (node (node (lf 6510092321) (lf 1080963973643681836) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 1004418176765280294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905708437688) (lf 9002857866071852417044) (lf 136905708437688) (lf 136905708437688)) (lf 119857706909740))) (node (node (node (lf 1188963496839159814) (lf 8855139796094808195088) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 8781505959233624260750) (lf 9150449853951027707962) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696389844703002650) (lf 1099000918718709842) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3285391) (lf 891813887195267128) (lf 3285391) (lf 3285391))) (node (node (lf 1220755) (lf 963853888912719896) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 9150593980134220103758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134155788124324) (lf 14765604872) (lf 134155788124324) (lf 134155788124324)) (lf 3350935)) (node (node (lf 1279055281669775380) (lf 1134992876326191132) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 12953559197) (lf 860277698713649172) (lf 12953559197) (lf 12953559197)) (node (lf 9224480056519836713138) (lf 14765555852) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138549404860483)) (node (node (lf 417827) (lf 1135012667535654956) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 1004411580500721714) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250203) (lf 6936741473815424745508) (lf 16846250203) (lf 16846250203)) (lf 109964250497078))) (node (node (node (lf 702640716170477700) (lf 8855256889685120040976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357025861650) (lf 963880284305670208) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980386013) (lf 97865930522632) (lf 16980386013) (lf 16980386013)) (node (lf 3490073) (lf 103361073053756) (lf 3490073) (lf 3490073))) (node (node (lf 14429659287) (lf 7084387477402337886232) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 9298276029010826690656) (lf 16711622839) (lf 16711622839)) (node (lf 1621361844068098150) (lf 747687707492532260) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3359063)) (node (node (lf 8117414155484147122316) (lf 8265006121918684200988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664705601592) (lf 81370840555540) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980549861) (lf 6936714443421567451156) (lf 16980549861) (lf 16980549861)) (lf 89620398571544)) (node (node (lf 10847144907794593103878) (lf 1135024762163740716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 794641) (lf 107764958855228) (lf 794641) (lf 794641)) (node (lf 1153060609204125884) (lf 1098986072224727076) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 1080969474624847936))))) (node (node (node (node (node (lf 155653) (lf 117661167542358) (lf 155653) (lf 155653)) (node (lf 12282290311) (lf 1117024657037197356) (lf 12282290311) (lf 12282290311)) (node (lf 12470512453668972421186) (lf 120958896300092) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 974943) (lf 6567806593440074252326) (lf 974943) (lf 974943))) (node (node (lf 3154255887) (lf 9297996761853464100880) (lf 3154255887) (lf 3154255887)) (node (lf 16308986035) (lf 1135017070146060352) (lf 16308986035) (lf 16308986035)) (node (lf 1826911) (lf 9395961864) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 108864805208134) (lf 3522845) (lf 3522845))) (node (node (lf 14429905047) (lf 900825488791437336) (lf 14429905047) (lf 14429905047)) (node (lf 12953526425) (lf 9396019208) (lf 12953526425) (lf 12953526425)) (node (lf 16040943787) (lf 107763146522660) (lf 16040943787) (lf 16040943787)) (lf 3277145)) (node (node (lf 221199) (lf 981894680399265820) (lf 221199) (lf 221199)) (node (lf 12953559201) (lf 860285396368900132) (lf 12953559201) (lf 12953559201)) (node (lf 8121147447) (lf 6789149498030877360148) (lf 8121147447) (lf 8121147447)) (lf 927848735823216664))) (node (node (node (lf 1597579) (lf 1135020366734786638) (lf 1597579) (lf 1597579)) (node (lf 129205167022219) (lf 8855274924974350483510) (lf 129205167022219) (lf 129205167022219)) (node (lf 14832672917) (lf 14967079108) (lf 14832672917) (lf 14832672917)) (node (lf 1958079) (lf 846770194340085802) (lf 1958079) (lf 1958079))) (node (node (lf 1224996691971784712) (lf 9150512881256066826256) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16443220153) (lf 9150666030031676768320) (lf 16443220153) (lf 16443220153)) (node (lf 843877) (lf 1098968476816801800) (lf 843877) (lf 843877)) (lf 3244331)) (node (node (lf 828750302635278484) (lf 8265069170114444247064) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399648923) (lf 13556768776) (lf 103916399648923) (lf 103916399648923)) (node (lf 16175194347) (lf 828755799320231978) (lf 16175194347) (lf 16175194347)) (lf 3260777)) (node (node (lf 1826959) (lf 9150666010240467468316) (lf 1826959) (lf 1826959)) (node (lf 12027736546106338197510) (lf 765703202493775910) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528306077753) (lf 909828289731166228) (lf 66528306077753) (lf 66528306077753)) (lf 1134996726765027356))) (node (node (node (lf 4764803079) (lf 7084234350616960499728) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 9298140897932261146678) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951382) (lf 14966931544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050817) (lf 7305757431078695960632) (lf 17249050817) (lf 17249050817))) (node (node (lf 12013756563) (lf 7084252369413516525592) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796951) (lf 1117024662405972080) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990819) (lf 107764756480008) (lf 1990819) (lf 1990819)) (lf 3522871)) (node (node (lf 14698111123) (lf 9298275989428408090648) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 13154484319) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852679251) (lf 101164465717304) (lf 7852679251) (lf 7852679251)) (lf 3187075)) (node (node (lf 10805780625) (lf 927843783054671916) (lf 10805780625) (lf 10805780625)) (node (lf 13490503876) (lf 105014501376038) (lf 13490503876) (lf 13490503876)) (node (lf 8389615723) (lf 111060607369236) (lf 8389615723) (lf 8389615723)) (lf 136352529055788))) (node (node (node (lf 10403029131) (lf 864770297587662864) (lf 10403029131) (lf 10403029131)) (node (lf 16174669969) (lf 1117002671233892410) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029675210) (lf 134153237332056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 120958627807288) (lf 3260681) (lf 3260681))) (node (node (lf 10537312389) (lf 1134990677302935576) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558553) (lf 9298140915524447191126) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274535) (lf 134148204068872) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 88521223348365) (lf 9150404801462079504412) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 860288693830090772) (lf 1564735) (lf 1564735)) (node (lf 1675407238955417700) (lf 13557137512) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 819744752043212816)) (node (node (lf 1351717) (lf 131954818023468) (lf 1351717) (lf 1351717)) (node (lf 999912930287337614) (lf 1098983324385181746) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615733) (lf 9002812838871671652388) (lf 8389615733) (lf 8389615733)) (lf 927843788759089210)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954818441328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368229) (lf 8265006131814288850990) (lf 1368229) (lf 1368229)) (node (lf 14698602707) (lf 122608835657798) (lf 14698602707) (lf 14698602707)) (node (lf 2105591) (lf 828753596807315494) (lf 2105591) (lf 2105591))) (node (node (lf 5301985295) (lf 9150449830861283524624) (lf 5301985295) (lf 5301985295)) (node (lf 12685090995) (lf 8855365002464456196160) (lf 12685090995) (lf 12685090995)) (node (lf 778319) (lf 738671705165299720) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 13154189400) (lf 3490079) (lf 3490079))) (node (node (lf 18143619751945) (lf 8855301930079440338968) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 122606552645640) (lf 12953526425) (lf 12953526425)) (node (lf 1126030764498567338) (lf 90169349570596) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3318163)) (node (node (lf 1319063) (lf 7896134290838605381660) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 122608701177892) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712130775) (lf 747678908983590932) (lf 16712130775) (lf 16712130775)) (lf 1008913529116033048))) (node (node (node (lf 2483101701) (lf 1117010366271782998) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578863022218) (lf 8265006136212335362102) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134155184259220) (lf 134153572876383) (lf 134155184259220) (lf 134155184259220)) (node (lf 8658067569) (lf 828760193877082162) (lf 8658067569) (lf 8658067569))) (node (node (lf 1204243) (lf 9150548910053085855760) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 1080977173689270350) (lf 12684927125) (lf 12684927125)) (node (lf 106994141370981130044981282) (lf 846770192460890120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)) (node (node (lf 1269787) (lf 8265105198911463276568) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 14965997576) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040943791) (lf 93467884322858) (lf 16040943791) (lf 16040943791)) (lf 3285391)) (node (node (lf 4362346525) (lf 837765192095219756) (lf 4362346525) (lf 4362346525)) (node (lf 113812943986823) (lf 1004403883113906214) (lf 113812943986823) (lf 113812943986823)) (node (lf 113643749955258445950812216) (lf 9002839851673342902292) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 102259078152236))) (node (node (node (lf 11208417415) (lf 8264825971336519286800) (lf 11208417415) (lf 11208417415)) (node (lf 11745452175) (lf 9150666024534118629430) (lf 11745452175) (lf 11745452175)) (node (lf 53332287348761) (lf 14966931560) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248952545) (lf 846777891995222072) (lf 17248952545) (lf 17248952545))) (node (node (lf 1220629) (lf 9150287705672744402968) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 8855401038958056620110) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852597349) (lf 103361072824328) (lf 7852597349) (lf 7852597349)) (lf 3309881)) (node (node (lf 8043618171440365453450) (lf 109961632120860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 12818939992) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846332147) (lf 107764757135420) (lf 16846332147) (lf 16846332147)) (lf 3359103)) (node (node (lf 15100813457) (lf 1135009369000722476) (lf 15100813457) (lf 15100813457)) (node (lf 120410416439435) (lf 828755796300333098) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255135803) (lf 1098959680724205588) (lf 8255135803) (lf 8255135803)) (lf 109964250431534))) (node (node (node (lf 11476885643) (lf 1080943082922672144) (lf 11476885643) (lf 11476885643)) (node (lf 131954281660560) (lf 8855446063959214129210) (lf 131954281660560) (lf 131954281660560)) (node (lf 9224371956382669815962) (lf 134155183489119) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457297) (lf 1098999267706437688) (lf 3457297) (lf 3457297))) (node (node (lf 3691192343) (lf 9150368770466037219352) (lf 3691192343) (lf 3691192343)) (node (lf 1405158271937331224) (lf 9150666042126304673878) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16577781959) (lf 801722106928054292) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 121506572181645) (lf 7600896313666168111132) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 1004411578487455764) (lf 516143) (lf 516143)) (node (lf 16980549875) (lf 134149814779992) (lf 16980549875) (lf 16980549875)) (lf 109964250185744)) (node (node (lf 1315106069256880132) (lf 1008919572671741996) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 794703) (lf 1004418177973239864) (lf 794703) (lf 794703)) (node (lf 141304224522429) (lf 9002839860469435924516) (lf 141304224522429) (lf 141304224522429)) (lf 1080966176089964602)))) (node (node (node (node (lf 1335429) (lf 136352865214584) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1080973873409556526) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 115461875032146) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 1098986072358944806) (lf 2056439) (lf 2056439))) (node (node (lf 13892722831) (lf 1008916277358231568) (lf 13892722831) (lf 13892722831)) (node (lf 12685041829) (lf 8855401031261475225664) (lf 12685041829) (lf 12685041829)) (node (lf 1827023) (lf 107762071797768) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 14765604968) (lf 3260709) (lf 3260709))) (node (node (lf 48932092846101) (lf 963880281621315608) (lf 48932092846101) (lf 48932092846101)) (node (lf 67624059232299) (lf 105015306240008) (lf 67624059232299) (lf 67624059232299)) (node (lf 925741) (lf 828753600296976422) (lf 925741) (lf 925741)) (lf 3490145)) (node (node (lf 1269911) (lf 9150512887853136592924) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 1004418176631062564) (lf 1630403) (lf 1630403)) (node (lf 16577781975) (lf 765693306419363860) (lf 16577781975) (lf 16577781975)) (lf 89620667007004))) (node (node (node (lf 13221601413) (lf 1117015863829921888) (lf 13221601413) (lf 13221601413)) (node (lf 4094009387) (lf 1008916279908368438) (lf 4094009387) (lf 4094009387)) (node (lf 48934106587207) (lf 108864469663814) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658034785) (lf 107764085751858) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570207763) (lf 9150593946049359642640) (lf 5570207763) (lf 5570207763)) (node (lf 846777896962130068) (lf 1080981571735781462) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1876163) (lf 107764085309448) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 3959644171) (lf 8855419023669752184856) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150620029082) (lf 134148203995144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8855513644349823500462) (lf 846774595876257842) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309941)) (node (node (lf 6509830169) (lf 864791188308672556) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 111063493558310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140754200477940) (lf 846758099712180244) (lf 140754200477940) (lf 140754200477940)) (lf 13423370284))) (node (node (node (lf 9739988966106397196292) (lf 702640709660016656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218744414351) (lf 7600923351756606799930) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549291054346977304) (lf 115461539561554) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3162371) (lf 120959433900088) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657363) (lf 864774695634173976) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 9150566958536455831630) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852564517) (lf 134153572876296) (lf 7852564517) (lf 7852564517)) (lf 3440955)) (node (node (lf 10478020867438799962132) (lf 1008892084880769052) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139101174472891) (lf 14967079052) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577880243) (lf 1098981672567603260) (lf 16577880243) (lf 16577880243)) (lf 3506559)) (node (node (lf 303139) (lf 1008911876090232876) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 107764958773298) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980598971) (lf 6936723459416915230756) (lf 16980598971) (lf 16980598971)) (lf 1080959579020197934))) (node (node (node (lf 86321394720907) (lf 8264925050528321617936) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289668611578869858322) (lf 9298239979323086733370) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16980353243) (lf 90169349013512) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 111063291723836) (lf 3277077) (lf 3277077))) (node (node (lf 10268893331) (lf 8264961083723387158552) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 9298276025712291807322) (lf 12953526455) (lf 12953526455)) (node (lf 13282196226605860044900) (lf 81373256417300) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195219)) (node (node (lf 8117288054694580748428) (lf 9297996768450533867548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 122605479329812) (lf 1564847) (lf 1564847)) (node (lf 16712114405) (lf 6125057704176870785044) (lf 16712114405) (lf 16712114405)) (lf 1008895936393117712)) (node (node (lf 15369281669) (lf 1008923970718318636) (lf 15369281669) (lf 15369281669)) (node (lf 6510206993) (lf 105015709335608) (lf 6510206993) (lf 6510206993)) (node (lf 9445872513900345000124) (lf 846766896878944292) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 927848738507571264)))) (node (node (node (node (lf 1335431) (lf 1008919579315667022) (lf 1335431) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 8855446057362144362542) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832787605) (lf 13154115672) (lf 14832787605) (lf 14832787605)) (node (lf 2023663) (lf 6936804527508742930474) (lf 2023663) (lf 2023663))) (node (node (lf 13892706439) (lf 7896134284241535614992) (lf 13892706439) (lf 13892706439)) (node (lf 16443138213) (lf 9298140903429819285568) (lf 16443138213) (lf 16443138213)) (node (lf 123709958095008) (lf 846766893925957640) (lf 123709958095008) (lf 123709958095008)) (lf 3260711)) (node (node (lf 101715094462613) (lf 1117002668952191000) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665770) (lf 13154902024) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7584210991) (lf 91268861067302) (lf 7584210991) (lf 7584210991)) (lf 3195235)) (node (node (lf 1237135) (lf 8265123215508996046876) (lf 1237135) (lf 1237135)) (node (lf 13490495621) (lf 105014367158308) (lf 13490495621) (lf 13490495621)) (node (lf 2039929) (lf 9002812830075578630164) (lf 2039929) (lf 2039929)) (lf 109964250284060))) (node (node (node (lf 1105927) (lf 1135039058432458864) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 9150512902146787754038) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 1098987173548294214) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657838145) (lf 120958225285170) (lf 8657838145) (lf 8657838145))) (node (node (lf 10403094675) (lf 9298275985030361579536) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675118133396) (lf 1135026966287581274) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1892515) (lf 846777889042399240) (lf 1892515) (lf 1892515)) (lf 3309875)) (node (node (lf 10537361547) (lf 9150593950447406153752) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 105014501670950) (lf 35738222026797) (lf 35738222026797)) (node (lf 1056881) (lf 846777894411141176) (lf 1056881) (lf 1056881)) (lf 3424633)) (node (node (lf 10805813401) (lf 1116992771199516716) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 105014501244966) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140754200477880) (lf 107762072354836) (lf 140754200477880) (lf 140754200477880)) (lf 123156241842220))) (node (node (node (lf 1188963496839159812) (lf 9297861653864642740240) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1581231) (lf 9298023806540972556346) (lf 1581231) (lf 1581231)) (node (lf 1558312547588464666) (lf 14765514840) (lf 1558312547588464666) (lf 1558312547588464666)) (node (lf 3293443) (lf 111063023157304) (lf 3293443) (lf 3293443))) (node (node (lf 86321931657349) (lf 981868287690637336) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 9150666037728258162766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892455) (lf 13556842504) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 86322065875085) (lf 8264925057125391384604) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123837) (lf 1004392886789505044) (lf 16980123837) (lf 16980123837)) (node (lf 2007157) (lf 13154484328) (lf 2007157) (lf 2007157)) (lf 734170311808974864)) (node (node (lf 1351843) (lf 113263120072748) (lf 1351843) (lf 1351843)) (node (lf 131405532717255) (lf 1004418177570586674) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250171) (lf 882798996459175972) (lf 16846250171) (lf 16846250171)) (lf 1080963977066709046))) (node (node (node (lf 79174300680324) (lf 9150404794865009737744) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550856883) (lf 981894682815184960) (lf 12550856883) (lf 12550856883)) (node (lf 15101304989) (lf 101164465455112) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 1098981670956761148) (lf 3162395) (lf 3162395))) (node (node (lf 12282159251) (lf 900822190256504856) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 9298276037806919712880) (lf 12953526455) (lf 12953526455)) (node (lf 1621361844068098148) (lf 765702106002047012) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3424599)) (node (node (lf 8117414157133615890572) (lf 8855301932278463594524) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288241696) (lf 1098959680724262932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980549861) (lf 882795696850501652) (lf 16980549861) (lf 16980549861)) (lf 783715955561054232)) (node (node (lf 10847144912192639614982) (lf 1080983764853276716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 925713) (lf 107764756766780) (lf 925713) (lf 925713)) (node (lf 1056891) (lf 120957285629988) (lf 1056891) (lf 1056891)) (lf 1080971125838446656))))) (node (node (node (node (node (lf 286725) (lf 123158725419104) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 1135039055815114796) (lf 15503646887) (lf 15503646887)) (node (lf 12470404365078690807826) (lf 122610311987260) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 909407) (lf 6789167522324991524902) (lf 909407) (lf 909407))) (node (node (lf 5301739535) (lf 900825488254566416) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 7896134310629814681664) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 14765096968) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 115462278512722) (lf 3359007) (lf 3359007))) (node (node (lf 7896026202252887867526) (lf 7600923333064909127704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 105013292728328) (lf 16711688377) (lf 16711688377)) (node (lf 16846250187) (lf 111061681405988) (lf 16846250187) (lf 16846250187)) (lf 3359067)) (node (node (lf 778267) (lf 1008916278163537948) (lf 778267) (lf 778267)) (node (lf 17248559293) (lf 1004400584444756004) (lf 17248559293) (lf 17248559293)) (node (lf 7986667575) (lf 6936723450620822208532) (lf 7986667575) (lf 7986667575)) (lf 963859940656201752))) (node (node (node (lf 1597587) (lf 1008923975214694486) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 9150422830154240180278) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443482261) (lf 13154902120) (lf 16443482261) (lf 16443482261)) (node (lf 9445859000902036996286) (lf 846770195413827626) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956877) (lf 8043744265628499492880) (lf 9731956877) (lf 9731956877)) (node (lf 12416491669) (lf 9298239982621621616704) (lf 12416491669) (lf 12416491669)) (node (lf 942181) (lf 846767993437601800) (lf 942181) (lf 942181)) (lf 3375405)) (node (node (lf 101165338640532) (lf 8855364980474223640600) (lf 101165338640532) (lf 101165338640532)) (node (lf 138001394393267) (lf 122609640030216) (lf 138001394393267) (lf 138001394393267)) (node (lf 16175194343) (lf 846770197829746730) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 8191210140627507527822) (lf 9298239962830412316700) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 860285396503117862) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528305946681) (lf 828743701202665492) (lf 66528305946681) (lf 66528305946681)) (lf 95668450738220))) (node (node (node (lf 4765048839) (lf 900803498021683216) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 8855446061760190873654) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 14765604959) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249018097) (lf 909830491170373688) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161240211) (lf 900805697581842456) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508531) (lf 1135039060915486832) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929278100447367282850) (lf 945859281344233480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178809)) (node (node (lf 12550627467) (lf 783712100156801052) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 14966882444) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852679219) (lf 120958628233272) (lf 7852679219) (lf 7852679219)) (lf 3219847)) (node (node (lf 12953329817) (lf 1008908577555300396) (lf 12953329817) (lf 12953329817)) (node (lf 1646790) (lf 1098983323579875366) (lf 1646790) (lf 1646790)) (node (lf 8389615707) (lf 1098989369685868564) (lf 8389615707) (lf 8389615707)) (lf 138549404860460))) (node (node (node (lf 11476770955) (lf 109960826814480) (lf 11476770955) (lf 11476770955)) (node (lf 1581201) (lf 1135017069743407162) (lf 1581201) (lf 1581201)) (node (lf 8191345281055680184474) (lf 134148203995224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293449) (lf 101162049798200) (lf 3293449) (lf 3293449))) (node (node (lf 1286293) (lf 7084333434206809341976) (lf 1286293) (lf 1286293)) (node (lf 66524816023607) (lf 8855446079352376918102) (lf 66524816023607) (lf 66524816023607)) (node (lf 6912794663) (lf 738671712144752660) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 121506840682645) (lf 9297978754052024352796) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 1004403881905946644) (lf 532543) (lf 532543)) (node (lf 16712114419) (lf 115458117009490) (lf 16712114419) (lf 16712114419)) (lf 837759150552727568)) (node (node (lf 1315075282931302404) (lf 136352864600108) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1071978770998050958) (lf 107764958822456) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389566525) (lf 6936804524210208047140) (lf 8389566525) (lf 8389566525)) (lf 963872585778118714)))) (node (node (node (node (lf 1106053) (lf 131954818023491) (lf 1106053) (lf 1106053)) (node (lf 1515687) (lf 9150449847353957941294) (lf 1515687) (lf 1515687)) (node (lf 16309215443) (lf 13557596351) (lf 16309215443) (lf 16309215443)) (node (lf 2105583) (lf 882808892198191142) (lf 2105583) (lf 2105583))) (node (node (lf 9731956875) (lf 9298023783451228373008) (lf 9731956875) (lf 9731956875)) (node (lf 12416606373) (lf 9150512907644345892928) (lf 12416606373) (lf 12416606373)) (node (lf 1843423) (lf 765693303332175880) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 134153572876376) (lf 3178789) (lf 3178789))) (node (node (lf 31338296188949) (lf 9150449835259330035736) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711688377) (lf 105014500835336) (lf 16711688377) (lf 16711688377)) (node (lf 7584178221) (lf 1098968478428069924) (lf 7584178221) (lf 7584178221)) (lf 3375457)) (node (node (lf 1319055) (lf 8043708243428550230044) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 891817740586237988) (lf 581699) (lf 581699)) (node (lf 16712130743) (lf 9002758786880050085908) (lf 16712130743) (lf 16712130743)) (lf 1080953530968047640))) (node (node (node (lf 2483200005) (lf 1008926174237950042) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 8855301946572114755638) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134154513055892) (lf 134155385471092) (lf 134154513055892) (lf 134154513055892)) (node (lf 8658067553) (lf 9002839868166017318962) (lf 8658067553) (lf 8658067553))) (node (node (lf 1543675923) (lf 9298122862643030704144) (lf 1543675923) (lf 1543675923)) (node (lf 16443220133) (lf 1117005970708299854) (lf 16443220133) (lf 16443220133)) (node (lf 1892581) (lf 93464394285064) (lf 1892581) (lf 1892581)) (lf 3408175)) (node (node (lf 3959660571) (lf 8855401009271242670104) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 12818645000) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911055) (lf 93467884453930) (lf 16040911055) (lf 16040911055)) (lf 3482023)) (node (node (lf 6509830173) (lf 864786790262095916) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 860290894061338662) (lf 127008023060679) (lf 127008023060679)) (node (lf 113643749955258445145505848) (lf 882808890990231572) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 105564055535660))) (node (node (node (lf 13355901063) (lf 8855121781696298680336) (lf 13355901063) (lf 13355901063)) (node (lf 16040452267) (lf 9298239977124063477814) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882073) (lf 115461539430482) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248952513) (lf 9002857885863061717048) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944596496403) (lf 9297861658262689251352) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 9150548944137946316878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258149) (lf 1098981670956531720) (lf 7047258149) (lf 7047258149)) (lf 3326265)) (node (node (lf 1286173) (lf 927827290380140572) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 9396019288) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443662547) (lf 103363488972860) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 15101075617) (lf 109964048203820) (lf 15101075617) (lf 15101075617)) (node (lf 129206509461643) (lf 107764958707754) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980599027) (lf 120956212019220) (lf 16980599027) (lf 16980599027)) (lf 927837191689322542))) (node (node (node (lf 13624369291) (lf 1116971880478507024) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 9150593969139103825978) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 134155385667700) (lf 15101305051) (lf 15101305051)) (node (lf 3490065) (lf 107764756709436) (lf 3490065) (lf 3490065))) (node (node (lf 5838675991) (lf 6863008534118911098904) (lf 5838675991) (lf 5838675991)) (node (lf 1405189058732695606) (lf 9298276023513268551766) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16577781927) (lf 828743704692326420) (lf 16577781927) (lf 16577781927)) (lf 3211601)) (node (node (lf 121508719730837) (lf 8264979100320919928860) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581247) (lf 122609103699988) (lf 1581247) (lf 1581247)) (node (lf 2007283) (lf 14765097064) (lf 2007283) (lf 2007283)) (lf 927831143100301328)) (node (node (lf 10773348923200854310916) (lf 1080977167783411756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 925775) (lf 105015709204536) (lf 925775) (lf 925775)) (node (lf 139104664395965) (lf 882808892063973412) (lf 139104664395965) (lf 139104664395965)) (lf 1116994973108994106)))) (node (node (node (node (lf 1597573) (lf 138551888470140) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 1117002670428586030) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 122609640964178) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056431) (lf 6789203553321033809962) (lf 2056431) (lf 2056431))) (node (node (lf 11745222795) (lf 1080973871396290576) (lf 11745222795) (lf 11745222795)) (node (lf 12685041813) (lf 8265123235300205346880) (lf 12685041813) (lf 12685041813)) (node (lf 1843297) (lf 1098959680723648520) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 134153975529576) (lf 3309861) (lf 3309861))) (node (node (lf 48932092846089) (lf 981894680130830360) (lf 48932092846089) (lf 48932092846089)) (node (lf 32439015923739) (lf 122607492284424) (lf 32439015923739) (lf 32439015923739)) (node (lf 1024045) (lf 846767998806491174) (lf 1024045) (lf 1024045)) (lf 3514795)) (node (node (lf 1269903) (lf 8043744272225569259548) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 105014367027236) (lf 1663171) (lf 1663171)) (node (lf 16577781943) (lf 9002776801278559600660) (lf 16577781943) (lf 16577781943)) (lf 837759151358033948))) (node (node (node (lf 13221666949) (lf 1117015865977405536) (lf 13221666949) (lf 13221666949)) (node (lf 4094009381) (lf 1080973873946427446) (lf 4094009381) (lf 4094009381)) (node (lf 103367511432038939215151126) (lf 122608834773062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658034753) (lf 1098986073164251186) (lf 8658034753) (lf 8658034753))) (node (node (lf 3422740499) (lf 9298167898639304491024) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675520901284) (lf 1117010368754810966) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1876131) (lf 97862440861704) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 6107389979) (lf 9150566928849641881624) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 134155384815624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1974385) (lf 107764086046770) (lf 1974385) (lf 1974385)) (lf 3342709)) (node (node (lf 4362346513) (lf 109963377033260) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 122609103847462) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1153058410315284664) (lf 990895282047123476) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 113260637044780))) (node (node (node (lf 1188959098322862084) (lf 6862891436130552741904) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131403384971431) (lf 8265006138411358617658) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 115455701016658) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 107764488405048) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 109961363685400) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 9298140911126400680014) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443547845) (lf 115462277578760) (lf 16443547845) (lf 16443547845)) (lf 3473723)) (node (node (lf 1279055281669775386) (lf 1080949679992438812) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12685107357) (lf 9396093023) (lf 12685107357) (lf 12685107357)) (node (lf 16846315699) (lf 13557596300) (lf 16846315699) (lf 16846315699)) (lf 3539327)) (node (node (lf 319523) (lf 1080969471201902636) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 122608701292594) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315739) (lf 747687704002871332) (lf 16846315739) (lf 16846315739)) (lf 837769597188259894))) (node (node (node (lf 86321394720901) (lf 8855220860888101011472) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920815357227327522) (lf 9298276008120105762874) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14832853149) (lf 91268860657672) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 945859282820808764) (lf 3293461) (lf 3293461))) (node (node (lf 10268893319) (lf 8855256894083166552088) (lf 10268893319) (lf 10268893319)) (node (lf 1515703) (lf 9150666047623862812768) (lf 1515703) (lf 1515703)) (node (lf 1621357445551800420) (lf 81373256548372) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293523)) (node (node (lf 8117414157133615939732) (lf 900825489059872796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 122610311659540) (lf 1581121) (lf 1581121)) (node (lf 16712114405) (lf 6272631656766815633428) (lf 16712114405) (lf 16712114405)) (lf 1080953530431176720)) (node (node (lf 1368103) (lf 1080981565829988396) (lf 1368103) (lf 1368103)) (node (lf 7583948817) (lf 1098983324787834936) (lf 7583948817) (lf 7583948817)) (node (lf 1153060609606779068) (lf 9002857874867945439268) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 1008911880586788928)))) (node (node (node (node (lf 1597575) (lf 1080977171206242382) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 9150666020136072118318) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443400389) (lf 14966882392) (lf 16443400389) (lf 16443400389)) (node (lf 2023647) (lf 828755795830571050) (lf 2023647) (lf 2023647))) (node (node (lf 13892968591) (lf 8043708236831480463376) (lf 13892968591) (lf 13892968591)) (node (lf 16443138197) (lf 8855446067257749012544) (lf 16443138197) (lf 16443138197)) (node (lf 1153045214564941984) (lf 107763145670664) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309863)) (node (node (lf 101715631349909) (lf 1135017067461705752) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550665754) (lf 14966882312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449960527) (lf 120957420273702) (lf 7449960527) (lf 7449960527)) (lf 3342691)) (node (node (lf 1564823) (lf 8855446047466539712540) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 90166933577764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 70926621122665) (lf 6936804515414115024916) (lf 70926621122665) (lf 70926621122665)) (lf 927831143905607708))) (node (node (node (lf 1006706695) (lf 1135043456478969976) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 9298086854736732602422) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 1099000917913403462) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050873) (lf 1098999267303784498) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013707411) (lf 702645107706527768) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675520786580) (lf 1080987069293920352) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1990891) (lf 107764488011784) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 12550643867) (lf 9298167903037351002136) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 122606687715366) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657969257) (lf 107764488699960) (lf 8657969257) (lf 8657969257)) (lf 3449251)) (node (node (lf 10805813393) (lf 1135007169977434156) (lf 10805813393) (lf 10805813393)) (node (lf 13490503876) (lf 122606687289382) (lf 13490503876) (lf 13490503876)) (node (lf 140754200461496) (lf 107762072485908) (lf 140754200461496) (lf 140754200461496)) (lf 123151745310764))) (node (node (node (lf 1138699) (lf 783705503087034384) (lf 1138699) (lf 1138699)) (node (lf 1433745) (lf 927851486883987514) (lf 1433745) (lf 1433745)) (node (lf 121510733439179) (lf 14764728408) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 111063023288376) (lf 3350935) (lf 3350935))) (node (node (lf 10537345173) (lf 1008889885857513496) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 9298276019115222040654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449944167) (lf 14764670984) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 121506572230805) (lf 7084369465202851627036) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 860278798225293332) (lf 139101174472861) (lf 139101174472861)) (node (lf 68727597867123) (lf 134153573073012) (lf 68727597867123) (lf 68727597867123)) (lf 734172510832263184)) (node (node (lf 1368227) (lf 117661166649388) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 105015306551346) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846119099) (lf 765702102512386084) (lf 16846119099) (lf 16846119099)) (lf 1135007172595253302))) (node (node (node (lf 85771571798154) (lf 9297978747454954586128) (lf 85771571798154) (lf 85771571798154)) (node (lf 12282388627) (lf 1008916280579457088) (lf 12282388627) (lf 12282388627)) (node (lf 139103322218653) (lf 103363488743432) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375389) (lf 120958896373820) (lf 3375389) (lf 3375389))) (node (node (lf 14429642899) (lf 8855274908481676066840) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719513) (lf 105014501302310) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925227) (lf 801730903021076516) (lf 1925227) (lf 1925227)) (lf 3490135)) (node (node (lf 270363) (lf 9150449837458353291292) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 1099000914557960212) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2072821) (lf 738671708655091732) (lf 2072821) (lf 2072821)) (lf 837759151089598488)) (node (node (lf 12282355879) (lf 1080987063388209196) (lf 12282355879) (lf 12282355879)) (node (lf 7584096273) (lf 105015977639996) (lf 7584096273) (lf 7584096273)) (node (lf 1056879) (lf 90166933520420) (lf 1056879) (lf 1056879)) (lf 1135012670153392192))))))
set_option maxRecDepth 524288 in
private def p22995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x622341c7170d051b6e38b870a8cdf1c5c337467b8e2e19ea34cc6db0d3119a636d8668801b1c3400646f18e1a1bc237bc70d0ded1ace39786b28d571cbc35546fd8e7e1bf2399c74b0e911c263a587088da71d2c36946a98e961aa2346c74f0d1919763a7865c8e0f1d3c38346fb8e9e1bea368c74f0da11afe3a786be8e5b1cb439947058e5a1c12365c72d0d951c0e3a387028ddf1d1c37746c98e8e1b22345c7450d1504e63a281388cab1d1432a46f38e8a1bca304c7570c111c7e3a886088e3b1d54304471b8ea61822346c74d0c1112b638e84ac8d171c6c25646898e3e12b20c4c68d03111a1e34581888cfb1a240c4465d8d0e062209cc67d0271003632e800c8cab1954006431b86d20c6a18fc369063d0c861b4832088b7122422d4437891610da21cc48b0871102e1c8840a8933121c24c4f3583763cd2798c3711e613b062488ec08947123c2514f1986de3c62780c4931e013c6e1b88f1a9e230c147884ed98c7a3b62776c3971dd93bbe1cb8eee9de315647784edf872e3b7a768c1c31da13b5e1b48ed69dc30e5c7704e5b8726396a761c3931d853b762488edc84b70dd412d43eb892a0faa113c1e1044d08ae0f0822a84530784114439f87260e7a232c49108c90f6e1cb83da87ab0e5c1ea43d3872e0f4a1f2c49507c90f8e24a83e287d312541f442db86e60b6a16fc37305bd0b861b982e086730dc419c433386e20cca198c3710661082e0ef820a845b07841164ead80d63ab220bc399082d0eee1ca83ba8893124c22444478926111a222c49308890b661b982d885bb0dcc16e428b83c60a2a117c1e1045d0ef61ca83bc87730e541dc43b5872a0ed21dbc395076d0f5e1cb83d687b30e5c1ec444189261102221c49308850e361b7838c88db12442364469892211a2233c49108cd11ae248846a893b123c24e449b891e126a250c48f09413ce61ca8f389e1707847854ec989263b22766c3731d993cf638986798e7e19e237fc7170dfd1b0639f86c09e77194439a4f3980a213c41de4f3783c617542e7828a8137026c04b80289e6b121c31e8498893f11ec24f44798ba611e42fa4f33835a0cfc09781548d0b1ba43424f2383763c8a798c5d506653cbe11083329e5b149c29284c69e570dcc07c82d89e531c4c39ec73f0e793c7678e897f12e60cf44ac4f27892616541d784469e4b243c480833d11c53c8e243863d09323b6c1bf4f1d9e3a276419f89ca866b0dc419a4f2183163c7e0ca812089df13bc275862684f3076c13c4f1d86860d2452d4f1b8baa0cd2769c6411da53c66322838c9e2f138c02284f91e2b0164789c7270ccf1c343334f1186de071c1ae838c9e1f0214124433786e20cda786c3710baa0cda785c50b00e208b2784c5310a5a131a251c64d09453c1e227844d15813c167828117022633ba782cd45022233d270fccab1b22044c70f4f038c2a182c2de4f0181f6111277fc18b032a04a233bcec501a11946386867687cf123c04a83e6839f0dbc32881cf07193bf628e836d010a091a77dc63106f93bce3288ef29df3045c0898da09def044c06846b78e8a1ada77ac5150a22280a779c48f039e128a0e2c1c51bf70254055412b89a613446fd4127824e06340954ef18192105a167c36b059d3b661b38ed89ddf01a41ea4eed828204f41ea4eeb892603fc014813b034d3ba636e86ad8e9e1ab2773c191034602aa772c7110d031d2c3404ee38ba2173c26340838a0614d203fc07f0022020a770c06907ad3af624a809f1d793b7e03483d89dbb175c20984689db71b9438ac7170e293b660dd838085ff03e40e382ff02513b5e2e68137063d3b4e29286269da3123c23e849e9cc712441b885df0c4d396e01b839e82fb15c42fa417b82f6062c0be41ed899e07b2331c0570cb31a442dfc7470cc512d67338cc30cb212d472e45bb8b7e18342dd473982e2020232cc02d1da2394a25ac739096a12c432c83911cc60f6422f8e648cbf19042f846598992394c26c8de91a8a00d439186990cbe1be432c472383aa07b232cc53b096a12c439c83d908ae132425b86910cb21c8c27b84ab09c6139472d8e0d00a200a40568e6508be3b4a76ac0a300f93b4e2058e628e7301a46a2472b8e721caa768c4d91bd13b3e2f385648cb7196c39985649d9b166408282dc9d9702d406941ef89aa07ba764c599020a1112763c3910a8a02d42054ec58d2a19d639686749d8700d41cf47418cf61c5c3a04ec18ba611a275fc48f09451bb61cb850b00e20f5a154c6ed1b760aa46cf46ed855e0a846d644a9855e0a546ce40bd895213da003c007000a1bb205dc0bd0176069a75bc6b70e8a1cc234dceb70d353af629983e68bf7125429983ea8bf317e430585fa9d77013c01446ed8a8e09e2375c49507cd1a8632f86a08d3f1a7c38686ec8caf195c3754eb9841a345a75bc7450e411a8e3a286a28d9f197c3674eb589c60e92759c6590e451aee32d86ba9d6308446a446b98e8a1a6a352c6b90e721a92757c4e509f119b6397866c81ff03fc081802881ef040407e802881eb03dc07a802886ff0d9c1bf4ead83be095411341eb83aa07aa755c1df09760a241054ea98c26182c09f83349d4f14ec7264ea5957e0fec44b4ea387f20fbc5554ea1809201340d34e9f9d3e3a840168ce69d4331cc74fc02b005e31d274ec1bb06f9) (q (ReplayFast.packedGroup 6 0x75457f837106ca0dcc1ba836f0af215fc554880114ba28c45088fed025e03b4361818901160224006472b822a2ef22a1c5470a862e9a352c0b501662ee45d3868986e20dcc064c0c90ab20a2a2d0c5e306c5150e1b883730a86151414580c91771148659e8b5f0d4a1cac14b8ba705622f1c2a38f2517020a8c5d5833b15fe0dc4309836506e618841ba836f02d640a45d18233135e1ec44e089b512960c6418b82c702b219fc29085b913b1148626a81d50b421a340f485210d11196e32d87228e573c945c0837106e62ebc816872b174e0a4414f80bf17562f1c14584d50a86404c0f586950e5a2ed42b150139e4a2e040168b0e976b169c5de465b8cb61a52395cbaf205a404a352c501176a2e8a28cc72b0a31000e0018005043a1a9413d502d9e4a08dc5c05013975e404c59e502b954a0ba4517501386e20dbc4e0902920253c9659e9029174608445d583710c260dcc310836f178a40ac5af82b305360ab45e385b7174e2ebc2d28f1d0626289c06f8a5b05ca3c92815cb3d20522e8c1088bab033e0dc40c8837306de0334815902d053a0abc5d38baf06262c3c090811111de234c173834b1e4a15cc481502d819a2f1459e9029174608445d5819f06e2184c0c8862106ea2f1c2db85a5161e048408888ed11c6085c480502b819a2cf48148ba304222eac0cf837103220dd41b78b0f0242044447d88e7042e2352814c37106ea408a4dec9d905ca26f2813c0d11e76158a5dac37106ea13fc11780711769409637583bca047019c1134ec581a23b140f643a789c601141d35021805e407e0688ec50e4540762a480b90811406e08a80d0a033184c31085bca02f184c31085b8a02b1cb434a501386262e8a7fac44f1fe940461b485c90d19155e35f86dc8aab155c2aa500f805e079a806c1ab02ad402e26b8ec2a0130654236500781f6048a802c02d09aa400e02c86590e453aee0d380c31d7540060a585df08d13ffe31f85710b711d4631787509ffb19242dc4ffb811e0244014475788fa19243ab4f2f9e5e0e027fcc12f0b920c7a7fbc6491d7d3fd60778583086d1a2634c86889fe709bc2ae82bc8d8b1b1438c4aef88a211345774feb85060cd277acfeb1dea27fa7f8c3f313113fbe0d781311dcb3b9424c4fc1835e3f027f6c2e901da16141684feb9dea2be628b8af89e0f24647838ab29fd33fa455b845112293fa6225844d1239031e2c185ac8187031c06181a69fcf14542888a089fcb239428888e09fc714544a14fe1881a11027e6c13f06ae05ca7e5cfcb1f9a22d27e5c3fb1f953f7e1b8813f034d3f7623984a09fb704fc19b4fd983820c0c78c4fd783fe096a7cec22b0a563e7256dc3ef15b53f5657b83ed15b93ed6299809f07d103ce0798fb49ec30cf410b8f609fa706ec787c217067a173409b8f0f06421b4e36986de9fa33ba41234fcf83763c3a7e6c3ed11493d7e2e68f5e9f970fc456d4fc991320fd45574fc787da0fec4484fc59f8a22d41fc88b89f8b0fec1fe8af69f871b741c046af8b9a1aba7e0c12f0b9a3eb61908fad02ad3efe20684449f7b010c0fe4fbb81fa0b627dcc105088d1d4624c87510bd13ede206861508d11abe10b8efd0d5e0c827dac587059d3ece305860f1f6311ac7d7c1970dd53eb634186d88d5f1b4c3574fab832e11aa7d4ceb309593e9e0df8dfa9eeb070c7ba4fa5838612727d1c1cd09393e861a48f909f3f19e437083809f3b142c3754f9b89da0eea7ccc1cd09453e5e326849a9f2b0eb41f240f981f204927c9c1cd1ef13e461bf8f8f82ae3e3634186e49dd701dc7754f8b827604f40144f8981da046a7c3c13b01b205da2fbc60d0c2a17da7c2c5910c4d15562aa86269f07148c1234f8189f23dfe75986909efb177419b4f7b8ba611c42fb4f798c86127a7bbc12f067e055a7acc34d1eb13d9e1a38f669eeb19342504f738c9a3b427b8c0dd01aa00a27b7c217064111fe321847e9edb03840934f6b81ee0b7a7b4c5df08d93d9e09781af1dc93d9607c82dc9ec700c403d4f61826e17341904f3f8d5a1b4479f82469ebf04dc22e4287850e0b627aec3ab098d3d6e077811a9eb318c41bf4f57828211aa7aac4f107753d4e0cb80aa9ea304c42e3845c9e9f070c23e849c9e9b06f407081749e97052c2ef846a9e930ea41f24f4787520fa430e84469e8b06b47a1c63b06fd3d060e68ebe9e7f180c1904f2f8cde1b9223fc47f0ead3c3e31e837e9dcb3b940ab4efb825e055a77bc06901013b4e2e9846a9d6b17f41bf4e9d839a12823abc1c3094119ee33d86e48eab148c12447538b8e116a3a8c7330e211d3e0c4871c8e9b14a41f4474b8a5215023a4c3a9088d1d1e31784988e8b00ac77b473f8356029224fc48f093d1cbe1ba8f2e8e2f1744769470d86da3c3a385c3671df512a61c78eb483df00bc0f741ed83aa07b20bec63f02f909d615684a883b7076c13a41e783aa079a1c0c3670701091e1b68246843b076410e43a7871e0e9a168c36b05a107f60eb81fc83f7075c0fd424986da0922121c36d04850b4e1b582d2863b0da418e424586da09120f4c1d503d109ee0ed827a84ef076c13b46e986ce3a721bec36706f90dee1b3837a86f30d9c1bc4409872210221d1c38f07450e961c783a4880b0e4420244078722101a22ec48908b91b9e37486e68d8b1ba436241898e2e) (ReplayFast.packedGroup 6 0x2f0c52882c305362f82823c06701014116073807e9e7708445fc4ecb8a8a158a61fc4ab0ac52e464f88a0107ea21ba5c1cb831e722e4261bc1bb0c7a0e0476d8f3496db124c24a84e509c62d8479c8b6c97f32fe42d285a317e12fe663485a917f13036249849509ca138c5db8f3918612ece5d98f3918192efe2498495177e3ce461b4bc9892612545e48f39187d30e65e18f3918710e9602384e7074931362a28f3b1d952d665ac8491092a3bbc626504388a22b3a820c3f9124d40fe24984911de140f615985f0a07715fc2fa4f3b9e76159281cc2dd05be0a0481bc207098d40d60468f82a06706840c981289fa302342918fd0a0630fbc565502f81c6048a816c72d0e493bc61cc8ef096932d2479c8b3ea02b0d341a388fa9eab01447aa4ff186b23c6a4c1cff113053d4e32385bc967b062c7a948ad967a22b22cfc4cd0b3d1bde0e68ff68813194437b80d1089e1022809c30b0b751af637b86bc9f8f191c2da8fc38c3a15027d4c5a308a53e0626781ea9e4b142c1ec4f1789ca010c0fd4ec58baa17ca638c4e51f79315629d84f6987b044c66e4c3b8afa17ca61ac06f00e20cda5ecc0b904f62f640f54c1b97b21c8a5fbcb8b071e2da40178bf71817134c3914bf797aa2da4059802f0d2e19440688c1b02262c725f1c4d50a8e1c8c13c8bd98d6e1a3a10dc1ad1f21034e34b86950ca21cb4069821b0ac92f4e16182f0978f044c02c47438dce1d0a5e0c6370b5a1d0c3738380977b18dc1c049cd869a27321c7c38f17162ef414a8bc10d1200f40eb8b4318262fec81483910a8a2ec45e787310a021a2c2728c26978b1ae40fd4bc1977a13346134bbd871e2e2c14e8c2a871f134c1c740138026008403e4bb9803201f25dac013004202025d8c5451d9d0e3e1c78c26971f010c02c49af8b4a158a1c7cb43071e07b40f4802f16d240a414b89ae871f2c743488eb30d2e199c01e84e506ea0dbc021802d071d2e161ba836f04d92de602b8f1309ed2cce2d484f880070c4c0014b2189c613da583c02f16b62c1a58ac0b501a128a651482e9150500fe051807a807b00fc106803c96270ba417589b48a870dc41b98375096708a42a18226807b00f42598ab7984e133c5c54a658d8219f2259c03f007a12ca4d7cbcf04622fea3a0c02d16391b0e3a081188d4b011402c4561805e044480144b3984e2c743528c0b1716138c022802d03da1a3c34b86910cae199c75984a900ae0fdc27b438f80ae13dc051853704d909c62858071045d00f6361839b007e1a9436184c909b2135c1ba8373095e082c1b884b1003208bc259801b0516158401e827118c230d41b88375045e2f445cb802d18ca0764271838f135e07b45d7868e935f151c5ef456196662c845978b0b16262c54280838f09c6075411985470d161a3c0f4427186e20dd411786a504e22ccc5908b2f16162c4c58a8501071e138c2d181d50a8e3ea427c42718d4a18840cf8447171e158413848139efe13da138c6130c4216d41b88373156e204c5328a39086a09c45ce8c5517c600b42108b79022626ba138c38f06e20dd411784e309f21c845c28be517a609c45d7c5010d152e1627184f90e4a1cb45d787c917092ebe27184f90e521a645d5c02d03d92e3e61d8b8f17b230f401685470b46158c80a81ec96b700b40158b5a974f1a3c3914ba38d7e3f0a361c6c3007d2e0605987c91e761d123e4c4cd0f911586107856096bf133c7c081ec967b113c22888a8915b22b4428844d11692c3e26685a31e2d2bfe246808d031126be05980590cca19d4068484390860b9c422480181663b123e4c5470b3d1ec600686968d87068c31286a507d2184c0c886c3006a0e747738ebf0e573f1c55583f111291b0e1cf83c70d4b0dcc1ba85a189e2014410545618ac2168463285a518c116862d485a718e115865f78bf50b462fda2a1c4b90032082a01fc03f1781148600c807a807f2ec401f842516bd117e08b80588433117c76f403f8d4a086434786b70d2a1cb47928b81005e1a5c32880d301a2148401f8561178d00fe01f81ad0a8615942b1834d0c620bac5d7837d17561b8414686c1174e3fb413c45619e4a2e0401786a51782086434b865101a2034c34786b7007e2ef408a8bab054a0a4c5d78ba7067e09ec2a4841b177108667928b81005e0864290cf251702133c5e242199e4a1c8c5c0403f9e4a2e045e284cf007e148401786a503d61a5c3288219175e15845e382a517561cac068459f8b46158a2b0c5431e4a2e045e284cf007e148401781eb0d2a1cb42b185a31779086e0a785a0843300fc1b8836f13823c945c08bc5099e00fc290802f03d61a5c32886a501a608645e38f2517022f14267803f0a4200bc0f58697068e1b0a10cc33b1e4a2e045e284cf007e148401781eb0d2a1cb434b8651019a0dc41b7855d0a860af43448bb91d961594086c347138103c634a872d0ac100fe5e283710c2618841ba836f205a1ec45d78ba3007e2d7c15182b117562f1c2db85a514b6085c507403f8d4a3c945c0802f0f622e8c8168baf178a133c0ea8aff06ca0dd41b78b0f0e461a3c35b8801054a0a345e38ba70a8609ec13c83170632086410b821b0f920c24185868b0caa239c50784df09c200fc078810d0b3e1d3a400cf2504251ec68148b3c8d8719447928b81005e1a9406980d10352))) (q (ReplayFast.packedGroup 6 0x189430b86230c1e43a2878c06500c6069a877c03500f143b6282822aa1d701b40d350e989de082a873c295067143960ae8080a1c709f47f890e1832a0b72215c399072610aa5f9c00f17e5437e2d28ce0a1bb1fe41f687f4a1b718ac22884988e231c4424c47378a0a08a2350c6a10e6d1bfe37f86e4a1b315b461850d787e6244a86ac57f0be5434e3da87b3098d434607190cf8612049a866c12d067114d625d84bf0a691c262468f5f0b9a1c220aac1a906fa1b8437286790d060552361c5850d85421e10a8338a0a30ccc82883348cfb421c33e42e1a19a0b82760c1951d810f1620f83c4a19b065419c50cb827e0d5c13e83348e3f077c0f182da82ab055408c47098e121c7a864c02d0cc640f2863c3a921693dde2978f76a18b0a1419a50c392ae0d3450350c1802e009404050bf85ca26fa140c2f703fe0a0285ec6170c3a103c2b7855a85030a0416d45698c1e187418585690b6d2c4e1cc8395088126f658989bc8f8b1f0c3e284c6a177058c04050b985020b7285bc0ff088d42d62078440a167072425150b18142069a857c06b045542b610b8fc09df711b40ca84488e231c443408efa863b172418e50ab869a2552830c57b20c141a61859068a1530bdc854487390e60fb443a46c38d8616b250dc3fb07e2286a854c27d1d99429e08282e0a14b183c30e85b4a147280417489b8a143062c2344e6f869239ba84fc2eb05ca293241ac1bf106942761a686e8a13709f47f85099832a0b82167c0ed059d3bee0d783431df5425e2c18438a12b03b408c509388a22352831c04520c62c82848c4511505423e2c282e90b5d42361cd858109b5422e06281a6a113179c73650718cce015a5e2c10505bd1a4e5e2868e8a3314643494c3b831a3afa385d07113f105fe0d6834d0e15056e38486de82b305640bf815a8307185c3078c3a82ab060c0aa50878d820b3a842caf712821134576508386ae0202546ca9f07da2a32840c44d156941fe0a58338a0fb246c83dcac508a22afa83cc451109d41de2728f170d371a6c27b506b8c6e06cc83548a391460fb445950618c2e183c830507588a227fa839c58501da1d3a290c00f0a41236e46f844b11b541c6228844f13e927e64718a01089a27e27adc44f1eb541be0328161010141b64f382eb139d41ae7f6855706f9234617388d0a0d3183c30e85770b6d419e0158c9ea0cb05c403f4edb890201fa374cf351db61ba2831cf1300ad418623d85f0a0bf038c15f505d83fe0b7a82dc13f0669095e12b85348e77019c03e46bf8d7e1cea82cc3371fb6051c0405057837e05ca82ac547016609ea829c0b317051cee39d85aca0a301b4115504f90aa218c1a3887097b315245ec49af899a26ba386c1b70e1931562658c54a09b06bc0ab504b835e126257fc36d15fd3ba60808ee8a0930d247a2503d805a3e027fcc3471ff12c1e0f28b069fbb070c7ee4fd986b63f627acc1ad1eb11cbe2ee872e83df07540f746e98c7a1ba230cc0cd0c3140b604a874c9e231914788501f806a3bda7dcc5991f710b3e2c282cea03711cc7ba5003828211a27d0c61d0c2e156c79643b7809e0eda7bfc04b034d3ba610282de8e1b0de4774870c83f713940fd4835892a02540d34789836604623c3c7870f12131a416c82d089a20d2574c48709162ba27bbc52b098d31be30b86ea989b06bc31e8fa09873019c1164c318c1e185c2f84c258c7e16d25edc1c10719266e2bc85ba931b26341f9899a977f06b47bb4bb785ce0b9449e4ba7805e31325c1c54704f1048e0918b8308462d525c1c123015a402c5a4c3a1078d2cfe1f989dc80ab0fd402a4123815a0e840d084930326307c59f80cd163e0f140918113122a10d460b841b18492cfe5b6842718490c8e19182dc8df7031c37d873a9623019c125822690032edc5bb8b3e87b715c42da40ad815a13345e48bb3092612542118c38815b2c441ed84ff16762efc089802b015a19cc75983db09fe2eec27c85a9100102b605680d0900308445d644ff892612545c143db90022db41ed8b2308422eca1edcb49162200b426781d517760e446378bc90a8a2f6c1ed868b174d0f6e27f83db18612f6e24984951e7231bc5e4854507222d2426781d517763dfc345872117b53dfe27f83db176d31be4008b6d08522eca5edc4cf177631525d9c493092a2eca400c801177d02b605a80b3015a2c8c2ac8bda90032c4401684cf022620045ed903f164602d480f481390261c8a056c493092202b405a8417164530ce0178722981b02d480d4c079efe1c8a5edc493092a2f6a5f5c5bf0ce52f6e5ed8f3917512eee27184e5092212546068eef16912c8e249849517763ce46194b11892612545918f3916212eb6249849517d63ce45d64b49892612545a44bf380320202330c6b90cc12f8602184f90d3607ea5e1c06704552ebe016804320052db659d8b5d16b22db40f6802d16112db629d84cf16da204a1edc491092a01a41ed4b77892212547774b719d6631525b7c42316d52d8e5b88ef116c52cee30c8b3b092212547778b6e968f158c81684f48c332ddc59d816d0c32184424784910906109c15685f296772ddc59d8425168d07660ec84cb175d2dde30c861116ee40f45bb8bc3056631bc2f382ad180d2f0e5bb8b590c22187c15982110b6e31bc5f985a5041a2fcc0d0861f05be) (q (ReplayFast.packedGroup 6 0x1bcc3804c6d883231b28aec06300d21baa203c489091602d420346a38c9a1d2a32acc6d084a30b210ec6a300c208740998654a2b7152413c51598b5213f233ec37704d902be05880af016619f28abc73704e21baa792c0711e490ee602883b8a2ab072424e51538b1a16da8a8c015004601f2750cea104150ee627883b8a29f1654223514d8a9a152c313488d836e18dc446838097e306dc1a5837e97df06dc19e837e8eab02343aa458b97e22fbc0d345898b161624263514b8c960c1c76c45af8b06113c2d7514988f6126a8a3c58d0b6945161d48749033a0fa284bc0ef089e425a8a1c3a9078d4476136809f0a66447475e4ed986b62f6a22cc2eb1db110de291836d09121b8437286dd0dfa2bfc3468459086d450601183d880bb1634223405b80ba000402d4fdb86ae3f6a89fc64909353dc6276862681bb192425040d581ba03541ba809b034e04f47b8513d83be096a88ecf0b04b51ed60db837e8f671ecc3da8028a20f15441454df5846a37d2025c3b50776012c37551018c2e182c2a050f38606073a85cc57f0bf130962b88c248247048c5ac47b183923fda0eac1d500861ec40f349a78682269a85ad11d220d2e9e26a8ba6976313445d842578a0a095a75dc63322012f162c990b88503164c14042cf85d20b3a4fcc5912169127e0e4849e91b716645e2482d872a3aea204c0b508111e462bf82ba8e1727e438588da893318d424c478ba1e626823c3c787105a1e423c3c7870f16113c413478788a2112c3c3513987f20fbc40d4d299a5208cc682467ba27219ea89dc50307a544e611a823719f919ee68182331a4d046e08d867b06f144be30b861d089243ee0ca8468a1f307346fd50f3867e29ba86bc961067e288a275c27d1e61095e2758256967f279459f89e28cc7133c022866294d7038c093496f94d63422484c96f1211435686b891aa15b135454b5093a24e275a81dc44d15993eb61ae903a9e1f151c2b24dbd8a8a15926bfc91911ae241447e88e91e1e245a655c57d1955060e30b860f0be6060c655c56d1e5923ae19f88ea98f314ac76f9102976f0fb45564a9b98f208cc63a48f385ce23ca54bc0430cc529ae1198d2c9457010c2698662941f35fc0888de88cc700b4331872281070f740414a0d9b7a044472940f581ea04a24b5c02f192917be15a85ef05752426484897a92bb32ac1198c9a8e1307cc2be84da86d30da438448ff91fe25dc4e7834314a5232646490f28e2326f446a43db8c1e18741ed87109213295c1a189d491ff23fc1a4833f138523fe4a6833d12d51c46868871091d704bc10d48e783ba07c401448d185d228aa466c9bd11a2238a460c8c111991c4689b90d50afe0d841ac833b04d6097c13386170c1e17c4475847506c243cc1ac833b11fe1c44473909313b1239e4738451141e2a6c4bf90ad14b5239e473890911f642b4462471186760d641b090f311fe44bc1fc871091ff2a5c52b897b141a275409885cd042e3eb2475c60f0c2e17c412f826b04ce11d430e8bb70dca1a0c36e88c914d625741fc90f908a2238447f88eb1e1e24d24aec6d112b929ae30e8bb70dba1b44372868311923c8c4aec95d177e055c0988a6aa1f32bcc5028a7315ee3c3c50f50f3a1f643ca388ca9f21f2440438851378c1e3d02893d12712ae0cf44b848c185d6230289ac01500460202899c3f915893a8e7518abea243085c81a50d58c2e183c86a4bb79192448431b837e94932edc52482eb11e941b683688d6946f18ec1c04a33946e0fcc5194a47948e0b9449d513183be0774109512d94fe2a041f98a788e23275c4be871114b14246896890f21222a82896d12d120944be55283f9154144b62288a7e933b2a041fc8a7e92df26744b7833d12a944ae0898d9ea25313945af512786920cfc4e4499d86920cfc4e3495d92de26744aa8f6112b940e617b871f207140de17b871f020a2f1485c9036a24b06340ce80aaa243232489082e3224a438c78e8fcf1e862bda892c8cd14923f3c1a489bd11c544861bc83810c764482891c9e308a2235a890c9a50692281288fc39507260f02464d0fb036606b4464511da23a0d041a6896ea23b29c419f89a292cb171c098845a919b259417288cca2373efc2414a49976e2922513c90105ca289a88cc3f91fa925ce88c8341069a25ca88cc9a9067e29da88bc94505ca294288ac857111d444e1fa8a78808f011c0fe485981ce05ea42bc85710b20d1c440506188f6418486c8f2c90af0d041a68856a1c30fc456c488d8e86031a43ecf8d221521e613e90e10669210e43e884305d60ba443c487d911a2144172887ca18f18748638f76915b04244565111875a014a887c18d05bd4436210855a9df7185c30e8efa9183231417388c091df23ec17388eea1af435c48c510b8c6e0df2883c97b14ae0d1c5515085a10a4424883893aa21311442278ae6a20f112c497510589d20ef2881c09507c9440631a8637153d26461f78990a13f024402948f791ee0b9c486502ba13e40aa87fc02d0cc6079a87eca81158a0bac48d4a438b06161452150fb837606bc0da88c49f733ee478350f9953e06d448650f7803a0064007820501ee014a87acaa712fa0d1c52c4fe992320bac5604f079fd23c1a85bcb13216d43ce48581a912f543a631d8ac4951b2a341fc83ef151530c62bd8c308c47) (ReplayFast.packedGroup 6 0x16ac3a5848709161c12454c487091614bc1fe8ab311520eac32a48af87d20eac55948a7980a053c2f1826906c519de807802f016619da449d0011057107c61147438e9616ac245848709122b8423a8aeb0e0b144457345ab893616ac2378ad9105d16ae24d8ebf1de63b440c6818f1e8e11bc56c889288c7052c2ef833488930e043a185aa8767185421d818680bb068c0ce84850c4e11241ca83b307be0ea4243880700ba175a224c44908c60f8a215ca47153d10562428b010c4e118461142198a5e0ecc1f4406fa29a153c2a5819f0889017601f84d7182100fe02e806f043200fc037805d0c1a104e2378fbf031a1272203c60f0c1a4512200c4bb097a0ecc44f437d88de127201fc06f00ba1234245803f08de126c24e864d039a2b341fe889c807f0df4037805d007e11bc56c842b093612747d9864d0316063c0e683cb1dba0fa4245840107fa2ad44158f5c8803122c457851111550df6037805d0c1e0866237849a80df229c037837d00ba00fc24584870726086420083a9075a209c20a8413073a00a47bb83cd01321baa200c3930916121c2068827082a104c1ce84191eee1c141f483cd159d0866037837d00ba100401f83930916121c63183c71662315c20383a9075a0eac5bd88270bae109401b846708d20f340a2406f86fa0174200803f091a122c2438acb10362074453806f081a0e741e883af0bae318c5988c5708ca101c10c406f914e1234243881d1036122c565837d00ba100401f840d073a0f441d883af0bae318c5988c57080e2dec212846900de05160a28028914f0f241be43d1881a27e47f084430c2a16540ca80ff098e0f44236437d890e1234555805d06fa1034229489f9eee0f8c1f483cb033a453c263437d8916121c1be8ab28b2306540ce8c6f08d90df602e887d06fa187430b83dd201211121bec591007e0df424380fb1232396c7618b4f1672044c582459190fa0ecc1ca805d007e121c22286150b22061c37584c98796201c2634187832e0f7c236405d890e061c244805d09162b842468ad110fa132455c487d888611040ce861d07d1061e56c8187105f122c24488a715c9061e56c805d091a12240c38445031a3afc326887d030e0174222818d1d7e1934220803f09120ea4417837d1d8643e21bec4011851061e02e860d1d7e063422181c91da23d042c6861d15b23bcc2448187075215044174187891a12240c381810c022a244c7889f12462b5456b82eb069a40347c6837c8e934504263405d8912122c3a4805d11622b6457248b180ba1d24453c8a709161224326851115c5229e779848b09122a4c7a08ed1114e265c1a688b10d021b7c7ac48b1830e403202ec8b10e9201741d4848d09122af456b8ad98c86452255ec48d11621d2402e83a909123d3c4c78ef315120d340c38601043521f6569851115ad017602e849d08320f0202ecf4f1de612342448187030206340c781cd0392111c02e860d0c3a45241f48ad715122b54491898f113e0d34175887d201929f61d5852f07d122c63a48489116219343218abb130b144455e48b18e923bcc7689149112712240c3860114fa2af44c2834d043520be55d83fd11251d2624484871572121c244882f091a2b442458ae1073200fc26490c707d2067404a8749116218341fe854115e126561f183e50c3a0674224470587c60f9430b8faa88cf119423386171f5d1c060a58f688deb3bec1f145d78bae176c26346ef8a521baa32ac09507d1114e24584871565101630e83dd0891100632a8ad9080a10044ca44058916121c60e8c150b461c04229440195b214ec32a848d090e1c146288c43080a1bd437986ef0e6210045d880a318022d3c0b88adf806a01a403d47058e0a195256cc65515b21c162d1853b099a30b4382872509f92b6660e841918bd2b3e04e8028958312342458487159e44fc565499598be314c6168701a2be1012264c48d0912122c2438ae107522b420b6c26b00fd00fe01f84d9096219540b68701132a2b042648b931dbe11dc80f8b928de305c480f44c9975614ec38080350992123424386970d221bc4759840109fa028c2d18bfd18852b0629d8035091a121c5cd8c4700d22eac34b86f11daa10024cac03f0caa05b45958ad90b461c0424681870c022b043268ef31f32150424d8ed10c3a185c29490650b6a17cc56f8995151e179c10d4ac18caa05b45958ad90b46121c5748b53164a2b02574c48d0916121c5658ae9173f14a45abc6470a812c9632a803f02da1c042588b2496a7191c8a34b25878e0ea47708b2495b305b432a85a3007e14ec38084af091a122c2438b53157e2b9c8a18ad896a700d42458b53078e2d5c85286f71fee19240c781c30b6a01ec290858d00d240925abc48d09162b748a18aec96a72ad45628b4b8c92451a59ac02d0e451c0638086f3080a2d2c20c8b528e03122c24387011f522d3a0b6c16d16ad08662128b7a82db00fc26c8b9f0962195459a814f18d6312c10c816d02e2315c5bd8c090bce2e9a59ac03f006a02040348c4a807f30a432a8c23168a12c46088219182a01a420286f30e622cd437a86ef091a121c29d84db080200cc01f4c2d8916121c7d44bfd80d201f25bec54704ed2cd60b88bb117f910162a284890916101232acc2d166a19545be8c6d18b2319c203c48b090e044c22a840722bf)))) (q (q (ReplayFast.packedGroup 6 0xa345cb8b730b16135405a865d2041034e0588c6500c22f7c3448c4f03b6067c0d18613032206641b9862106de2d342f3842516e6034c5cb828f2052162c2dc812517a208d420040d38a8a1354017865a80c3076c030842518b9018662e8061172e034c13780b10273084415c40b18846076a030c37106ea01845e88271188101860698bff046e00f40eb8b03033e0dc40d18365032206641b9837506de0c4c3d689c1135a26cc11e823f05960b3416181f90b160c241858b2911a631844e5802d036607b431b868f07021b8437286dd0cf20624346811900c208740a880b10b9604e2069c19f034606440cc82a1172e034c15882a30b161a4c1198b4d20522f42349c6210c2616e41b9836f01c61002069cb4d16e602cc1508b97005e0dc41b786930d3a0a94632854703de1354069469d84de067c0d1819103320dcc1b7858b024a0aec2bc84008d2740a45e882a104662e5a150c03d033e068c0c88199055e0ab41508c6516e6162c2a380b305862e0c35b8731135e318232ec111165118162498f848c03155414545ab825e0c6a2c8c545016a409a1f3c069226e0f9a2bdc1bf02ed15ae81589408a9f152c49d83ef1249152e1f690408993065419a44858c6204c410d44738bb24312233c22700d643aa229c58f0b7911260d98f9e817302e48ad440188021c4220acfe7140a145c57e440b83c244f21c7c647060216f218bc37301fa422c13cc58f05b909de13f82d884e700e426c839e83b709cc0ed8b8b168640a41198bce84e709cc0ed8b8b160200f41b2837306ea0dbc1c78bd504ee26ac4da8b4317ee40a40668bcf06260c5c11e8bfb056205ac615894909aa151c0d681e902a61a3c33f86b70cba02dc13c4277871e2f540ed803d05862f9c13b8bfb05462fda13bc2730626102c5e7427383b62fdc13b827303b62e2c1c78bd5156e2c740168bd9182610746104273807a09cc5fd838f17aa0b0c224427783b60e3c5fb8bd504ee0dcc1b889b304e62fec0ed8b8b056230ac3a08be284ef0dcc1b889b304e62fec20a827717a911261518be6882b0dc41b980c9052e304c05a8b6884ef076c5c5800501662da41588c2b09aa306c5be427383b608dc5c541db807a0e3c5ea8211184e2c745f384e500860b0c0fe869d0d7609cc0ed82770166151c5b482b3185509ce5a19029179e00f461384e5071e2f541088be705862c7402181fd0d3a1aec139831317f60abc5c18c2a84e700f4613838f17aa08445f3827301662da41598c2b0b4a13341ef440b86e23c2c607440589ca13da200c37711990f860d981b710990f7e27282c309f21c8435c86b703fa002c13c43dd97d601621e8cb5516ee31221e5c3f913d90f162a2840a86fb1a4c0f54181835e1d42037c141038611cc0bb405d8aea159c263403f80de00fc02e818106fa052624e818b083e05221bec06f08de060601f805d08460df202ec18100ba30447778b4486fb123402e848900de3bcc54491550936248c324864d15aa0f74569418180de0df40c581c9078a06040a443c588de01ba1bec37d00dd0606206806f1de60174246848b150e2484237849b15821934175818115990ece2398fa4830f190c238849a829311a4305849a80df061c02e848d0912121c568881d1036122c56583b300de0ebc2eb83b1007e10341e48423073a11a40a2c14902890ece246848700ba2aac243805d091a061c40e881b09162b2c2448ad107820e741e84219853a0cd20c3c03f078a01be02e848d090e2aaa02ec05d0b0200fa02ec05d0c1a0f2c58982190802101c1d981870c1e182c243840d099201ba1e5c48b090e0ecc1f08827105208640c3805d080a3ecc1e584c711522b9c320805d080a0864305803f07be20ac80143df87c2061c01f805d0766122c2438405104e20a410c8fb30796131c4548ae711260f7a202c3e109160ecc2438827105208640c3805d0c1e182c01f8423083601bc1e584c715660eac1df43e1876600fc245848709ae0f2455943df890e0ecc02e864f216a122c4cc88a715d50f7617581808767086402e860b007e11bc24e818b105611a210cc05d0912122c243821915c2101c55c421984320eca1e2c4d707910ece02e8643105d086602e864d091208642038aba830300fc2ae86050302180429d8448843301743218489080e26120c3c56f007d01be1f181870dd5017601f85ab078a01742a7854b00de26541d482190b22111210cc489090e2ae2037c03f00ba153c1e2848500de0f7443e405d807e16041e2805d076616ac24284870432103443e83a9100d0ece1cc8397072a1bd210ccf770802227c2eb84c707961bac0d183b30c4d017602e83c50b5600fc24484870836086443e405d878a16ac244848700ba08641e2803f105621f210cc3a9157101761e2805d081a119a02ec3c50b5608640cb83e11f6e017210cc3cb078a00fc10c83df0c2a185c2a683e90752101400a84b7073e1052202c397007e131c26b841487bf0f141ef83a907d2103489743df890a00fc1e283df04320f2c1cb8405098e135c6114405802a12dc1cf8c2287bf153c2348195033210148a643c58b5600fc244848b090e2b8441488270e861c14575856b0ba615ec7bb8fb10796131c4578487091616ac4148827007e1c14575857b0ad6122457087430ba63ddc7d8819707be11a41e284528e0b) (q (ReplayFast.packedGroup 6 0x1ebc3e3876306421e547ac86e50dbe1a0c399848d056a0adc066855d071e1eec3aa8f330f5512367ac86dd0dca1b840d6863105c6071426281e303ba12dc26184bd03c20bdc184830b0f521dec3e180ed0b0a1db422787b921a6450c3db848d0a462bfc808812d06621eaa190c2fd0f8e1d8c3d7863103ba0c843e682e306f61b8417b830906161ea43bd87c303661db422887bd0386039c23e81768f9b078c0ee87da83ab00b40ea43218f9a1eac0f181dd025a05043dd84890fb6172431882e306f61b74368832105c607141b682f706120c2c3d4877b0f861614835823f0d191f360f181e1004d1d8e3d781e303c21d8c1a68331027e1e52180c309056902be0f181df060202ba3b1c7630f5d1b0e2c1868c8a93128c24140038a92000c5ec45c183c6077c0f083330662185484c43059c1208cc6ea42fd84ce0bf42e0830504d21f7428987a8860b17040f181dd060609a40e787cf060a0ad415b80cd0aba1f343bb878f107620cc0d880ed05d2114431586c28f9b0c0c0ee81e3056a039c0e7802303c2005403c867b0f9917063bc82fd0fbe09a441e83050b810bf60f181df05fa1ff616d82d90feb1834358c18d071917063c981b10f9e20fc0e280850b821fc435887c68b8318cc0e2851d06da078c0f0875506660cc441885c1025a122483946b18f261f3c41f82e9036218cc0e281dd042e3bf435883030eda073c3f18838838f071c78c430583c6077418247cf83c6077418387ce8fc71e4c228883e8fab0cf43b047d38ae216ea3a7c2f705b10b3618c82cb059a1d3a3e8c63117e11f3e2bc82b68f9b1d841ff87bc8f971da43b3833f0ebd1d8e1a087aa890b12143ca833f0f55121619e83490f2d102e1a78484838b0714130825f08161d8a3d3c3410f691d8e3b1877d87de0ff43b747638eee0fc440f440b813e14cc20541c5838a44d43b187f4838b1f340e2826d0ec61f4c3ea83ef21f21f3a3b1c1c507f21f520e2c7e3038a1f4c3268f990ec60fc43a587ce838b1e9c0ee81e107f60fb43b187cb0f9e40b40e283a90efa1f44226896e8ff344d433d47f59e9e1f4a3f1c26b22a11f6e07382b48f9b07740ef87b38606084a3cec0e705791d560a587548f37078c0f083591e611e36296825a8f0b0bd476c47818c2a18341a888b106691db62c280ed0cf21b0439e8119059e16b40668ff28ed70cd4198850917851d560f181e10bbe0ce2369c4070e951b261fe83ef109117a632385b68b8f1b2434845c58c9216f22e1c35317b512b62e285c30959139e2c282e70b5913260988349043513060d98a3687d7190c74e43c58c6a412a1dfcf3d09310e9e0da90da8733193c76c439383ee1d5200bc393002d0e5e1a68484872b06f478f817287270e9c1c98395072e0e6426043a7872a0f145898399088606343068ebf078a0e54589861d072e0e64221819d07d622a445783a7077e20dc1f68822877f0e4c1ca8451077e2022182c0e3060a0ad2260ce87086a3a0a1e2d11f10090e9e3c283ed0f190e3e2e386310bd109963698ff884c7066c31340af8b1e0b6a013c13f066100963178ee4803f09f416d82d90c2a132200bc39319a20e54742804507323a2c60c8c1d223e005c729821105ee0c2c1818309041e37e43ed881504ca1e047468e13005a03b42c286370366198c0f683810d1e1b8432b86b90de619e439e84a9074e3c5c3c485ad010e10dc05783c4802f0e4c88f8027003e0094260801705c60e3c13182650f9a09a413387b3045620443b68e29042e1f8c1a881cf07fe20221c7c2e3223e009c00f80250726005c3b58df90f660e3c3c0812701be0ab4273438f85c60e3a3b5c2e3223e009c00f8025002e1ecc3b5838f85ca0bac3ed838f10291dae171839319a20e547428045223e1e0480281271d1e037c15884e79cde1e721c7c025004e007c00b87b30b1e3ffc1c788170a262042023c4e7008d0fde30a85f284cb0fdc1328395072e440a132d0dd04ca200c7c983f784c609b43b583f707e21fd2132c2650ffa1e6c45942658f361fe44538395072e0fcc13248a787fe1daa3cdc8a70f3611f4453879b1eea14443fe48b3872a0e5c44990dc914f053c1c983972182355a1fbc395072e224a132d1030fe9098e1fb8263114e1fd413283ef0ff922c60c5838c86bf07041af8f1887ef09741fb48af8b1a2c4a1fbc26107ed10c6073843087ef1dac45387f507ee1ff2454c395073203ec221449f8c86127a453c533072a0e5c04f83ea913f06540c68176912714a41f145fb813e17ea439c27d04f120be0e0835b02ed15de2bb85ba905743c48584829a1ea20a44b8834d14e920a619f89a6904f187430785bc879f02641e7481d9bfe169470048078c1a11123d6d07511c11d4622886e88e87191476247418a120cd2388ceb308091c161f88a8a8deb41e445946bb812a023c1eb469d943621ca13dc54704f51a4e6f585a31bd91a262028e108cbb0acc1578db4879f0f3c375465b8a5244122e5cf3907810f7e2a383de88c31664853445f875219521bac4e516650d9608b86a48543010c22f428f89e2083c766820a847b141c23083d8843b01c4285822a83f303b453282ce83470cfc7a24151825e0d1c0ab4125844e02648ab40d385ca3e22058c42302ed018662e806117be1a24627819f034606440cc80b118ca034c5ff8295052e) (ReplayFast.packedGroup 6 0xb1416587930612381a3cfc1c5042e068c19d86b50db2180e12386031edd0c6e0d1833b038a0db40f181df03c20c6c70286d9031203b416487930612385a244c1a309121eba3bbc7770a2e1d823bec30b13351dde0dd87770efa1a8c3b1477d87f6145c3de477784d2178c1fe87dd0f810036006869718151dd60de8f4d01c23c7a3b9c42307911dbe1c1826c8817063c75f41bb8ede1d8c0e281a3004600540dd879b06c201e43ba87e50f6e085c01184c303c20f5c69541bb8ede06ec0d1840b06ae1dcc0e281bb0eea1fcc3f287b708ba1b743688f611032406c1fd881a8eeb0fc40dd477387e22092205c76f03760fc40d183630eaa1edc3cf88250fe6102c40c476f83761df41f88269103d06ee0dd877d04d21dda0ddc7730ed21f9c3bc876f0efa1ddc3f181bb1ee61dd23f1c7610ed218c40d187e306ae1d9a3b9c7690fce1de40d1875f06c61d541cb87728fcf1dbc56c83ed0ee91f8e0d1833b038a085c7e8837e8fbb145c41e47db809e3dfa3ebc6451f591d4e04e802882ff10347df84751d81056e098875302b605fa000c001001603423eac5d30be51f3e03290e489fb187430785b689f711bc250818d1f7d129627e84a509f51f360158bc680bb13a47b84017802e01723a4c0170e91175e00b85d6828b005c0a247cb802e3baa3e1c0171f15162600b858881ab005c06a47bb802e3daa07ac01701e91ee600b8caa8307005c0c147a7802e40e23cec017206d1e1e00b88e68f07005c830477b802e431a399c01721ed1c6e00b8f768d87005c7d046af802e3fea2e0c0171e1114ae00b8f2c89d7005c77140f7802e03da07fc01701fd00a600b8028898f005c263448d898a12dc26184bd0f0d12261ae87c6890f08cc688411b8366046a242c3ed104211443c142638332098a012c1af004911e60db838088bb18c43d3428f80a20a3a1f0c2fb10e50f3e0dd83e084ef03f413b435f86b213aa190c52b079d026e00b823b038a026a18acc790ca90c061bb88c085fb06a486d4241813a444211fc2e520d5068e0e282410346085c0f0823f062a454469341a38602068c17e826b08fe1ef41fd8760862b09ac180c3010f820d7c1fc87bc860308fc0f081c50482085c0ee8ddb03be382418080a309a62a5c65642cd826e1aba120c1e303c20bf479882410ece068c23f83fb0fd509060d181e303c20bf4798826b08fe0c5211fc1a303c6078417e8f31047e11fc1668241067a09ac18a4241864208fc0d182fd08fe09ac120432184ce08fa166c1a305fa11fc3de82cd047d0c6604a86ea862b1fb41fc87ea84831fec1fc87f6847f0c541908319067a11742448137036e0714042836d03c6077c11f82410ef61f0c31b82eb07021b940c480ed01de1ea423087b888bb0c5418c833d05fa0c0432081a30f7615fc23c431986420c641af83fb0fed0d7e17e847f03450c8618c83150faa1da218ac1e303c20bf4798831504821fba18ac1e303c20bf47988315047e1dfa18cc26906010c560d181e303c20bf479883190c6a0c5218cc35f03c6078417e8f310ece0c0419083190fad0d7e0d181e303c20bf479882e305d60d7c3f0431983c6078417e8f3103be11843f383190c82068c0ee87850fc222342ae879c86430c640f181e105fa3cc43b381b10602077417482690fc20e043b686e08633068c0f181e105fa3cc4228831588fe1faa180c2fd03463f643b1424185fa078c0ee857306160ada11fc1a303c6077406f83008347068c0ee81e10ff21e520d1c23f03c6078417e8f31038a008c00a824103461d843e5876700f2085c69341a38482068c0f181e105fa3cc419087af090a06b40f181e105fa3cc43d5812f04d61f0418a8f430f761b942e686db08b90906133823f03c6078417e8f31038a008c00a87610ece01e4120423f847e028c0d182fd0046005403c847b1aa10c563218f7a8483085c246423f847e090419f83430f5d09060f181e105fa3cc411f84850fc108fe87981a283f31f8409787988347068c19087bd047e121c3ca81af03c6078417e8f310f5604bc0e2836d03ba121418983150f5e3c443e7877b0f8618d422885c105c60bd43d485850eda07e4120871a847f0c843de823f059b09ac1fc87c0847f0c843de8795035e078c0f082fd1e621eac09781a30046005403c87330f9a34d40e2823f0ec20214243836d06321b0c3d482cd0c7a09a43d746c3890e07141b681e303be11843dc82690f5e18f47e780af0dba1b0c3e147cd802a008c03c81df1a2d068e0d1832104ce09a4399c7610f7a0ffc3e041a386421ef4399832103c6078417e8f31038a07743e680a304d61ebc3ca87c1090a14740d18ddb0dba1ab4123808b21fe32b23e6c1e303c20bf479881c50f5e1e543b08485025e02147e78f3f0db91d8e0e2823b04d91cce19081e303c20bf479887aa8b8307740f182fd0afe0ada246c1e10686349a190c1dd03c21fe217ec3210a2e0c8417e81e303c21ffc246833d06921fc401387a4891b0bf43ff832103ba078424682e305ee0c2418587df0f2620fc0d9863722161b843b687e310723d3c3fc448d83c60714190848d042e077415b857903ba078c15b82b50fe217043ef82fd0ffe20fc17384291c85123617e87ff03c6077c0f08e091c32387416187df015e3cac41f82eb0f250e3e3eb80af0fdd0c8617e81e303ba))) (q (q (ReplayFast.packedGroup 6 0x66e0eb8b0d07a21094584802f0589061e1e88b3708462c7a091c19b030e0f44165849103f206941e88493024624c408984608247075c0688b8d08aa048a068c3d10832108c62d8ba116fe02d421a802d02260342165c19b030e075c1e882cb089e122c25384190846316c5d08b7f016a10d401680d181a22f2433985bf063d129e0cd81870596113c0eb8b8d0247048c617448b89220f42165c1a507a2123c24982cb125a044c245849185561094617448b87a211865b78b7e85970694249849508a210720d2c1a1032640ba0c3c19b034a061c0eb83d1084a2e3401682c596b22eec2d18b5e830f0b140c381d7059600b426a87230d2a1cb42458562883b0fb449042cb96ba00ac08982cb0ca21cd42cf8b58858b075c1e8841d08320b145c684d5175e11560898b6a858b0f4420c81d7171a0b141e8841d0926106424a84550226118222ac493092a1154230c5cb16c1115626a80b381664082162c3d10926106481f84950b962ea20c3c1d707a2129c16285470a8a11542308113175e124420c8186892311542308113005a2c8c5878b5888c3124c2488b6288ab0f4420e829117b90c4e089859083f3075c308861f0b6a118408981f8859b00b45af41f987a2048c2118b8c834b184430f81a50af216d20d2c1a1091e124c0c9902f1e0d066e0c981a1059a2c6c0eb8b89034a066c18981f90b150c4e0168be90626199433a83a3162a2fb21d1c41907a10c4e016831f0d4a2eb2166c2cd16cd048e5ac812308aa2eaa166c3d1084a2fa20ebcb3b0422066c0d281d70342064c1668bed0b162c6c01581f9016a034433985bf0d4a1f340218bac859b08440eb83d108322fa210cc1170431075e189821116b22fe41d183130c3e084430885b7091e2cec0eb8111127a12541f6892883af075c106880083af2d641898b37099a2eec59d861f042218442db82cd074606840fb81d705be10041ee84b7072215144d78b470e62143c34543dd8a8e0b0c8298eb7135d0b361d18313042218440c9861f09220e34133835104ba09a419d82ad16b216dc59d83dd059a07e410c42cd90a223b449b88e312020b344a043dd86263cea1d1c21120650c4e5ac83d10836084459d861908460e8c5f48313163e305c08a8c0d015a0f72261c54503b112de2498491162e3bc4593448b8b462d6222ac659063d0e8e1e88423183d0c7e0168b8e80ab13fc18f80450746015422a4489804208b2230c3d1084e2db21c7c84d1096112c428431f972a10d427f431b884e0f42189cb6b00562c7a165cb95162a2d72164c2c3017108660d281a10326066c10c40038626000a162c5450a8e2e5481f8b868433162c596811116e907e608981151635074e073882e837709ac39541ad8cce1f32056c043008a02b20d5c00f1771061e2a28547182e40fc5eb4157810e3e0a099c4711d39042e80a88c306822312075c2f50f0221e416e860b0d6102de24b911881130abc10c407980f224a4225892080f31134821401582221642006c1a3067607143bb80b70ef20d743cd83610ed21d9c3af8761035a04bc00686d90dca3ad47b7400d838a03ac044808b016e068c3bb877906c21d7c3cd8767025e1d8410b835d0ed206b4011801500f21d6419d81e303ba074c0f0868319fa348c0a9802f01660032075c0b703461ddc3bc835d0ec20d843af879b0ece04bc0e282170ed206b419d836d0f3e03ac171830905ee0de43ae87650dba03b435681890c0e091a075c0b703461ddc3bc83610ebe1e6c3b3812f06ba1d843cf81c5042e1da40d6836d03c6077c0f080eb0eca042c7028bcb1c2e0b240c4410b838a0db40ef81e10216062416582c51c0d042e0ef81e1174a0b0c5e640eb816e068c3bb877906c21d7c3cd8767025e0d743b0879f0ed206b40e2836d03c6077c23082d90ee203ac2458188816f1ddc0e281bb03460cec011801502660d743cd836100f206ac05b87950f2e085c08587b50dba1ab477e87a1026f19043a5410b83460d8431b87a306161f4a05bc777034604cc1ae879b06c2008c00a8079035604dc0e280850676131425b84c3097a02dc3d5812f02161ad436c86e50f6a0de42fe85ff0c6e0c7c12487c5058602bc3d4410b8f361eac09781a306ba0d8409b868303460cec0ab40b78eee068c099835d0f360d84011801500f206ac09b80b703f21b9408581310fd20fec0c387ea83f3068c19d87b51f9e0de431b87eb0fde0e3c3d882e50efd042e0e2808503460cec1b686830cde054c39f80cd007e062408590cf0efd02de0d1813306ba0d84011801500f204dc0e2808506760db40f181dd03c2085c0978cfd1a462d043cf84d30d0619bc0c481530e7e02dc0859020835704dc0e2808506da078c0ef81e1091207e43f082170f3e2d046918d1103120b2c075874f0fb104de0db81ab0f3104ce3bb81a3026606dc0d587ff06b61e92099c777034604cc3f8875506ae0d4441887a502621ffc0d1833b1f1e068c19d81dd03be0de409ac2e3042504ce3bb87c7038a02140d18217063604bc09a813702661e94418835b0ffe1d8c3ad866b0cda1ab437182470bfe2fba3adc1a306b61ffc0e282170eb6021419d81d3203620e47e786dd0dbe1ab43548243014a08e4016804300190c6e0e28217010a1e7c01f81c506da078c0ef818901d60c6c3a787de8637077c0f0831b01da) (ReplayFast.packedGroup 6 0x1d1a07ec0fd050d04ce3218132832707dc0c941838346060a458c3f107f63f2c492844f159520fe42889d88f6f20fc4e9471f84d600343db42dd85ba1c7c07b446b88da1064235407987da01e23ddc71f0f7522be564891f05d62a12456c2eb05ce23e238bca490e2d22a649f82e514950316062812286670a1419948a783461aba446d0bd0a55220607f84448f6f14ac3db487991be280417589d48c0b1814094484990922352422c84513a921ce03a8077005120ee41d88d490a325641a68a0890970cfc4e647cf8baa1f3a424c8e50682234a422d0ab140520fe4a8834d13f520f606b80e5005120ee472834d117d20e64f4834d129920de88085f286f718dc1bd4831806a19aa292c5250a4e005a247c7c3091d20b689189e689fb1494293801709f920ae618882a832700f40c9482ba1b214aa412c1610ac5208e4f489cf129a0e5c4f04821839a02aa40bc27d0661198e7228cbd1bce198c726411b8236205a3c0cb3d0f01205e47a88171481046e076811a90370d8c17cc27d05f11ffe31b88ea864f0d8c19387fe9033131c3b4c5950ed101ce03987c3028e0d8a40bc0ef02351fde3fb82370fee08cc71346258c2618942a0469b89ca1a6c63847e58fca08cc11b8e08902b38741198de6902303fc01a83c8901318347e1480594563842401c4b9077920061b187ff84fa0ce23fdc2331a5d1fc626787f08ff31fe464c823519391fe6119823719591fde6fa8de08fe7058419283628fe300b483147ef9a1208dc6a7448f891e0d8a3f6cd25046a34f200ac02b00291fae01a80808fd30ec401447e786c60a342ef47e59ba608d46ea47dd8a1208a23ecc7d90fba25a41a289808fc7142409447e1846e34f23efc2950bbd12c668082331a490e7e114822709620e7a3eec33d069625d23edc10b119d1f661a4834f068629723e5c7cb150a0d1452947cf8c8217ca3e5c34b067a299a3e3c7c5123a23c4173890483f307e40d382bc8f8b28a417282eb14711f0608a8117191d1d8618482ba8ebb1d843ae47bda1ce0d8a3dbc50d098d1e7e3cf83628ec70ce42ec87628f6300c43e7439f80220e7a3d7c27d06c51eae033908320451ea614682a301951e9606d80288d7b1af480e47a38bb20ce23cbc6150f2d0ca619483168f3f0a3419c479b80ea1f2a3ccc21d06311e5628487948f2f14342c945df8bbe41fa3aac1690ea9086610c80808e7f006439f431b82c2086418d800f00f91e5619582288f2735ac2d28d6c8f0306fc0ba475f8bd61d7a2a1c543031e42bc25c81d6864f185419382dc8b6f0bec00b85b68eff0f6c1b147798b1e0bec7ff42f985f23d923bbc0cb005118163028595098d1dc633a8aa88ed30ebc27946618cc201623b3c0330e751c5e516871715411d960da88448ec7177426347619e0a31cc08a8c848ebf17b4094475d9e0a31f23adcd450b4635222cbc5171fc5030e06181710859164e2cb8593098d0e3e456838e8eb30514235474f87f21d3a3aac01300fa041c10c45078a0e04a23a7c3fb11451cfe010810686530ca4091471785d2242a339c34f122119c633981170ce1122e027848a814301ac050470392fa0d0c52c46d98db21c0c74085a71cf51c0e2d285a91cf91b667278e4d0b46392235ac881068a223a1efc5a5099a0f7a313c6270c2a3ffa358c0670ed6089a352cca71b0e044c708467594620ba448845fd8bfa354a339cc93022a332232ec11702221972338c1111b6919be65e912b1c9119b665781111b2919ae03290ba8ccb1064663465983ee00f409180f703ad189e2b9863f0be5187e0cb818f02ed186630a860b0b6d1806308860112ed18461a583491315181e01a807c8c030d3c54245ff808613945bc45fd8b4a35522e5ca0b11d20bac50b458b843201f22b5c0bf0051158e05480a70245155626984cb1a19143e432886105ce21ba27fc423057d13be0608106898b40ac47b856a896f2a3c1728a3c894f1354619449581fe110a249c32f045912468898886845f0cbc117448f828e050c014448b887e3e6a07dc6af0155035607d81bd01aa0482075c27d06a203aa233c5c108c3026c12d44558496087221ac04d0092048a20ec4cd1d5d0f2e1f783ca830317241a381808837070409f835302e50f5e1eb89e50a2227a21ebc5150a2e2b1a1e8c3d707aa141c23443a38b1a16f21b2c3650746045c0898d788747326c08a8c8c86cb283c650431f89a607a202ac0550fb5017602a805c86370154415431780aa119a165c0550c010b1602a831681ab015406a421980aa43c20fcc0552299075e02a8ea0834f01542aa41a580aa20b20d0c0551fbd030e02a80c28337015438b419380aa13ba05dc055017504a602a8626824701540d340d19d7a3e72056c0b715b501561e88055163e108c02a8b2d03362cda02ac12305c606940d081930252075c1e8848f092612540fc811700aa30bc21280d1083a24b202ac055200a02b45ac41f9834a048c02a802d05c60f4463484d50e46307c34b84250ca208645ba8001200906961e88423183e0f4420d812300aa00b418d8423182e06945b586650cea30320d2c2a106ca2eca02ac1d700aa2d741e88425171901560eb8b8d03ae2c340158b990246045c1d18b95181a19c433986570b7e1c0c15080548247048c5a88b771889061e3488eb31641048e0918187163e)) (q (ReplayFast.packedGroup 6 0x37f474c85010005119666488051be108b68008f0b045a176c23247f7930e29fc2648ab88b7f1fe402d85bf0d221fdc5d588a08ff71fec686490b940a0fe450040c5879603144ff43cf95ee2a7c4ff8af1133e3aec26441b9879e06e2445c3cf121606c44454a03846634c2485c3cf0372242a4dcc2331c45241e4da8c3713710d1e4aa8a03068e271a479c4771ddd234629387689167008420888808d3f1a7c68747658eda1b820dcc1b90ec920e642083f111b11dde3f384828e8723cc48341938326082a12ac7c30eed02960db8f2f0149028612a80a08c9342d41fd88568c470eac45945b78cce002c02c40af815e16da25bc8d1096d000e11880028b2b17ec311409d813a3e521d7c595075d0e8e32483a28447025c111435586aa1d0a2a1c1970a85096628282588ad7078c2b54833801a09ac41947a1801a09ac3d0481f801a09ac40f478f801a09ac3c7480d801a09ac4064073803201ca3b6c2e90ed916de2c785b68cb3077c32c46118c2220e240cc40f103128e610988f18b420f1a180c8f10601234617588d0945b0eb40b24467850a119a0ced05d033a3f5a514c1ff08c128867798a16865b0cb409449219242266250dc1ff04d9096612c90ae942f285c1fc83fb10d9285e43583fd13fd283e0ff88da892718342494241840a040412049d38b26131c38d8207075613ca3d3c5930f4d22ae4e98e5c914b39b473285a31cd511062d08212875f0ebc2204857a22a215c442833f10b914d637086c1059d0a2e29a828a8a5f0eac29783e2913b1bac1f2852f0775187e30f807a828b0514241462387c60f94024862282b7100c0ad46fb8df6113c44e83fd07e22b7244ec8b907de229237dc6fb07fa0fc456646fb91560fbc44e45d79be239f470890ad199110e6227858301de1bec21c45878c1a30ea0b2c58707d105160a285d681e303c40f440d982ca036244acea507fa0fe444a490192020f0a451cea307f22eda3a9cf551d9216823a7c74f0ea50d365408ac7069a2622450cdf10b4637da444cac715860fcc5584753911222841f788a28e3b147438e458781321d4a0b3ca43149a161c576415f82ce057c0914a0b8b4644a24bdc4e506f925d644d83fd158d1bfe37f90968667068c19983310b8225d2233c28308cd1a7e2d18d0c8a6b14d40fc40478d3e011a249c6150c3a1884302448980da124a196c509065a122416545d78bae11b241bc641106d146602184e50a3121164bd88449347169c2d48d7292f7268c551834f12f5268e1a583491345257e28b856489d713ac2f94491a1a21242462c5df043a1c02339c67312be2312339c3490ce527ee1748a20892312444fd864d0a821d2c6ad8d5708de44ea461c7cb139e270c1a089e88c03180446146c3852a1b0a4fdc49113f309ac7b9807e8923266c24849cd855e084a3aac07f00fa00643aa499791ca42fc4ed4949917e0b944a44985950a247c1728a3a915322a45514925924a237a4b9ca0315460cf4538495f8696233a49fc32d139924964ea82e513712236135800d11191f8e81487e318711f167f48a7e8f772264175884686030c044af88c505d225fa248c4910f8a3562248c213124a0f2413487c7006609ac40487bb092224ce294915c924b1f14729449189223fa47e482eb132e211a248c49114fd240e1d683210f0d23c61a783490ee1223e432886f05d6210235ac6b50696223c19e888482bb210c1fd871681b303640ae8055005120564c288148f8b09a447883c913363c1c84888db0f8923ee499893f08962512478c21304d634fc728803317f91fd63fa8911068a23ea3e2c7c511e20b9c48e45199e2a13da0f5c51903d51f6e85a810b08a22492085c10b0fb6244419f8902924b25cc49249e1884a12824efd0df19c5274e72f85a31cc1171e768807e85e70bcc2e38722939b14242f04093812620821dac3b9076903d601b80f49397193c3a549c1870e1e5409449af8762014a111c22304b526b67b38286935705ac03f43b591b60ed41db84ed05bd2666299899889170b6c24582d8934f34b411a8d4e926f24dc11b82331c49266604f825a932f0fd4489499584d641123a4c2210e911fd61a5833d1205110e22087f508850176094805d0b35263e2c982da930b08d411b8dd89307246c289891e92eb065c12d44b3870e0e143ca84b30e6e3ab409482d7065125c6060828a8fc31f84680496995f6113c57547a581d21e923adc75b1a9524f612790ec926f377c11a8df092631c6c18c492d8396192c1c64381946e0e0475d8af6924b249452d8347155122c629d8e7a91130ff487047058e0a0fec1f688888e0b1c14445438f91620e3a409c4cf09ca204a3a4c09b0f19196e32d85408a0f140c3a483ab0a0d24964b9897e924714cc88249219e4a3af22ecc1950bb1240675e8f388b6b188430985b491ef05a40b0812291eb0dcc0608fba8f2f18743cb40c587da27ba060c0c101891c0e89387032125114e32484528a0f0f4c281c5030a0d23b638d865491cf277c46b844f13cd1bb6376821c91a7132456848cd87da40ea42cc47d10b1230e41c89ce8ddb3ed437647af857e1ebc15d42719e4a118c13848c19306261a459c71b07d11eb62c987ba882f10cc217846f082d1e763d68a048bb306340b9454384aa150a273c63709cd16662cc879c866717641994287835e) (ReplayFast.packedGroup 6 0x29c2b180bb01ce1ec412f86b1041e073486880a317e63d047bc81070c1a104c7d18425079204ac4d483d910450ec61518054867f18e4502432d9e36118c241428b986e26720b9c3c907ad02de1e38ec280bb019c7ce405580ba0a3402a80b7090217e205bc05500ba084405b828d03c63e4c12f820f224a0f6c181830b05ee0b8c8688145079205cc196867b043a0c641358a8d0bf2423423a8419051601e6868826b210a263403c83ef11a50cb62fc870b211a1064145cf27100e13aa0b9d0d11f26232459e83db04d6028c3f785d70eee0c640b9821d1d763c3478e4145861643441358145105a19ec3cc88a2828b1fbc0a240b7a1a20c0c02a8f9311920f6c02e828d04de0c2c17b82e304d617e45da8f37065a0f2480f8831006a0c640408067066e2a342a780b705160fb419f4381926e1dda196c05500ba0a3417b8211176a3cdc2f9860d0c5243441818f9307b60c2c135825f014e0cb4783882d02fe1fdc1fc907c865b09ac0a288a3126e45747ce430586922a32145c38121ae14d43c5417384d6241c0b983f9148105ce868826b13aa280446f87650701051613580c393ca0fe44f140838762166a02ac05d051a078c181830b05ee0844135825f0186194c04181bf028a029c06088730e820f1c02a83ad027e0a2a0a2c1bf02e5020e061821105ee0c2c181805d051a097c107874107920f1c135865303c643448468145224a2cf40418483060a0cb430a846b043a19ec067432d8906446c385867b043a0cb430b846a860b09ac05184650fde21141fc86ba81070f1c1358653085a03242ac843b060a398c0418f4a860b09ac32985071ac505161ce90d101522fcc5da901f0432291c21e83af028a10b2061cf4f04220bdc185830300ba0a3412f820f0185042e2ed8aa9069e25fa061cf410c1a3e8c0e681e321a211bc182912521f21d041e383c9073a106407d8445050608a4242867b01863c74085844f0f6d030e410808f21f20f54061436988321112182cfa308de3d04307860b04d61d041e4839d203e20c4040831900ce0cdc23e80c39e82183c18c84850c5209ac86880a301861fe41828369022616fc49483ef12810da65158d7a8187030c48c83ef06d1121613580a308ca11f619f83ef10510f663fc8305152e37ba0b9cb3d02e50f3e23e889e83c3328c0898d80810713a404141d59502262455d8397158d030e4f989d1129e0e5c4f5405d84220af418582f7018601741e4874107b61d7c7c988510caa10ec217411b897e3b7a02ec0c304be084415e833b06060c2c17b82e303c217b41b0835907b61d7c2f58f93090a017406780b70caa11d4868826b02360ea40aac5152109046e86888c904d642446bf8a3d20f60fe43fb40b7a1a22324135854f151a02dc1bc86e50d0626445df8a6907de29b2067d0d104d620b406291430e15017602e805f92de08746b0405d9f2609ac0628655063211d4135890b1d760314868866b0752017425f83d900be033c1e786e913ad033e483822f07f2255446f87bf13aa0554067811b03aa08fa335c99d0dd2278a242d0d104d6029c3788bf3176a0e7c3758107087e0f1c45141e1857a19ac59e9125057a434420c87a903c21d440df8fcd1f4e228418b839d01f61ddc4b79139090a20ca3bbc26b01891d461b188c50905078659e826b1e823d3c410860b06c60ce40f086af073a0f5a335d0d1014e02a401a866b02e244d45f98bb5073e1eac08388030eee182c7a0439f806a19ac2b140c3841e097c108830306160bdc17189b10ea20e7c1e482bd06c2030c3f348d38c76234a3f3cb3d07d60af41ac83610676434413587e7043a04947698d6f0a9e02dc29d83ce8fcf028c6b4854b15361fec68584cb152e121a2a5d0d104d603141d4870a886702dc2a540c3a1a2029c0548bf3006a030c10c439f886624fc3a88211057a0d644d8825f06060c2c17b839f224a43441b083eb11920d6419d82e304d610b421d899d06f21b943418d691e0e20b47df8a9b130e35fc08981588ea326c412f8211057a0c0c18582f70e8225b43f383c8816f02dc3a88a8c8fcf09ac7d186530f022cf41cd842d0876358c1b1821d0fce1e8c283496d92da0f22523c04f020d25b605480a7057a434401a906f0ac60154061c0c312da10b249fc211057a26c421980a9006a3b0c83784af0ac6015449f83ba936325e41e389b093df14ec2ff49b187d60f6c32a885092f30f1c3a0496d887a041a49fc43d0859246650283ef13e10da64d889bb13de27244fe85850a460da2453c4511de9165e868826b0b2d030e0618bb490071e6c07f80670f3d1aee86189d6867f0cfc35d896d067a25e235dc343069229522cdc0ff213d154e048809510061aea0d3d0d104d6246c1fc89188253069c49f8128821b04344ed41fd89ca07f221dc43b09da154c2cd415f82de229c0af4a438c1e185c2f94a41986e275a3a0c26b07ad098e8578741062d08be29d8dfe815b02b47ea406d80da098c284822e938b077c02880288ad315a4834871a933f31dc63d83df191503e60fb803d01f23c840eb433f93a2253c19f89c4931b264405b844b131926464c8899e947b3aec874498793120fe44c349a991fe3c6c3004229844e08a400c8802914337ec428c26b114520167aa82128bb721441a583491351140626584d11c05000e7158e791c72))))) (q (q (q (ReplayFast.packedGroup 6 0x13442a28ec70df21bcc34c873112be07ba05ace891d2a108c74b84191d2211ac05a8bb10e6a19443a28cdc88d7419473a44098d2a1cb434b802f0a8a1024765407b9d123a542128dc51d2601ec66e811308cf165c868826b1fc901ee74a8e8900f609ac86883db063210946e2847b1d2630f42a7407b9d123a54211807b20ca290a03dc035087601ec23f848c80f700d403d915d08f61d3a194c02308d506e60cb8328803b00742df40a19116125c0dc404980920282111c52d044501ce008807283c7078c23340d9806203622edc36f1381175e0df879a8b8b0fe446645bf801e28b21d2c6731075011e02383a48b6b0ff41f88aac8b3726441fc83ed13250fce52f83f314c115861a486628ab7085c1a18fc08ab3191c32d453f8466388229ac64d0cb5141e78188270a1913e607f908084eb325c6e8827509f236b213acdd105c614ec13a437586ea3c4c150448d891a01f227cc211041e13e46c142759b9a374413a8dad024e16ec2d48117128109d66e08cf904ea365c13580350e7509d664b826b001a14dc13a820d1b06374411981871b86371c67c805100d200d4009802884eb325c6c782751b0613e46e84275992e09a429b82111ba220246d684cb080a17a439086b918e20b0416182751b7608d427dd0d1080113e629d8d8f09d2370467c8035005a133c2ff80a30e7608cc6cb44e9899e00b402190c91f021a441fe8710891b45743a744698d6a21c21eac4e91271040608082d886e329bc1748a2283b71fd4424419988524432030c06103b501e6151821280c306443098ebf0a0e018427d83710522265427c819f0c360664310836f084210941cd80e70ab61114234807f21a20f54246901f126201e2283c6130322278427d837100c2067c3108421088a0c2478344fb89f216d21b8c4f9202e265427c803d03ee186c1b8861306de084c5c28425055a434474e85f501ce01843ed8c0289f310a40ed44eba112392a274caf505d22912261c62517091306868826b1306235a25fc4bf10d60fb443444bf87e20fec4f6425987c609641f244a38496084a194c19503320ca2248c6450921128638b83f909891256868826b0a9e2a3417580ac80f301e4546420b8416006424a449183960e32242c69f1a1111f611b8d1688f314ec6f544638a76395a170c463043e09f430e861705c111ae26385c10445118e0108011043e118215cc28f1ea908c626a8b3480ab34ec23c8d9d05723794720846b1c16139465d84cf08c638cc02a853709ee1ca434c8237207901567208cbb08f2367415c8de508d6382c01684631c6600c40218055099e11f411d897b04621cec70d447d857211ac02a87b304d911e615c8de51c8211ac7058cbb0086133c2b084e517562ebc166868f0d22044c35c8eb31f7a13dc16785850a7e1afa02ace3b014611ac7058e4109ca0ae46f284cf17ca32ec016804300ae19a439484f906ea167402a8e2e830f133c0c3903c88d734ec15c846b041e0ada235c20f1c820ae465d82bb08c70ae46f2816b17561a5c333807f01460a8c717846300b50bee17d827885730ae423582748573084415c8e37084a38fa235c2111c5e11ac65d422b842208aa235c02b022208347208e0b09ca010c02c84659e263152231c1171c7510ee3208540886f42dc45987e887ef18341fb41eb89a607aa12dc20304b510ce100826c827b09b4128821281cb05e409e80e488571a4c2d485a71c05104e0ba82a302f1102e37a88b887230e4426144078b8a15dc2c443d991fe3c3430043d787ae434445f43d787b20f5a1f4c1b3089e160c1758bc087b30fa41ec885487d309ac0e689571ef214444ad43d987d2251c1ec895101de06c42038f9709463bcc56c846f031e252c4ad89530c621df44ac844f0b060bac23c86e1086e1bf44a7909707421d32203c3fd12ad0fa61ec895104ba252c4a683e9080e09844ab84c10dc21bf45a49096880f2564185899b12b10fa612e894b02120b8c175894908a625621ecc40712ae19347a08855129a0f641f483f1129d101e1ec894d07d20fbc4a743e98752101c20583e887b30f5c1ec894f0c1e3d041f8885487af0f5c4aa43d98c1e0f647a0885487b314a429980a30cfa3bcc4a543d787f20fec4ab826b10a90efe55f8c3715010cbe22881b5077e0462036c317065e01b4282905087ab43447a0870a8763087425843819abe179c6a6433f99d608cc673426584ca3d62196d0d104d610aa078c4d501e10a9e868826b21aa44b41728a3321a209ac86a82e51469072685188de81eb049c0e480f484e311bc20684fb09421854850422b841a12420afcf1719a100ee1ce803a828b0c2c02a41078c6a0cfa072c1a3107902ee11582270a12416a02ac05501760a8c8928b3d01ae02ec02a80e505460a9c33d825f167a068c14880db01d21abc4108107084a0cb41e487370289041e151825f05220a9c33d82711ac5039605d80550546068c13580db01d21abc41080e5084a0f2406140e58546036c0d180e90d5e20840678d6881af06fc0bc80d701ca057a05dc05501ce015405480a701761ec41d8829104be1dac358856307aa0c0c15382f700620b8c868826b17e60204083806907ae3d241e48381084a17e43ed84331de90f5e02a803101020ec41ea826b0e82290c8ae88a287ab01543d88303054e0a4417b83b1039a) (q (ReplayFast.packedGroup 6 0xa866a982371a1902d608980b4800f045c2d382c305e21b1c36686b70cce001c150424789ce1acc12344bf85d619d225ac5910cc91286868826b094104de09b81ba867b020439f8218800b35140028e5c84f712fc4998a16800b394c25a839f1d860f1c1e48005042635142a98e5c800b0f247338cc304d6028c133820d1c1a1394265853b18aa17fc390800500561adc004829b084a0acc1568e2d09d639a42fc8e4904f6281c19e8aa6805f00bc8334625898a0dce1f7837284e30f24211849c837b11bc13840e1837a038480346219962045465b4175907a05d230fca7907e2221a2c5c07501ee18a2234c34b08d20fec4b9454b814e018c30f45318c4a05a42c5422d80e208b479244ef8a623512085c10b107d0aa60158c7e83b31ac434f41ad8c4210b205dc6fb0175061e7398e7911e62b7a05dc6c9124e0fc442740b98f2e0b6a02bc6bd0171013e8108697001606b2004ccef1b4200246bc8da908461bc413a400999de368426c8ec3078e33bc0c3899b0072369c0048da500d2407c7a7854b00f900266d5853b030e132c1068d85080a1c9c333872119221a6c16090770476139402181270072002439d8d91046a367c8328da8801307746488dab0146029c05480570012013c6c881d9046a367c15482950a8e3662027c0672046411c3d581a10176013c40884ee830f32446d5853b1af233bc01a81871b46084c2a98da4830f061c3f8823301461cec6c846f383ba13f627e8b568de30794378855d057d1bc63788da48aa700d4034805109e2077c80f807d0afa1f0c054855304be1962112c10d028e11cc26382251ef91ba64f888d905d6274235fc20d05b11ad60db81b111a91ac647782eb13f51a7e5138a5a87eb0fd41b9468d86960cf41758a768d0f0b8c2dd45ef8f0e17ba102c16300ee01d407b85628203081408040e5837e3e1c0d1887301ca05ea301c361090242e22cfc12f042e180a255c82b087502d626680b4894f168c01784a716be1a54255872d0b3d19de868826b12c6232c172897c87a33bb41e846698a0e005a304c2a50859181663a823718fd14c6298866881a721bc43080d310d5175e08986768b8300b44b542cb85760d5c16542d785ae048a113c24d044d15f605385d68a5709ac006852a8adb08ec0e285c0849f093c39b45658a1a181201fc03f2021139e01f8686831300fc0c444b7807e182216ec03f0d190b462b6857d0e35074e2b582dc833f0c2c31340d3908211440da80d30e26126208cc14103a5034e01f80d30b0a0ba4076863508a206d433c86c10e7a046416785ad019a09bc2ae813906ba0d6c1a8826904ba21c41eb886310da217c14385c90e2a067a069c58505d203b431a8451036a219425b869f0cf21b0439e80d302320b3c16884e7211e010c0158547099a159483887348d3f21943708458896f0ba4228909d07ae039c3748f3506761c4c360873d096d184e86888de89ab0f1c0dd427184e218343058612881313542044693812a175c7d3467d88ee400a32fd1010cbd19ce20189648cd711f467d425384a609b2334cc77191631cc6448c7b07ba31f2298cd3319de35245c08d4a80f30ab403c425b84da14c412d403d807a25c2329c03d106901b601e806c863700f418d44b3807a12ca06bc03d01ad098e01e8262825300f40944639807a1d522c5c03d0b15030601e80c08baf00f42eb4629807a23da281c03d0a05181601e860483f300f40fc4625807a2092310c03d0ebd086601e8218886b00f421a4563807a158a18bc03d062d0b2e01e82ca83af00f40eb41a5807a06920cdc03d0335048e01e81228c3704c462646139f7e103487d40d9807a036227bc26f0aba033409c410d8fb20432069c1b301a504361eb884b021906ee0dd88a2898706a484a44b7859e139c137855d027111962c68fbe87630ec46a0444990520ff442b442b8f8602c215ec5a11d923ce209cc139057909667da821d04b101366788db11b5e01341cfc03517f901366d88daf1b6e10642118c931b6609d4268804d1b0e36e429d84e520ee13dc11d8721043a0e446c9404d807a36bc6d88db719e2108c0d18069006a0e7c07b80ff21a2083402684ef0579051601e814486df343c11b8d5483db09bc866419f86da1c720c8c42b103a37a20bcc5a504e90486224878880c310940bc403d8986186c090821103da2c2c01e8b9d09ca01845ad80430146119402b4121833e064430d80610242184c80c836f0c410dce25b874312510dbe1b9836f02bb1c5c0ae83f904d61312310cb190c3601845b2802b17ea00f426180a3099627ba0f6c61b00c200f426180a3160e188401e84e5099e07b45b886908c4328ac597461b9dce130a309c61303223afa2fac237046a35da249c493110117a602187cd0b463c4c20e45bf846a34c22dbc44b093115160199046891b085c82a446b9992179c67144578a8e3b3a1f9c3f3046e26e21f9cddd046a37ba189c3f314c5092628e824883df07bc68684571ace35bc212842319ee35cc6b584d1191200ac18985a71d61115e20c8d6e83df35bc2468d6f0a8a16fc67b81e500f611ac22b8f250ff616dc0f745bf884a35ba062c0c504d612fa2dbc4d3081235aa2a2c4231ae5123620c8d6688f7019c39c40b5805e129c81085b70d2d01ee7448e9500f610946e2407b9aca3a4c03d80b488d7) (ReplayFast.packedGroup 6 0x34244098d1c883b168c20e44039d561e8a1fac90504ca23f21efc5390bca12da1e2c5bf1aa90ef63ef836283930ffc0e443958c960e52027c4d30226013c6054175837e065c047809102e90e9e0d986ff17790e961fd8ac287331424244432f8fde30e449b43079406343a182c6710cdd081e40b810c82b70314182859a820f2b141758a8081e74344135907c815f434447080f3020e02bc50282eb1442275a057c0f305c602bc0a790d111c2056c4eb82e5137615e42c78ffd073227fa0adc10710da0fec1834107815e041c4ff814f04ce0e62083c0f3020e1bdc5024107a1a22384175815a81e703cc56c80af029e0cbc03f810713ee4344470877d140a113c5038d6908de27f41cb8206865f1df4502810713ee4344470844f0b3e4344470810713ee15741f482079de6275a079c9ff015e053c1cc8267142d02be1eb80f3140a02bc8a589d6815f43441eb832f0c06281c31888e1036603cc50282e305ca26ec05789c906820dfc3728715020e27dc3ab89ff089a1d1a057c357003e09f486582071d521774057432f81e628141eb83bd0eae27fa079c3d701e63d3c4ff40f381e6180c50340f38c6a434447081b5020e27dc07783a70e321b9c22c89d706b60e944dd82e901e60cbc27b80c6874b434447083a70e321b9c22c89d70e1e1c1c07589c9074a3d7c4fe43a5820e27dc86888e1074e1c4c38c86e708b2275c3c2860b0dfa3fd4201867c8733275c08389f721a223842268f2307320ef2183cef313fd041e08383de82b7099c4eb4107820e030c1d281079e9e0f5c0838a07060e275c0ad89bb05ca0ef44ff839707e9056e0838a0707ae0c1c4eb8f590dca1b6c082815b140a11941e2415b820e281c1eb830713ae3d64372871505fa0bac4ff81bd1d92056c4fe43f5837a27f21e2cec90ce627f2183cef30606041c50389ff07ae0c1c50282fd0e1e1b44389873d0d8219e4084879d0c5e0f144dd845b059e161417480cd04de16b42ae83f502710f162258ecc860f16342bc864b060e16e2083c1070c7e15cc1e289d7060e454a1e2c5730c7e0f144ff915305c60ef21e2c5731695041e0838ad913fd041e50283d7020e0f1222dc2e909850f1623489bb078a1c3c38c87070dce11644eb80eb0b2227244fe812f0b9a116c2018ec8878b11441e2446985d211440d4800504220f141de871313ae0d743b6444b84de09f47fc89c887eb26b41a889c8877b30dc1de89f7089a0f7a1dec3bd13c90f7e86888e0877b125c1d2c3c707520312079c0f30d8a16da1ccc9d70e061aec1718399213626ec17387d314090e66171819507323bfc470439985d60b9450283e113750e161c2826c872b16242de42c9819a0cec037422b89961462078c5a301e1031e22580c71e5216da0c3c2110cf505b652282e51271001e6aa80071a9d037e031853704d20834115821102da061c1fa80df055a0abc14a899f099612cc27a83df19d22e0468e40df87ea018c29b86f3072a31dc63f84cb080a1c8439286b70e5a0b2464580df07310b2614e841f18f60b24641439998fe322c2d28bb102160e646414395897a132c1d283bd0d360e5408882e905ca09d402685e715510e562658519005609d402685a50bce0e521decd211a2e33a42d285e702220e56085839512890e9614e84f508d2345c6748111077a43441d244f59a2633b4088802b0a3112f6159829b099612cc06f84bb9a2e0f7c69a40df8b4a179c06f8a0915521a34172801f14a112ce690805508d30b0c34d40df8b4a179c08580df12890fd603181ee877b108c0bd4399883205ea005c00b0e4213d21c8c21d1a8109ee2d18004830f0844130822b041a018c29b8d151a82087469281870846351a0c3cd4b1a92139426584050e420e446a184191a8d05b611581f30afe197c20c826b001a10ec361883680c705b4301822b04d600cc03e806922021cec1de860f0a1a19340b68fdb00c61bbc006821109760e6482284d9041a09cc09383f50b32263c14a838f04f61c14234818687eb09ac25983f504d644047e5838f0ed21c7c2b788aa877b09ac019873b02da44047ed807d00c601a437781ab042212ec1cc85410a4e08ac0f9871f04e6171c2b783c7077a223414a827b1f961c1423486d8897709ac00684fc89670fd4002447b8422266a081c103135d0dd612584b2863712bc25d422780220dd208fc4bd023d06e601a847a80d701ac113401d831606e200dc01b0039098e15682af04e9020e868878e80db062c036407382d20c6a011c02300e5003e00780828247098c09140d781ae415a25dc4bb0c450fd642183f50e2d17f601e81388b3f051400245918ba611d43eb43c1812a0ea47a48f470782154e80f912482ff16340bf44e182260022255ca9b0962044419f441180ce43ba1bac02100ce1182179c26b001a12aa104c6210412044c00242098222188208fc4af097208244c7411d823a047c09142d389ae154429542318d5a1b442cf41fd912a224c39541658c6e18cc4eb405b90fa1dec2088164808324dc39d87ee800f354c2668d3d0aba17f40038d03056e09bc63f8117046200b41669005175e1a5c34a869105e6138402086670d963acc02d82f122b206dc16985571e85001e0038c7f009a34f46a984cd00560dd475c40079a7a0a6c69a8c7f000e3ae2005c6b70d720b0c5c1800b03f9))) (q (q (ReplayFast.packedGroup 6 0x29c2087c12d04d60d04172810f136504b61358a5707f22962087c2e50a262892012c2af02e6084413390d104d60cec0f28363004a06540a5810f025a15141de87bd0372186428984c4825b43441358911132e250c46788f920920b9c36f89450d5218648438238821f00940a58195014e05cc13390d104d60cec0f2812d132e05b412f81a9021e085402e82390a1a1a9c35586ad0dc640d41968a10821f099c0b9816d21a20ab4157821106760ef43de810f0c320ce409883d482970654019821104ce411c3de8615041a0b6a096c2af02e60844133812d0a2616ec4de412da1a209ac2dd84c4804b099c1b182ad006605cc108833b03ba158c096814b091e086c080802504c60ce41d7826b0352054c34086df1eb20b1c4da8513145d0b1e0d481530cfe1c1c342826b058e3d4454c42c78c5a0dac1ef853b058e366a19cc26b041a05b40d481530d021b7c1968aa7146214ec6cd82c31b190cb61728f43149d0096012810f02db12f44c0410fa1a212fc4cb8115021e0b940b68a510c361bdc196410f84d62a9c5548a9d0a7a1bdc7f7832c804b0454135810f06720094868826b065a117428986f70989117637b89bc86730f5c289897c821f043c19c83af87ae144c33b43398c623e4210dd0d104d6086c486894311960e5c49a421ba1a206e42898911119e18ec10d41b987ae237446a839711c905ce108817306720e4480f81b8872302a426c82ad014e0abc01c81dd00ea05c40b080b7034a10b20dcc33902e613641068391052a0abc13390d103ba0d8c22e8831037210642b183c7176a02e43b183af148d1176135847b114a10521c8c27302e50ce612f839102e600e414a82ad167a449413381dd06720d8c0df878101f610640654339852a0abc59e83390c1618647a084f7000905ce1358172877743441358ae712762a7c1d38af686e7434413583bb098a0dcc1fc871686e70eec868826b098a43e41b943bb807e0b8c1dd88210122023c1fac20d04ee1e1a1ddc2e3224a077410681f30f4e0b7c13b861d092a240c32a43938dee00fa1b6cb3d224a035a1afcf1700290d063018466863b099c12f831d139e00fc4f391311caa3944102821d07ae1ffc4e1827d06be177c411431d84ce0f2401f8d3e848f1fac1e442179be6108c2128df7002a37c464e804d057e17a41078dd4802b39c400a812f83de0e7c03d40159ce2333473f8419084639dc74084d1025e01340a28e4d0db20052097c12f1ce1051e212804c8287044c026412f884a39fa04bc00509621c2a046c447000a12c4473404b801a1d647ab8520808f044c28c403fa1a2012c29282e30b9641b40e2851d063a0d044578603007e025c0ce82c1120a25dc0d48a53042e04bc046826f0b561b5436b86fd0d66091481a81f7008e236c84b8a7a811b085c766810114f603bc0468a790286021444383db0caa3d541dd84ed05b5050e1b68246811b0db404691210d66139a01fc341115e1494171827d1fe20d648718101032a051c0a185f7007e17ba1a0c1c50a2641b218ec19d1505071612490fc812f23fc30187ca807f025c01f87b10ac500fe868809705c6092489880e901b61abc410803f1339025e025824904d9012e292828103fe08ec0e282e30096084c0f981f10ada025c3d640538f0e0a6c080404b8a4a07fc111852d09720b8c13b8a0f0476071410981f10f0e03dc04d8053096e012a170c1f30536263a09ac787052a040204bc52503fe0b8c170801104ee28a47858223012e00641408a0f063a04d40f9832909e622741da431d8b2607cc109424986820c740ce8248868309ac0ce8886863b42cc135819d063a1a8c30f431d833a09ac44383fb0f890b76443824987f629fa0ced0d1007f00fc3e2824905d606741359132849300fc0d3803f0f8a06761fd87ba807f0d9c29282e3093e434429382eb0c6e247c2608847072623f41a085c908ba1b74368824911d2283c29c891504de160c1fa8ed7063a00fc4638917042a146c7ee860d03390926356852505c602142af891b0a3a092416e81f70b06236c48a455f8d46244c890906c8727434429382eb093e1304423891f0a4a0b8c13e85390b960e4c836453983fe0b642c382da87271f4436e86ad05d60b8c289891b0d462024489839305b5130617584c08a4f127c5648527113209ac2888ac48a4f434448e83fd07e2041c3518aae893f149c24f8f930f75149e293849f07fa43f2293c0a3001a1e0c21d4525a1a21f1a005c4e50015021e04280871425147e60384a48a1b2a4451f82e51255142e1338a808a1314dc5ab8fc7101a149227ec2a502890cb6868832d12490cae288899682531784094832b02710cb6868832d0a2622a227bc26b08ce229c20a44f591f62bbc4b444e3809a1fbc089860484171d4c7838fb90415059631d816513b1121e86888e683d7121c67d40bd899602f40f544c3884a17e2169cb5705a63f1a25ec2e512cd0b362678c3f059912de285878c87eb0fd448f44b3800a205441644ad8f8219b2254ca9b12de045c2584497926e408c3f7446988d2214a244c237193d11a645b8451117910ae0d180350855116e2fa804c805f00bc6be42f585ea17f222cc3590f9d0fa633c86fd0e7a01161d38f5b008a18c41b385af212e0fa42c184cd1642138c2af87211d66195c34584ad0952147c25b444b9ad6) (ReplayFast.packedGroup 6 0x1684028826703be0f241dc8805057200fc1f3869300ba04140608563063a20543f9832502660532049cf9312f1023637b821321f2099c12f8fa3011a024c1e3803e811b3d043068fa30426208487c825f011a024e1dc82bd08320f22046c005224a43441e38447011a121c756854306461f82031d0d10846018c1528d4680b70ea402d40638846018c20f8d470422358c6b4822d0cf60314067870b142e1b4c416406388463d3c6a38d690936183420f849d031a1114307860b031e062c7d181491f2e3bcc21480bb0dd63c9415283370892002c0268113042219ec0dc400b817e32741088cbd002a024c0318cb3017e327426580cd199e1694106800b194d03360498015197a33242d484a50e521b3c0318cb3017e32741068ca705860acc18282f08197022c0224063817e327414d80150a76013405f8c9d04220a7465e8ccf0b4a032c154847b024e0c140318940819702fc64e829d199e084465e80150b4a3314265804d19960c1425a40bf998a332c2118ccf002a33146658cc9094e051a05bc2f304d63b6a023c02b008d022e06f8086810b090c12280850116137c5bc4087816e145c04340b784d6219c1fd83f113c61a8c4ee4087817e021c21d8537101a1e0a043c0bf019609843518509016e0ddc124836704d6184444d89e91592262c50c8ab106f606dc04385230dc21b9436e870d0d821ab411881f702ae299c8808213042a0bdc1848a3b123e03b416781ed0311032e351826b08fe226c1f88ab0817f09ac09b83a5113502de05f86a304d202da05fc26904d60b7205bc26b0c3d029606f8212808b037406680a501962a040228989157e18f406b8aba808b032c55f80a5157606fc0dd88a1062a01dc03a89e5008a04ec09f89c514c624847e98a14808b032c0df880d114201d405281bb062a0364022857b067602da022c0cb017e2b1c06690d1123603745408045037e22840b180b70696279206ec267019b032c44a40bf817e225c240898901962afc0528abb13ca186c28540bf817e032e06580cc81af132405740cb9de62a047a78989014a0e5c55d40a581960294066cad9158d029686880cb037a2ad423780a501ae1d5c06681191501033648d8ac5089e18ac077837705d60334164812081af434448d80d7008a2a0206bcef301950336562862b123606c4405880f150207143da86e10dce0fa2065c0a5017f0fec55f40a5912e099c54080bf158e3e4c05240bf912e434448d8045037e050423b80e702ee0cec1d980b7837e434448d880d157e06ec4508f230ca601dc03a84f8814b11d42e980a504ce2a0405b833b02fa06741df40b784ce2a040528f23157d0296868891b157e03cc226817f156901160d986310bc60ddc1a6837f0dca1a0c38a898903aa011455f82fd050e4134562844d02b205440c28ab5019a04540898a630af21194206842f014a1c042a98896808b0ddc2f181d5036618c41a6837f0dc21cf437e86790dce202c40781bd08de2ad489f8ac5020e0112048c091016e084a05cc3db0caa0e844f1861313aa189c22f8a01074e27d205bd125167a035c868826b016e19ec05c826704be05141558293024607342a7815b09c502e605b867b167a097c0a28125043a0a4c19a8617063102de8928b3d01ae09ac057826704be05141858293016e14ec6b540b784d602bc59e9125019e07347c9812306620434049c53b00290246048809305ee44940488093178a13c40d180b7211a131c12f899b04ce01441e4839d0172023c19082bd0832351c41084948173068c01487a504fe0ad205bc25f13360244049826721a20ae41dc827d21f2049401f84b28127097c2d04091878e0244049820f224a2cf406b826b0146068c05b892d01722cfc460912d054e158205cc5690ca902de8928b3d01ae028c05b8dfb04b2072c05c40b784d62cfc05f88c08123024c1078091224a2cf406b826b03462f1447683c7167e230405b80bf817e0d3c1a48889092244b205fc0a30cc6099c01f40b784d6230449682fb0ef20f84896826f111209941894093841e2cf489281cd012602fc06583c7016d032e091827d062d02de0e79125167a035c13580a3016e00fc0e78779040e19ec00a853b015d02fe10781cf167a208489280d70146150c1e380b70cf6073c37b84fa817300fc05bc3d90cc502462c084db211a12bc868826b0346135c0488577057e0adc05f803701f6073421080c30fde097c105409189ae0512012d0d1012202a401980b9004a0d8419e80250172024415782ad06b20d840ee803301520f6c0f9825f204603740658219016e10fc21e81ac81bb43441f586431dee17ac2b2833c81970f241ed8033010245740dd4091841a084415780910396037415782ad052a13ba048cb3d224a00940558091011e099c10882ad055e0a543c380cb20260dcc69f810f0bda351a087c025021e17ac6a3410f883217c205cc211041a043c05381dd0066162c14a9047010201a40f980b8821f449414a86be804b0abc012817304ce03768098372804b0a5401980a703ba099c012831106c6162c0b880a902e64344135810f015e13ec1fc80dd1249043e0ee826702e60abc01980a701520094188836302e205842c583910a2e01d48688431034a0f1c4c240258152029c019817304ce434413581dd004a05c41ab858b03b203740878a7507f2)) (q (ReplayFast.packedGroup 6 0x10ca0a4c00d080d03d600680f48143003c0504147801e18e20a2c00f209d0506006883c8277003440c4137801a263a099c00f142d012600780488263003c1c7412d801e2252091c00f12e9048600687a48233003c447410f801e06aa083c00f0a1d0416007869c8203003c3a740ff801e1c1207dc00d091d03de007860681e7003c3b340ef801a164a06ac00d01a9005e006801681db003c39d40e5801a1f0a009c00f00250376007911c81b300343dc40d7801e4192068c00f1ec5033e0078fca819b003c7e240c7801a03da03ec00f00f901fe007807e8187003c13640c1801e074205fc00f109d00a600680288173003c42040ab801e21ba054c00f1105029e0078884814700342634097801e21d204ac00f10a5024e00788b48123003c433408f801e2242041c00f10990206007887e80b7003c45e4057801e216a028c00f117100ce007887a8057003c45d4027801e21da012c00f10b9008600788b6801b0034007c081004200cc01381bf001e3e9c055805102e9003e01283c7004e3d3c010800f018a0eb427e80e4801f00941e383a10056099c013802500a200840a2820f001e14540138f4f04d62a3401082e300ae0eec2b88af880af009c7a790d104d6153c01082e30b8a30da028c0271e9e44e440f83ed106500ae0138025075a0144072402784d6009c010802b028a15fc77a402b804205142ae802705c64344135802b00ae0fe40d3808311960f1c13383ab228606bc486892f0c7a031c02d894080af00ac02b802504ce450c048808f07f2009c01090d104d60c2c842409184d60fe454a408f80420b8c61b4057804e0084171826b089a023c02b802b004205141e383ab0126099c22682e304d60fe40488aa5213a15fc57e4093805600840a2826b07f21e844d2805b802e16c42d985750ace016a02bc4510c6a06d40158021028a157401382e304d61264389873d0b5a015c8a1808f84ce0a2a02bc59d07f2008413582f702cd00ae01082e3028a157401390d104d6153c26a83a1012202b404784510102107c21484230b3606a40518dc91d36337c74c8499005614ec26587130bfe1b047f6829300ae38e2048c30b0041023e31a843881030f240124075822631d2013c0271f45009613580250089017629d81ee80a313f4010403388460512013c26b0066009c0224033804a009e0108773028900963a08f9304d60092010c0210196009c1358021004b1454061402184ce09ac0108051004a00cc02e80750a8a0204034915d0c2e416404780910e0639ca048c08f0042014401980750a8a009402e808122ba185c82c8267004e0fe448488b0811f01748688027078e0ea4047826b00ef05543854075878e01741d483ad2262025418d802100a200cc047802721a209ac0df807510e61f0c12f865911ea01dc0028155019d01de133802709410176028808f004244c4133802704d602b424a805d041a003c03b8004801f01d4007405d84d6099c013808f092a00840288033004a02040ad80691c8d01461e38091012a00840288bf32262099c12f821300ba168405483c9006a407c3f5839b04320c64498879700ca0b5430b840303321dfc15a4091811e009c13580ad04ce12540108051078e001403b825f04260f24054828f0b4200d416a821880a301441e3400f801e15f203bc02721a209ac2a78451089e40c48844051837e097c010807500ee44c410980a709e201443e18658811f00841e3808f037e01dc03a825f08f6084c05385a1058a2712047c47b00420f1c898821309e20f2401a901f208e19a42dd405b8a0624c2010c091018202440129131017e004401080fb037e097c59e912504ce009c066832100b6355c69f821d0942024c193870913a5016e89880bf011e024401280cd06360c84008825f224a009c868839b00b6131c0498d41043a025a049c267004e2f142504091a26202fc008802101f606fc12f8267004e09ac04880931a82351c10e87ed015e0f2c1fc83cd0172120a05fc267004e09ac05f80d106da056c69e8495012311ec04840d1817e266c12f80951f3a3e9c59e8267004e09ac04987ed1a82351c057816507ae08f41fc833713aa23ac4e3409384ce024a05fc25f004a030406680951f3a3e9c59e912504ce009c86883c1012e128419380bf004a1e4405f80c1004a03347d3825f012a3e74013826721a244c41e080970942090413f803b0051033612f8267004e12541d880c48183009412f91250426030413c88f081830a642dd40bf852e009405f913102021e9205fc25f147102ee2128d4681270dcc048408d987214143f1406f8a7e37b201cc3531d52170a013c039011a09cc01380931a7d009e01c808d004a09ac0498045014e02fc753808d006600e401281cf03ba073405d847f00ea230c06c81a1004e01bc07f83b71e4a034205fc093014e00e41358045011a00940e78ea7017611fc46180270dda3942013c08d004a073401381a105360f3a05dc0330c0223fc2ea854520b1024e01c808d004a073c1c940398792023401c86f7004a073c0ee81cd1f263d047a7860b01262cf407d83731a7a3fac08640939e82182c7d18f93011a00e401281cf21a2108c212854520b2043418286d90b2e238a046c21303be097c133808d0126168437b80bb1f463e4c102842508461eba05dc213011a073412f80a70126) (ReplayFast.packedGroup 6 0x1312062c00f01b9030e00782568183003c77a40bf801e033205ec00f018502de00780be8153003c05440a5801e29ca050c00f1275015e0078056813f003c552408b801e287a028c00f00a100ce00780328057003c0154027801e009a042c00f143901ee0078af280db003c4d24067801e250a030c00f15f9017e02187cc80b3109c093404b818e0b62024c53b0179011e2118138808307e417a40018002016200dc4cb0d35006611b8d04801f09a40074011809210d416b8192801f0984404910101be02dc04583c9078e006c3268f731f2e3afc2a0818b031a003c00c879f10021102007c0df01160f2400d8f731f2e01fc3268ebf031642cc1e38119002202dc8808041066e043406f821704c201ec33d841909d2003c15e84250d4901060d2801a803324f400c83690a69006e06f808b078e0f2408c80b71012098400d804101c23c04025805f02c2018408682f90b42011a030c10901be01ec29b84cb042e00b428c8d17041e027a02fc2611012037c05b808b078e006c02080e1009601fc00880df0cf60312025c81b06121102020c01b01160f1c0088f390081011e00d80418612029200dc0df01160f1c1e4801104c2017c1078041008e08a4030804b00ce01b409885370546006a036cb570ab2006449e4067a20220243f781310c8e0b4c036833480c3068c1e4404780c2011c03f40618082037c0458011009625bc3be81308097004406240478082017c06f808b078e0f240088261006a440408780c50096156407283370262125a020c05f041e037c04583c90232004405b9101101201ec29b8067088a06540c680c500c20214050804b006a039c02087e508b6132c02340a1a202037c05b8085041e04644b78187082605bc74f833f02260302042c79f00fe061a030c0df011620240338445032a0f2405b910104c2087423681a300c2120c6b1407387360562030c08b002203144048067088a06340ca805f0142060c1e4807300c21762039c21505c60cec1bc86df0d5208e4151807b01be3a7c1078537099e0a9440987230896346c690840919d101be2d1836e80cf037c045801104c20414062805f041e234417180a103060f2408c9101101201ec29b839b073a108420f840f02fa132c7e380cf177a1b7435680670e3e01a406c4067842a019c74f80851026121202fc0df01160f1c1e4801104c2084c15e841f00be00144048f5301be01ec06280cf0b46352c0d1806e80bf037c03d88091ea6022c1e480b7078e09840088213057a107c2658f39087a16840c181190a6e42a40c7819b00e6031406785a900bd063e0ed82eb0d1a063a0cdc2170db200b428f41838116004407f4119816e022c0c1811903361df400880c504c2004403d80cf00be16a42d180631915066e0c181a30232022c008819b0ff203120cdc18302b60464045801100f61df4067808701fa16a466c41198efa02dc04581830c9a15044fc90b3002244047b98ebf0316066c0d28a9b0f3e046407e41a58c9a3afc0c68f9701160f1c0c18541101224f400c83690cb5066e005810d08e60e6c29541838792022a06cc3070b4625ba05bc6410e9610ec05b807b0a6e03640c184590996093c0cd820f051a0a8c74f81a5060e07ac54d833f080a41dc409872119fa33fc35b848c833719043a5819b034b2b64062411982320fc4374419b8876036422c824f0cbe202461286410e96066c05b807b0a6e12c418385a5094a033c39484710d322a6c1e98bab1a0d01ee29b80cb079207bc1e4815b00f5068e01a80ec81fb32fc63e815b1981027e210812680e30904299809f03fe3f5c75e8a7d01ba12dc03880fd0052068c0fa84a28347028c1448136833304f40cc41a18946030a036c19500d905e62568e1e82cb14dc0b2417785960afa0acc33b02b101b600e806c80e701cc03f4145868e0ffc0a2416d8eb6268c3c940ad815a0bac2a74141842e37ba090c54d0bba028a071c1790011030629b8a9b0ff608ac0f54011a1a20f2400886d313961a8c294843b173e038c00280c101f721e41fd8118818314a45cf843b0d461b4c13080df01c6030402f40118d4614a4369843b173e0044071c4f50a2e1c2a008c3c90422004410785290a6e006c060d15d01ed006e74f844a80230044294801b024100463a5864f0c9a038c07380c101f60044320860b01321bbc61a83cd02ee15246a840fb8a52006c8ae814101a10046008852900361d2c320864f01f60a8c305860d04c2037c10983c70b42074c04c86ef043a039c40040118a52006c0088120805f1704017408f825a450c0804087810e0f24043804b02da083c087807f02e2039c01a80f70a62089c1e38923087a1822043c04b025a01fc0b881690939011602285b507de023a025d10100fe05c410880e705ee021c1e381a1006a14c4152803502b6012c216843d1de21d840a341a18792021e1088086801f003c41c40d3801e034a0cec00f1db504be007812e8333003c12d400d801a0b820c7c00f1721012e007804a8313003c2054185801a09520bfc00f08d105f6006843682ef003c3244175801a0e520b9c00f070905b6007876e82cf003c0fe4163801e26aa0b0c00f08210106007804082b7003c1cf4159801a08920abc00f04a5055600682d082a700342494151801e286a0a6c00f208901ce0078072827b003c09e414b801e)))) (q (q (ReplayFast.packedGroup 6 0x9740134041890a302c34786b91e2e34742d18d20806300c402080bd001e03344cc8ebd06b23c2a018c041018e053c0cf806d006201fc0354031817a0274108807b02da1d74093803080db053c06380411486067c05e806d00d6084403d816d069203fc04f406d801e089c068406b801e0dbc302866b0fde155415085a3002101061ae80c706aa191400783f70bf201b41098085011a01040ce867a808319142f985cf0ba2290c1fb835500d60e64020811d00cd023632285f30ba20d5419783f70226023433d825d0fb902360a6808d08b50216302808d0ff101b60368211038e019a036c0c70c8a17cc1aa806d04220054007830504ba053414d87dd078a12ec3f6406d818e19142f983f70faa067c1aa800f029e0d0c108838d04ba06343ee82df010a030c1b8816d07fe01b2063c14f018e0acc10880970eba15141578179046a0c12063c0c7001e0a9410940c7818e032406e40cf926e1fe4089845a8193053c066815522ba091a063c0dd018e15c43f78077878e01dc1d480cc818f433c155803e818705345da8f370271025e8688066804f009c05e4085800a1fb407e814d0149009e0138ef3012e0ff40138084817f10a4261402787f60fe4013404180820d547318128814b045c270408b81160afa049c1050801022e88382b480fb003c6a48d151a961334008407b80fa02f2036c06d014a022c2ad807a8043024c0cf802081130d5478c85d503160222047c0ef09e501c61718071017901f604e8015001608ec0078d1700f3132c029c53b20ed007e868821100f2014c4cd801e80a701e40298211001e0054868899b018e0574006804c80f3003c0f98211052a016403c807d00a6049c2dd815c80a7084400780bf0186023c00782110186003422990d1003e0054063804c801b09dc006822300a5031e005809d0476003c1548111018d030e8688211001e032403e85bb018503268688211013a08ec00780c30b76052401f829d0e5e043400a800b0cba013415480c782a2345a061c0c70a26038a05fc01d09b20f22056c00f00f901c600e80ad00e2057204ec211029a049c04e80b9800a03f405f8008813b08440a68099013a266c0ad812704ba3af4096409d8132136400782810ada089c07b409987920072047c29500b101f615289cc80b309dc09a8223026d007e108800f021a007c18040458a2e008201fc00f02ad00c61a4890e804702dc20d401d81ba2b640674019801e084a008c0bd047613945f0400f807e083c106801115b2003c018867b003202f412880231a5203d400e403f8022092c02c40199de6004200bc0191a99004600b8011049602f41a883748023004401880cd1d7a02f42d082ff003b0834107800f0191005e0078017019a004412585a1017a03ac09240118022096406640118022003c00bc20d0cf500460078031002203340b385fb0b2a0f941f1852f013a083c10681230132187407c83c3006e074a008c24b04b21e5400e80bd0246030c1c380110bb5003e007808f0791003e106820f002e092c00780b72045005e107807d041a00c401f85070aee005c0ba8132807f0114107807d056202e406a803f00110356106807d008a083c05c82b1024e00fc4ae8005017f044c03340b981e601161078045016e2c44106814d08b620543fc8111027d01160478031017a0384022807f01aa3d3c75e89010375011605e824b041a00c440a87f9008a3af406c8117126d011605e824b041a2054082808f00623af409683a312020112047c07d041a00c421180bf011e083c06b80bd020a092c0938815126e3af405c913f0259023e107803500fa01fc805816901ae04147b6814704e2023a06bc07d017e00d42118064817f10a403ec20f041a01f40a682be80fb083c10680f3017a092c06b807e80830afc1c583890081019603e807f00ca20ba02ccef3017900c6106803108aa016403f80bf041e0ac40ac40f9895603e40334059817e0834107845500b2035e0b5812700ce0d94119817880b30164106820f08aa1dd4064c4a900cd016605f820d041e00c422a817102de12ac02c8066817f083422a867b02b60fca018c20d041e02fc034807d006201fc0098455057e035c0b48161021e041408081770c163f6c15d80c9007a400c08d4161817e01a403e8031057e03ce1ad807e817f115407983070ff616940b080bf15b204620b0c4550d0e03ca0acc4ab027f049c03340f3841e12c2069c11700cd02e622d87f90226036205bc0b706a601fa05bc303014301fc09f85c30c160cdc07980eb00fe04fc2e1860b066e09745e184b90382075c1094095815e072406940678106025403383fb0141019e04a80af15b2145c033409587fa020e05c808315b20252041c0b707f2020a0abc2b30425054678b80430cc1031605e8fb51eaa031207fc3ff1541038e3b888ad222d015e004827501c6169c6e5402580ae144c0124095812a144c05b40cf819e144c06540ad815a03fa0a5c23b017904f678786a103f5028e11080a2801f003c0d04133801e0662056c00f0159023e007808e80e3003c0384131801e0622096c00f0c49048e0078172815f003c0574119801e105203bc00f00ed043e0078156808b003c0224105801e0542080c00f02790386007814a81bf003c09940dd801e04b206cc00f0a9d033e0078122819b003c08040c7801e) (q (ReplayFast.packedGroup 6 0xa82009c20f017a0aac15182910422039c07480db0026290c2304013821a4234199400780020502001c001042202f4107823b0006375c6ff80791941000e0098211000e000c184830b00ee0004108801303c20c2c107801700022b6403f81190386168c1388ca4802f00040f080bd0476044c03c8d748007000410880131a120844000800280270c2403340078002078429d80ca800701d467340018026000c00080fd000e0794109807f1eda005c0a682b4802f01fc301800f015e0d6c082832a8027004c0008c80802707940018213001e000407e8013085216ec05780df1de604141fe810680131df44164001801200b460586950d960004001800703ca0064007803f056e058c00b4019815e144400483c90031005e0038d5f1a3234fc69b8d590b4e045c5e94009825e07940018213001e00c2000c0090006005c00181e5005a084c00781e70d2e199c3288000802f029408880048013000c09380090082019a004c00303ca002409380070576084c0098035084601943be808c802701b4001c0130546005c005823700060aac66a8007196a151c2f38cd301e2334200cc0dd15b227a200bc013029a004c15181e50006005c0168c0b0d223acc1558d5d07020122009c0190006004c1528cd30a76000c0f2800b091202ba009c0070026021c09c4019806e000c26980070032044c01780b31c6900be01b801903ca000c0178c0b0d2e199c3e680b50086000c1078e15054a383c11b803080330794001802f18161a3c35c8303041e006201bc00303ca36fc0178c0b0d1e1ae4181820f006e3622009c0031902004c0f28003005e00ec1078c0b0d2e199c02f8d188077000c67940139ab2000e003820f002600ec02a8003029a001c09c803d19b5000e01d814d0026001c02a8003002a001c11b8e9b1c7a175c6e7403d89ae00d4003901f00d23b0c2a5889f083e061488883d0800700ec0a6802d0026083c0038139084600f411b8003009e13a46c54003800e004c09c803b083e00d40768423099e0794001403d802601345d586911d66133c0168013041e013c04f403b8026001c0f2803b0016181401e8cb909a60c7c34a872d008e0aac22b8ce4807b0794009803b0c0a002c0038c8518f6321c01e82ab00a6322a02ac423084a04e201dc03b084a004c01e803b9ade011c155820f084a00ea029c5e70a8e03c201dc02d03ca017401d844a808f001c009813906160b8c2bf8062807b001c023403b9ae2282c68f4013810e004c6448013054a0a8c0f28e9f18161a543968007191631ec3e48c84802707bc15181e51d3e302c3488eb30d2e199c34786b9054a0a8c107803d05460a9401d820f0606004a01dc0070076015201ec2751ada017c690401380262e0401b8d1c8077001c67680b51a7100de0a58f168033052c029401399d2107467a400781220064003803b00260a4418480371e9e037a01bc03503ca019c07680ce8027079400c8091000e00ec01e80bd0426128c10181ff01ce00d407080e5002600da01ec303014205345ed81c1057e1834058842b0aa2065c774803c807701fc0034037857e022c26b8121066d001e04881e5000e0a4410783031d3e02f4605823b0d1e1ae401d803710b2037a01bc091000e083c18180bd047607941488e9f18161a3c35c80370077079415086051e2e11f201bc0190122001c1488293041e0c0c05e81e505ee0c2418582e304de021401d839b00ce037c56c80370126042c086844f050a0a0c0f187b70ada1d2410f813b02a500de56c80190736079401d8e9f18161a54396868f0d7208ec2698d691a3a106423780371e4a01cc03d810d050a028a03dc35f001501ce0f28e9f09ba0df402180991ad900de11d81e3190a04341af4007812200640f2800701ce13fc0bd4007803229ac00384231ad2351c0698c86800f006404881e5057e10843be8a6b0426003c0038037017a168487984430e1602540024037884a02fc01b800f03ee09741018201011a15ac27589bf13b6282447289e900e608fa003c1e50032084c0078091057e02fc13e810521e601ec003409f802a22c4344409999ae11ac6de40938286002a048c1e5051a084c0078299052e134c0f486950d96024407e8009000a044c04b4091824e16ec0f28213011a0ddc04882c103ca084c0078ef30129024617682ef00ae044408a89de811b003c04940539c26057c74640198132006412e805306120bdc18582e304de0f24042c0af02ca02444db89cf13ce235c35a8ba3059d014e00c81e504ba014c042829f20be0794109800f025607a434a872d03fe023407e8e591cae09ec166408d8b761002042c01903ca084c0ff825d00a60afc09381e50426003c04283c911ad021605784630af226f200cc019060602f200cc053003202f40e780de80fb3c641fb910e8033079400c407b828a02ba029c29700a6021c09f8041808203f466881151929014e14681271902019c020cef9141900c629d80ae802300c400c814f01ba00c403f800f00f602f411d855500a602b41518e9f06120c2c03b8c851ad63474020801080a7155405e823b001e19ac3028053054101ee0a780dd006201fc1c187ef061e0c3403b4031829e01fc10880970eba00fc15685bb02da00c2030c16d00f900c6018807b069e2bec1ff806080f7353c00581171a7901b63ae813e80d7) (ReplayFast.packedGroup 4 0x7a004c009001a006200ec2b30171006605c814d01760f22006c14b002e266c0468401042600dc00c8277001a07cc0f8803d004e00d414e841700ce068c3ae4017801200744cd8016804f00fc01d804a803b266c038899b01f5002600e899b004e00a420080fd11ae279c00280a505660ab400486d88053009c106814b006e00a41da848b04fa0312014c1f1041a09dc01481f3003200f439983f5005e023c01d40279336009c00e80af042607dc08289cf11ae26dc4f381b3146e155c7f6402793360234109401f803e009a021c09d004d00360068026808308ec24b403f823e009a01ec56d004d00ee1948026806f283c013403588c2009a018c23b0fb900be1118026805b08ec81140298136009a00cc281004d00060008dfe802f01dc002401380260ab40018127055e16ec05e820d052a07cc02c806d013a100405c40138006266c00080130562000c109800f024e02bc04684788027000400181910426003c05783fd0155001e000822e80070c0c000821100060a4415182ab0a0202f4107823b000e37fc6508de31be238046eb85e7008604f2003c30900060a8c1088007001205340094009803a002456c80e70c01004e10780bd0026093410882a305560c2c184807715b2019c073810d021603a406d821f089e00a408187b700de))) (q (q (ReplayFast.packedGroup 3 0xd6c1a88025000e00ac0c080a8802f000c00780130ffa0d3c00b4013800a0abc14a82ad002500663be805b0a26014200ac235005a05e2008c003008a178c1ae80210afe42e40ce816c8013000c06f806b0efa03740048097021201da004c011012e0fec004400b802a002c7088019003500760018023053600e200cc005060a384414d82c31c61005e14d83048027015c088820919c232a41ee8ce28013000c002800f01823f641ae89a1001a0ba40048960801b000c02080b70fdd002603e829d0ff9000e8688003001a0024007814b0426007400782130086018407e400d8012003c0a5801715b2004c109804310b2) (ReplayFast.packedGroup 2 0x240088001000a114404b4005812e042400285130efa05fa002c77d00a10006004800121a2020a000c00301be00240358011003200140078001000e00941ad801d07f2002c01583450151001e00282e9001e004c0038513002e00ca003c003001e020407587fd014e0a6c1a183048003000c000800d0b4a)) (q (ReplayFast.packedGroup 1 0x3bcc001806b01be002400880010fa63c4400283f9026100160018f11010619141ae800d011200140a682b3134e00c42f94005860a00543ae400181be) (ReplayFast.packedGroup 0 0x183030006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22995 : (runProg 6 (evenMask 217) (s22995,get4 s22995 0) p22995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h36 h38 h40 h54 h68 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u37 := (R u54 (R u40 (R u38 Z1927 38) 40) 54)
  have u34 := (R u54 (R u40 (R u38 Z1936 38) 40) 54)
  have u46 := (R u54 (R u40 (R u38 Z1938 38) 40) 54)
  have u6 := (R u54 (R u40 (R u38 Z1940 38) 40) 54)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u118 := (R u54 Z2753 54)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4551,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z949 84),(R Z5413 u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z6515 u108 108),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u63 Z3235 63),(R Z7286 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4838,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),(R Z5714 u36 36),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u106 Z2393 106),(R (R (R Z6721 u6 6) u34 34) u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3452,(R Z7731 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z555 79),Z5000,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1429 84),(R Z5915 u34 34),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6905 u6 6),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3725⟩,⟨⟨(R u15 Z730 15),Z5147,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),Z6170,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z7050 u116 116),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4642,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,Z5587,Z1064,Z1064⟩,⟨(R u106 Z2171 106),(R (R Z6554 u34 34) u46 46),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3259 127),Z7433,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z349,Z4879,Z349,Z349⟩,⟨(R u90 Z1325 90),Z5748,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2504 u104 104),(R (R Z6759 u68 68) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3506⟩,⟨⟨(R Z612 u68 68),Z5030,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1471,(R Z5994 u68 68),Z1471,Z1471⟩,⟨(R u63 Z2824 63),(R Z6931 u6 6),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3793⟩,⟨⟨(R u79 Z753 79),Z5188,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,Z6232,Z1765,Z1765⟩,⟨Z3084,(R Z7108 u34 34),Z3084,Z3084⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4735 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1145,Z5639,Z1145,Z1145⟩,⟨(R Z2236 u108 108),(R (R Z6610 u37 37) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3292 127),(R Z7631 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4908,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z5784 u36 36),Z1341,Z1341⟩,⟨(R u113 Z2535 113),(R (R Z6821 u37 37) u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3575⟩,⟨⟨(R u79 Z648 79),Z5054,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R Z6043 u6 6),Z1504,Z1504⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z6974 u6 6) u37 37),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3863⟩,⟨⟨(R u79 Z787 79),(R Z5352 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z6278 u46 46),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z3124,(R Z7136 u34 34),Z3124,Z3124⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4786 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5668 u36 36),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2329,(R (R Z6678 u108 108) u116 116),Z2329,Z2329⟩,⟨Z3351,(R Z7666 u37 37),Z3351,Z3351⟩⟩,⟨⟨(R u106 Z498 106),(R Z4949 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1393,Z5853,Z1393,Z1393⟩,⟨(R u49 Z2596 49),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3616⟩,⟨⟨Z705,Z5123,Z705,Z705⟩,⟨(R u90 Z1545 90),Z6108,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2987 u26 26),(R (R (R Z7011 u6 6) u37 37) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z3986 u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5377 u36 36) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2019,(R Z6436 u46 46),Z2019,Z2019⟩,⟨Z3175,(R Z7199 u116 116),Z3175,Z3175⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4576 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,(R Z5417 u86 86),Z961,Z961⟩,⟨(R Z2107 u42 42),(R Z6523 u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3247 63),Z7296,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4851,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1274,Z5727,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6728 u6 6) u68 68) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3463,(R (R (R Z7745 u34 34) u37 37) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z565,Z5007,Z565,Z565⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5960 u68 68),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 Z2744 113),(R (R Z6912 u6 6) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩,⟨⟨(R u15 Z741 15),(R Z5154 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u88 Z1649 88),Z6188,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z3045 127),(R Z7058 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),(R Z5598 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2182 106),(R (R Z6559 u34 34) u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3264,(R (R Z7448 u34 34) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u88 Z393 88),Z4890,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1329 90),Z5752,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u49 Z2514 49),(R (R Z6774 u68 68) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3528⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z5034,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1481,(R (R Z6010 u68 68) u108 108),Z1481,Z1481⟩,⟨(R u127 Z2840 127),(R (R Z6936 u6 6) u34 34),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3800⟩,⟨⟨(R u15 Z759 15),Z5192,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1796,Z6244,Z1796,Z1796⟩,⟨Z3091,(R Z7114 u46 46),Z3091,Z3091⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4743,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),Z5648,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R Z6616 u37 37) u46 46),Z2241,Z2241⟩,⟨(R u127 Z3296 127),(R Z7638 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4917,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1349,(R Z5788 u36 36),Z1349,Z1349⟩,⟨Z2541,(R (R Z6834 u68 68) u108 108),Z2541,Z2541⟩,Z3582⟩,⟨⟨(R u79 Z659 79),(R Z5075 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,(R Z6068 u6 6),Z1514,Z1514⟩,⟨(R u49 Z2932 49),(R (R Z6979 u6 6) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3874⟩,⟨⟨(R u79 Z791 79),(R Z5360 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z6292,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z3128 63),(R (R Z7163 u46 46) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4327⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4791 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5683,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2344,(R Z6688 u108 108),Z2344,Z2344⟩,⟨Z3359,(R Z7681 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4956 u36 36),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1404,Z5858,Z1404,Z1404⟩,⟨(R u113 Z2632 113),(R Z6885 u6 6),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨Z711,Z5127,Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6130 u34 34),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u90 Z2995 90),(R (R (R Z7027 u6 6) u46 46) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4006⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z5381 u36 36) u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z2028 u104 104),(R Z6456 u34 34),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3200 u46 46),(R Z7233 u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4580 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5463,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u106 Z2113 106),(R (R Z6539 u34 34) u37 37),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3251 127),(R Z7348 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4860 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1317 90),Z5731,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6736 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3489,(R (R Z7805 u37 37) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z579,Z5011,Z579,Z579⟩,⟨Z1447,(R Z5968 u68 68),Z1447,Z1447⟩,⟨(R u54 (R u38 Z2767 38) 54),(R Z6917 u6 6),(R u54 (R u38 Z2767 38) 54),(R u54 (R u38 Z2767 38) 54)⟩,Z3759⟩,⟨⟨(R u79 Z745 79),Z5168,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6200,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3056 127),Z7070,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4706,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1081,Z5607,Z1081,Z1081⟩,⟨(R u106 Z2187 106),(R Z6572 u37 37),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3268 63),(R Z7583 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4894,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1333 90),(R Z5767 u36 36),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2526 113),(R Z6806 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3539⟩,⟨⟨(R u15 Z622 15),Z5045,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,(R (R Z6019 u68 68) u116 116),Z1494,Z1494⟩,⟨(R u127 Z2850 127),(R Z6945 u6 6),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3842⟩,⟨⟨(R u15 Z763 15),(R Z5324 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1800,(R Z6254 u34 34),Z1800,Z1800⟩,⟨Z3101,(R Z7120 u37 37),Z3101,Z3101⟩,(R Z4271 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4749,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),Z5652,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2261,(R Z6655 u108 108),Z2261,Z2261⟩,⟨(R u127 Z3300 127),(R (R Z7644 u34 34) u37 37),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4939 u86 86),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1366,Z5828,Z1366,Z1366⟩,⟨(R u54 (R u49 Z2546 49) 54),(R (R (R Z6843 u34 34) u68 68) u108 108),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3589⟩,⟨⟨Z677,(R Z5082 u86 86),Z677,Z677⟩,⟨(R u90 Z1527 90),(R (R Z6084 u6 6) u108 108),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2947 113),(R (R Z6988 u6 6) u46 46),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3882⟩,⟨⟨Z810,(R Z5365 u86 86),Z810,Z810⟩,⟨Z1917,(R Z6330 u108 108),Z1917,Z1917⟩,⟨(R u127 Z3152 127),(R Z7171 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4798 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1248,Z5704,Z1248,Z1248⟩,⟨Z2377,(R Z6706 u116 116),Z2377,Z2377⟩,⟨Z3412,(R (R Z7694 u34 34) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z529 15),(R Z4981 u36 36),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5863,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2636 113),(R Z6890 u6 6),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3694⟩,⟨⟨Z717,Z5135,Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6148,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u106 Z3003 106),(R (R Z7033 u6 6) u46 46),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4026⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R Z5395 u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z6476 u108 108),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R Z3224 u118 118),(R Z7243 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4630,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R Z5472 u36 36),Z1031,Z1031⟩,⟨(R u106 Z2167 106),(R (R Z6549 u34 34) u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3255 127),Z7412,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4866 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1321 90),Z5744,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2477 u46 46),(R Z6749 u68 68),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3496,(R (R Z7833 u46 46) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z588,(R Z5017 u36 36),Z588,Z588⟩,⟨Z1465,(R Z5982 u68 68),Z1465,Z1465⟩,⟨(R u54 Z2775 54),(R (R Z6922 u6 6) u34 34),(R u54 Z2775 54),(R u54 Z2775 54)⟩,Z3764⟩,⟨⟨(R u79 Z749 79),Z5179,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6216 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z3063 127),Z7095,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R Z5615 u36 36),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2214,(R Z6588 u46 46),Z2214,Z2214⟩,⟨(R u63 Z3272 63),(R (R Z7623 u46 46) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4901,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1337 90),(R Z5779 u36 36),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u113 Z2530 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3557⟩,⟨⟨Z643,Z5050,Z643,Z643⟩,⟨Z1499,(R Z6031 u6 6),Z1499,Z1499⟩,⟨(R u54 (R u40 Z2862 40) 54),(R (R Z6966 u6 6) u108 108),(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩,Z3854⟩,⟨⟨(R u15 Z767 15),(R Z5348 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,Z6270,Z1814,Z1814⟩,⟨(R Z3120 u108 108),(R Z7125 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4757,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1171,Z5660,Z1171,Z1171⟩,⟨Z2314,Z6671,Z2314,Z2314⟩,⟨Z3320,(R Z7651 u34 34),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z492 106),(R Z4944 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1388,Z5832,Z1388,Z1388⟩,⟨(R u113 Z2577 113),(R (R (R Z6858 u37 37) u68 68) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3595⟩,⟨⟨(R (R Z696 u6 6) u46 46),(R Z5086 u86 86),(R (R Z696 u6 6) u46 46),(R (R Z696 u6 6) u46 46)⟩,⟨(R u90 Z1533 90),(R (R Z6092 u6 6) u116 116),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2958 113),(R (R (R Z6996 u6 6) u34 34) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3895⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z6414,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3163 127),Z7190,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4426⟩⟩,⟨⟨⟨(R Z294 u86 86),Z4827,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1259 u26 26),(R Z5709 u36 36),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2384,(R (R Z6716 u6 6) u68 68),Z2384,Z2384⟩,⟨Z3434,(R (R Z7723 u46 46) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z544 79),Z4990,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1423 90),Z5870,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6900 u6 6),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3706⟩,⟨⟨Z721,Z5140,Z721,Z721⟩,⟨(R Z1627 u24 24),(R Z6158 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z7041,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z4046⟩,⟨⟨Z934,(R Z5406 u86 86),Z934,Z934⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6492,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R Z3228 u118 118),(R (R Z7252 u34 34) u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩,Z4540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4552,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),(R Z5414 u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2083,(R Z6518 u46 46),Z2083,Z2083⟩,⟨(R u63 Z3238 63),(R Z7291 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4846,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),(R Z5715 u36 36),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2398 u102 102),(R (R Z6725 u6 6) u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3456,(R (R Z7733 u34 34) u37 37),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z556 79),Z5001,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5935 u108 108),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2738 113),(R Z6906 u6 6),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3726⟩,⟨⟨(R u15 Z731 15),(R Z5149 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1643 88),Z6172,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 Z3024 63),Z7052,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4090⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,Z5594,Z1065,Z1065⟩,⟨(R u106 Z2179 106),(R (R Z6555 u34 34) u46 46),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3260 127),(R Z7434 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z353,Z4880,Z353,Z353⟩,⟨(R u90 Z1326 90),Z5749,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6761 u68 68) u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3517⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z5031,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1478,(R Z5996 u68 68),Z1478,Z1478⟩,⟨(R u63 Z2826 63),(R Z6933 u6 6),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩,⟨⟨(R u79 Z754 79),Z5189,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),Z6234,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3085,Z7109,Z3085,Z3085⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),Z5640,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2237 u108 108),(R (R Z6611 u37 37) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3293 127),(R Z7633 u34 34),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4909,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R Z5785 u36 36),Z1343,Z1343⟩,⟨(R u113 Z2536 113),(R (R Z6824 u68 68) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3578⟩,⟨⟨(R u79 Z656 79),Z5055,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R (R Z6062 u6 6) u34 34),Z1508,Z1508⟩,⟨Z2912,(R Z6976 u6 6),Z2912,Z2912⟩,Z3864⟩,⟨⟨(R u79 Z788 79),(R (R Z5353 u36 36) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6280 u46 46),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z3125 63),Z7144,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4787 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1216 88),(R Z5669 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2338,(R (R Z6679 u108 108) u116 116),Z2338,Z2338⟩,⟨Z3352,(R Z7673 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R Z4950 u86 86),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1394,Z5854,Z1394,Z1394⟩,⟨(R u49 Z2597 49),(R (R Z6877 u68 68) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3617⟩,⟨⟨Z706,Z5124,Z706,Z706⟩,⟨(R Z1550 u86 86),Z6120,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R (R Z7012 u6 6) u37 37) u46 46),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3990⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5378 u36 36) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),(R Z6438 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3177,(R Z7222 u108 108),Z3177,Z3177⟩,(R Z4476 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4577 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R Z5454 u36 36),Z969,Z969⟩,⟨(R Z2108 u42 42),(R Z6534 u34 34),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3248 127),Z7331,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4855,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1287,Z5728,Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6730 u6 6) u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3464,(R (R Z7754 u34 34) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z567,Z5008,Z567,Z567⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5962 u68 68),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2745 113),(R (R Z6913 u6 6) u46 46),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩,⟨⟨(R u79 Z742 79),(R Z5156 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1650 88),(R Z6194 u34 34),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z3049 127),(R Z7064 u46 46),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4106⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4682,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),Z5600,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6566 u34 34),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3265 63),(R (R Z7479 u46 46) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4891,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1330 90),(R Z5764 u36 36),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2515 49),(R Z6781 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3531⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z5035,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1482,(R (R Z6011 u68 68) u108 108),Z1482,Z1482⟩,⟨(R u127 Z2846 127),(R (R Z6938 u6 6) u37 37),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩,⟨⟨(R u15 Z760 15),(R Z5314 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,Z6246,Z1797,Z1797⟩,⟨Z3093,(R Z7115 u116 116),Z3093,Z3093⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),Z5649,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2248,(R (R Z6619 u37 37) u116 116),Z2248,Z2248⟩,⟨(R u127 Z3297 127),(R Z7639 u46 46),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z455,Z4918,Z455,Z455⟩,⟨Z1355,Z5824,Z1355,Z1355⟩,⟨(R u54 (R u49 Z2542 49) 54),(R (R Z6835 u46 46) u68 68),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3585⟩,⟨⟨(R u79 Z660 79),(R Z5077 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,(R Z6079 u6 6),Z1515,Z1515⟩,⟨(R u113 Z2940 113),(R Z6981 u6 6),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3875⟩,⟨⟨(R u79 Z792 79),(R Z5361 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z6299,Z1911,Z1911⟩,⟨(R u63 Z3138 63),(R (R Z7164 u108 108) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4795 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5698,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2345,(R (R Z6691 u46 46) u116 116),Z2345,Z2345⟩,⟨Z3392,(R (R Z7682 u46 46) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z512,Z4963,Z512,Z512⟩,⟨Z1413,Z5859,Z1413,Z1413⟩,⟨(R u113 Z2633 113),(R Z6886 u6 6),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3642⟩,⟨⟨Z714,(R Z5128 u36 36),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6132 u34 34),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u106 Z2997 106),(R (R (R Z7028 u6 6) u108 108) u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4008⟩,⟨⟨(R Z887 u20 20),(R Z5392 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2029,Z6460,Z2029,Z2029⟩,⟨Z3213,(R Z7235 u116 116),Z3213,Z3213⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4581 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5465 u36 36),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u106 Z2115 106),(R Z6546 u34 34),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3252 127),(R (R Z7357 u34 34) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4863 u36 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1318 90),Z5738,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6737 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3491,(R (R (R Z7809 u37 37) u108 108) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z580,(R Z5013 u36 36),Z580,Z580⟩,⟨Z1452,(R Z5970 u68 68),Z1452,Z1452⟩,⟨(R u54 Z2768 54),(R Z6919 u6 6),(R u54 Z2768 54),(R u54 Z2768 54)⟩,Z3760⟩,⟨⟨(R u79 Z746 79),Z5169,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6203 u37 37),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z3057 127),Z7071,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1083 54),(R Z5609 u36 36),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6580,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3269 63),Z7587,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4898,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1334 90),(R Z5775 u36 36),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2527 113),(R Z6807 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3540⟩,⟨⟨(R u15 Z630 15),Z5046,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1495,(R Z6026 u68 68),Z1495,Z1495⟩,⟨(R u127 Z2852 127),(R Z6959 u6 6),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩,⟨⟨(R u15 Z764 15),(R Z5340 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R Z6256 u34 34),Z1808,Z1808⟩,⟨Z3110,Z7122,Z3110,Z3110⟩,(R (R Z4274 u36 36) u86 86)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4750,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u88 Z1162 88),(R Z5653 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6659 u46 46),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3316,(R (R Z7647 u34 34) u108 108),Z3316,Z3316⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4940 u86 86),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1367,Z5829,Z1367,Z1367⟩,⟨(R u54 (R u49 Z2548 49) 54),(R (R (R Z6845 u34 34) u68 68) u116 116),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3591⟩,⟨⟨(R Z692 u6 6),(R Z5083 u86 86),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1529,(R (R Z6087 u6 6) u46 46),Z1529,Z1529⟩,⟨(R u113 Z2952 113),(R (R Z6989 u6 6) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3883⟩,⟨⟨Z811,(R Z5367 u86 86),Z811,Z811⟩,⟨(R Z1918 u102 102),Z6346,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3153 127),Z7173,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4354⟩⟩,⟨⟨⟨Z244,Z4805,Z244,Z244⟩,⟨Z1254,Z5705,Z1254,Z1254⟩,⟨Z2378,(R (R Z6713 u6 6) u68 68),Z2378,Z2378⟩,⟨Z3413,(R (R Z7707 u37 37) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z531 15),Z4983,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5866,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2645 u116 116),(R (R Z6891 u6 6) u34 34),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3697⟩,⟨⟨Z718,Z5136,Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6150 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u90 Z3004 90),(R (R Z7035 u6 6) u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4030⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z5396 u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u40 Z2038 40),(R Z6480 u46 46),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3225 u118 118),(R Z7244 u46 46),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4634,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5484,Z1032,Z1032⟩,⟨(R u106 Z2168 106),(R (R Z6550 u34 34) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3256 127),Z7422,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4867 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1322 90),Z5745,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6752 u68 68),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3498,(R (R (R Z7843 u46 46) u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z590,(R Z5018 u36 36),Z590,Z590⟩,⟨Z1468,(R Z5984 u68 68),Z1468,Z1468⟩,⟨Z2806,(R Z6926 u6 6),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u79 Z750 79),Z5180,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1752 106),(R Z6219 u46 46),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z3068,(R Z7104 u116 116),Z3068,Z3068⟩,Z4148⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4722,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1129,(R Z5616 u36 36),Z1129,Z1129⟩,⟨Z2229,(R Z6590 u116 116),Z2229,Z2229⟩,⟨(R u63 Z3273 63),(R Z7626 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4902,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1338 90),(R Z5780 u36 36),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u113 Z2531 113),(R Z6817 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3559⟩,⟨⟨(R u79 Z645 79),Z5051,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R Z6032 u6 6),Z1500,Z1500⟩,⟨(R u54 (R u40 Z2871 40) 54),(R Z6970 u6 6),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,Z3858⟩,⟨⟨(R u15 Z768 15),(R Z5349 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1815,Z6272,Z1815,Z1815⟩,⟨(R (R Z3121 u108 108) u116 116),Z7127,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4765,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1181,Z5661,Z1181,Z1181⟩,⟨(R Z2318 u46 46),Z6672,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3324,(R Z7655 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4946 u86 86),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1389,Z5833,Z1389,Z1389⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R (R Z6859 u37 37) u46 46) u68 68),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3613⟩,⟨⟨(R (R Z697 u6 6) u46 46),(R Z5087 u86 86),(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨(R u90 Z1538 90),Z6102,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2961,(R (R (R Z6997 u6 6) u34 34) u46 46),Z2961,Z2961⟩,Z3971⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5372 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z6416,Z1923,Z1923⟩,⟨(R u127 Z3164 127),Z7191,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4835,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1260 u26 26),(R Z5711 u36 36),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 Z2386 106),(R (R Z6718 u6 6) u68 68),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3437,(R (R Z7724 u108 108) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z545 79),Z4991,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1424 90),Z5871,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6901 u6 6),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3716⟩,⟨⟨Z722,Z5144,Z722,Z722⟩,⟨(R Z1628 u24 24),(R Z6159 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u106 Z3008 106),Z7042,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z4058 u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z5407 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6494 u34 34),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R Z3229 u118 118),(R Z7256 u34 34),(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4568 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z951 84),(R Z5415 u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2104 u42 42),(R Z6519 u46 46),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3242 63),Z7294,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4848,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),(R Z5716 u36 36),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2401,(R (R (R Z6726 u6 6) u68 68) u108 108),Z2401,Z2401⟩,⟨Z3458,(R (R Z7736 u34 34) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z557 79),(R Z5002 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1432 90),(R (R Z5955 u6 6) u68 68),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2739 113),(R (R Z6907 u6 6) u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3729⟩,⟨⟨(R u15 Z732 15),(R Z5152 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1646 88),Z6182,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u63 Z3025 63),Z7056,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4646,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1069,Z5595,Z1069,Z1069⟩,⟨(R u106 Z2180 106),(R (R Z6556 u34 34) u46 46),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3261 127),(R Z7439 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4881,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u90 Z1327 90),Z5750,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u49 Z2509 49),(R Z6763 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3521⟩,⟨⟨(R Z614 u108 108),Z5032,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1479,(R (R Z5999 u37 37) u68 68),Z1479,Z1479⟩,⟨(R u127 Z2834 127),(R Z6934 u6 6),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3797⟩,⟨⟨(R u79 Z755 79),Z5190,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),Z6235,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3086,(R Z7110 u37 37),Z3086,Z3086⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4740,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),Z5646,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2238 u108 108),(R (R Z6612 u37 37) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3294 127),Z7634,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4910,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1344,(R Z5786 u36 36),Z1344,Z1344⟩,⟨(R u113 Z2538 113),(R (R Z6829 u34 34) u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3579⟩,⟨⟨(R u79 Z657 79),Z5056,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,(R (R Z6063 u6 6) u34 34),Z1509,Z1509⟩,⟨(R u49 Z2920 49),(R (R Z6977 u6 6) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩,⟨⟨(R u79 Z789 79),(R Z5355 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z6282 u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u63 Z3126 63),(R (R Z7149 u37 37) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4788 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1218 88),(R Z5670 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2342,(R Z6686 u108 108),Z2342,Z2342⟩,⟨Z3355,(R (R Z7678 u46 46) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z502 90),(R Z4951 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1400,Z5856,Z1400,Z1400⟩,⟨(R u49 Z2598 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨Z708,Z5125,Z708,Z708⟩,⟨Z1553,Z6122,Z1553,Z1553⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R (R Z7013 u6 6) u37 37) u116 116),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3998⟩,⟨⟨Z864,(R (R Z5379 u36 36) u86 86),Z864,Z864⟩,⟨(R Z2025 u104 104),Z6446,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u54 Z3182 54),Z7226,(R u54 Z3182 54),(R u54 Z3182 54)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4578 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5460,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u106 Z2110 106),(R Z6536 u34 34),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3249 127),(R Z7338 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4857,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1315 90),Z5729,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6731 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3465,(R (R (R Z7760 u34 34) u108 108) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z576,Z5009,Z576,Z576⟩,⟨(R u84 Z1437 84),(R Z5964 u68 68),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2750 u118 118),(R (R Z6914 u6 6) u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3756⟩,⟨⟨(R u79 Z743 79),Z5166,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,(R Z6196 u34 34),Z1655,Z1655⟩,⟨(R u127 Z3050 127),(R Z7065 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u86 86),Z5604,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6567 u34 34),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3266 63),(R Z7573 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z406,Z4892,Z406,Z406⟩,⟨(R u90 Z1331 90),(R Z5765 u36 36),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 Z2524 49),(R Z6782 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536⟩,⟨⟨Z618,Z5043,Z618,Z618⟩,⟨Z1491,(R (R Z6012 u68 68) u108 108),Z1491,Z1491⟩,⟨(R u127 Z2847 127),(R (R Z6941 u6 6) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩,⟨⟨(R u15 Z761 15),(R Z5315 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1798,Z6248,Z1798,Z1798⟩,⟨Z3094,Z7117,Z3094,Z3094⟩,(R Z4267 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4747,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),Z5650,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2249,(R (R Z6620 u37 37) u116 116),Z2249,Z2249⟩,⟨(R u127 Z3298 127),(R Z7640 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z459,Z4919,Z459,Z459⟩,⟨Z1356,Z5825,Z1356,Z1356⟩,⟨(R u49 Z2543 49),(R (R Z6836 u68 68) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3586⟩,⟨⟨Z669,(R (R Z5078 u36 36) u86 86),Z669,Z669⟩,⟨Z1516,(R (R Z6082 u6 6) u108 108),Z1516,Z1516⟩,⟨(R u113 Z2943 113),(R (R Z6982 u6 6) u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩,⟨⟨(R u79 Z793 79),(R Z5362 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1912,Z6303,Z1912,Z1912⟩,⟨(R u63 Z3140 63),(R Z7166 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4796 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5702,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2347,(R Z6699 u46 46),Z2347,Z2347⟩,⟨Z3395,(R Z7684 u46 46),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z518 15),Z4964,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5860,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2634 113),(R Z6888 u6 6),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩,⟨⟨Z715,Z5130,Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u90 Z2998 90),(R (R Z7030 u6 6) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4012 u36 36)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5393 u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6472,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z3219,Z7237,Z3219,Z3219⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4584 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5470 u36 36),Z1023,Z1023⟩,⟨(R u106 Z2116 106),(R Z6547 u34 34),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3253 127),(R Z7361 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4864 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1319 90),Z5740,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6738 u34 34) u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3493,(R (R (R Z7812 u37 37) u46 46) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z581,(R Z5015 u36 36),Z581,Z581⟩,⟨Z1456,(R Z5978 u68 68),Z1456,Z1456⟩,⟨(R u54 (R u38 Z2769 38) 54),(R Z6920 u6 6),(R u54 (R u38 Z2769 38) 54),(R u54 (R u38 Z2769 38) 54)⟩,Z3762⟩,⟨⟨(R u79 Z747 79),Z5170,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6212,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z3061 127),(R Z7077 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4714,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1085 54),(R Z5613 u36 36),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨Z2191,(R Z6582 u108 108),Z2191,Z2191⟩,⟨(R u63 Z3270 63),(R (R Z7594 u34 34) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4899,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1335 90),(R Z5776 u36 36),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u113 Z2528 113),(R (R Z6808 u34 34) u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3542⟩,⟨⟨(R u15 Z632 15),Z5048,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1496,(R Z6027 u68 68),Z1496,Z1496⟩,⟨Z2855,(R Z6960 u6 6),Z2855,Z2855⟩,Z3848⟩,⟨⟨(R u15 Z765 15),(R Z5341 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1812,(R Z6262 u37 37),Z1812,Z1812⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7123 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R Z4276 u36 36) u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4752 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1167,Z5655,Z1167,Z1167⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6662 u116 116),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3317,(R (R Z7648 u34 34) u46 46),Z3317,Z3317⟩⟩,⟨⟨Z486,(R Z4941 u86 86),Z486,Z486⟩,⟨Z1381,Z5830,Z1381,Z1381⟩,⟨(R u49 Z2550 49),(R (R Z6847 u34 34) u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3593⟩,⟨⟨(R Z694 u46 46),(R Z5084 u86 86),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1530,(R (R Z6088 u6 6) u46 46),Z1530,Z1530⟩,⟨(R u113 Z2953 113),(R Z6991 u6 6),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5369 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6410 u34 34),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3154 127),Z7177,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4358⟩⟩,⟨⟨⟨Z275,Z4809,Z275,Z275⟩,⟨(R Z1256 u26 26),Z5706,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u106 Z2380 106),(R (R Z6714 u6 6) u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3417,(R (R Z7709 u37 37) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z539 79),Z4987,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1421 90),Z5868,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2669 u20 20),(R (R Z6896 u6 6) u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3699⟩,⟨⟨Z719,Z5137,Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6152 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u106 Z3005 106),Z7037,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4034⟩,⟨⟨(R u84 Z906 84),(R Z5404 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z2039 40),(R Z6482 u116 116),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3226,(R Z7245 u116 116),Z3226,Z3226⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4636,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,Z5503,Z1048,Z1048⟩,⟨(R u106 Z2169 106),(R (R Z6551 u34 34) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3257 127),Z7423,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4877,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1323 90),Z5746,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6753 u68 68),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3503⟩,⟨⟨Z594,(R Z5019 u36 36),Z594,Z594⟩,⟨Z1469,(R (R Z5990 u34 34) u68 68),Z1469,Z1469⟩,⟨(R u63 Z2815 63),(R (R Z6927 u6 6) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3767⟩,⟨⟨(R u79 Z751 79),Z5183,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1753 106),(R Z6222 u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z3071,Z7106,Z3071,Z3071⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨Z88,Z4726,Z88,Z88⟩,⟨Z1141,Z5630,Z1141,Z1141⟩,⟨Z2230,Z6598,Z2230,Z2230⟩,⟨(R u63 Z3274 63),(R (R Z7627 u46 46) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4903,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1339 90),(R Z5782 u36 36),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2533 113),(R Z6818 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3560⟩,⟨⟨(R u79 Z646 79),Z5052,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,(R Z6038 u6 6),Z1502,Z1502⟩,⟨(R u54 (R u40 Z2873 40) 54),(R Z6971 u6 6),(R u54 (R u40 Z2873 40) 54),(R u54 (R u40 Z2873 40) 54)⟩,Z3860⟩,⟨⟨(R u79 Z785 79),(R Z5350 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,(R Z6274 u108 108),Z1817,Z1817⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7132 u34 34) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4298 u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4767,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5662,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2319 u37 37) u46 46),(R (R Z6674 u46 46) u108 108),(R (R Z2319 u37 37) u46 46),(R (R Z2319 u37 37) u46 46)⟩,⟨Z3325,(R (R Z7662 u37 37) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z496,(R Z4947 u86 86),Z496,Z496⟩,⟨Z1390,Z5835,Z1390,Z1390⟩,⟨Z2594,(R (R (R Z6860 u37 37) u68 68) u116 116),Z2594,Z2594⟩,Z3614⟩,⟨⟨Z702,Z5098,Z702,Z702⟩,⟨(R u90 Z1539 90),Z6104,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2965,(R (R (R Z6998 u6 6) u34 34) u116 116),Z2965,Z2965⟩,Z3974⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5374 u36 36) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2015,Z6428,Z2015,Z2015⟩,⟨(R u127 Z3165 127),(R Z7192 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4458⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),Z4836,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R Z5712 u36 36),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u106 Z2387 106),(R (R Z6719 u6 6) u68 68),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3441,(R Z7726 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z550 79),(R Z4992 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1425 84),Z5872,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6902 u6 6),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3719⟩,⟨⟨Z723,Z5145,Z723,Z723⟩,⟨Z1629,Z6167,Z1629,Z1629⟩,⟨(R u90 Z3009 90),(R Z7043 u34 34),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4062⟩,⟨⟨(R Z941 u20 20),(R Z5409 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6495 u34 34),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u63 Z3232 63),(R (R Z7283 u46 46) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4574 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),(R Z5416 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2105 u42 42),(R Z6520 u46 46),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3244 63),Z7295,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4849 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,Z5726,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6727 u6 6) u46 46) u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3460,(R (R Z7742 u34 34) u37 37),Z3460,Z3460⟩⟩,⟨⟨Z562,Z5004,Z562,Z562⟩,⟨(R u90 Z1433 90),(R Z5958 u68 68),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2743 113),(R (R Z6909 u6 6) u37 37),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3733⟩,⟨⟨(R u15 Z734 15),(R Z5153 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u88 Z1647 88),Z6184,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 Z3037 63),Z7057,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4678,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z5596,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2181 106),(R (R Z6558 u34 34) u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3263 127),(R Z7441 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4889,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1328 90),Z5751,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2511 49),(R Z6768 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3527⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z5033,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1480,(R Z6008 u68 68),Z1480,Z1480⟩,⟨(R u127 Z2837 127),(R Z6935 u6 6),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩,⟨⟨(R u79 Z757 79),Z5191,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),Z6242,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3087,(R Z7113 u108 108),Z3087,Z3087⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4741 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),Z5647,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),(R (R Z6615 u37 37) u46 46),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3295 127),(R Z7635 u37 37),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4911 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,(R Z5787 u36 36),Z1345,Z1345⟩,⟨(R u113 Z2540 113),(R Z6833 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3581⟩,⟨⟨(R u79 Z658 79),(R Z5073 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R (R Z6064 u6 6) u34 34),Z1510,Z1510⟩,⟨(R u49 Z2921 49),(R (R Z6978 u6 6) u46 46),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩,⟨⟨(R u79 Z790 79),(R Z5359 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z6290,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u63 Z3127 63),(R Z7151 u37 37),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4789 u36 36) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5671 u36 36),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2343,(R Z6687 u108 108),Z2343,Z2343⟩,⟨Z3357,(R (R Z7679 u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4955,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1401,Z5857,Z1401,Z1401⟩,⟨(R u49 Z2610 49),(R Z6884 u6 6),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨Z710,Z5126,Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6124,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u106 Z2994 106),(R (R Z7024 u6 6) u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4002⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5380 u36 36) u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2027 u104 104),(R Z6454 u34 34),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u54 Z3195 54),Z7227,(R u54 Z3195 54),(R u54 Z3195 54)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4579 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5462,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u106 Z2112 106),(R (R Z6538 u34 34) u37 37),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3250 127),(R Z7343 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4858,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1316 90),Z5730,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6733 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3488,(R (R Z7762 u34 34) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z577,Z5010,Z577,Z577⟩,⟨(R u84 Z1438 84),(R Z5966 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u54 Z2757 54),(R Z6916 u6 6),(R u54 Z2757 54),(R u54 Z2757 54)⟩,Z3758⟩,⟨⟨(R u79 Z744 79),Z5167,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6198,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3051 127),Z7067,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4110⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4694,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1075,Z5605,Z1075,Z1075⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6568 u34 34),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3267 63),Z7577,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4893,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1332 90),(R Z5766 u36 36),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2525 113),(R (R Z6788 u68 68) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3538⟩,⟨⟨(R u15 Z621 15),Z5044,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,(R (R Z6018 u68 68) u116 116),Z1493,Z1493⟩,⟨(R u127 Z2849 127),(R (R Z6943 u6 6) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩,⟨⟨(R u15 Z762 15),(R Z5316 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1799,Z6250,Z1799,Z1799⟩,⟨Z3096,(R Z7118 u34 34),Z3096,Z3096⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4748,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),Z5651,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2252,(R Z6654 u108 108),Z2252,Z2252⟩,⟨(R u127 Z3299 127),Z7642,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z460,Z4920,Z460,Z460⟩,⟨Z1364,Z5826,Z1364,Z1364⟩,⟨(R u49 Z2545 49),(R Z6838 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3587⟩,⟨⟨Z671,(R Z5080 u86 86),Z671,Z671⟩,⟨Z1520,(R (R Z6083 u6 6) u108 108),Z1520,Z1520⟩,⟨(R u113 Z2946 113),(R (R Z6987 u6 6) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩,⟨⟨(R u79 Z794 79),(R (R Z5363 u36 36) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1913,(R Z6310 u34 34),Z1913,Z1913⟩,⟨(R u127 Z3151 127),(R (R Z7167 u46 46) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4338⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4797 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,Z5703,Z1235,Z1235⟩,⟨(R u106 Z2375 106),(R Z6700 u46 46),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3397,(R (R Z7692 u34 34) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z519 15),Z4979,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5862,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2635 113),(R Z6889 u6 6),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3690⟩,⟨⟨Z716,Z5134,Z716,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6140 u37 37),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R (R Z7031 u6 6) u46 46) u116 116),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z4018⟩,⟨⟨(R Z889 u26 26),(R Z5394 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6474 u108 108),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z3222,(R Z7238 u34 34),Z3222,Z3222⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4588 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z5471 u36 36),Z1025,Z1025⟩,⟨Z2135,(R Z6548 u34 34),Z2135,Z2135⟩,⟨(R u127 Z3254 127),Z7411,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4865 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1320 90),Z5743,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2454,(R Z6747 u68 68),Z2454,Z2454⟩,⟨Z3495,(R (R Z7816 u37 37) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z585,(R Z5016 u36 36),Z585,Z585⟩,⟨Z1464,(R Z5980 u68 68),Z1464,Z1464⟩,⟨(R u54 (R u38 Z2773 38) 54),(R Z6921 u6 6),(R u54 (R u38 Z2773 38) 54),(R u54 (R u38 Z2773 38) 54)⟩,Z3763⟩,⟨⟨(R u79 Z748 79),Z5178,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6214 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z3062 127),Z7081,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1094 54),(R Z5614 u36 36),(R u54 Z1094 54),(R u54 Z1094 54)⟩,⟨Z2212,(R Z6584 u108 108),Z2212,Z2212⟩,⟨(R u63 Z3271 63),(R Z7596 u34 34),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4900,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1336 90),(R Z5777 u36 36),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u113 Z2529 113),(R (R Z6813 u68 68) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3553⟩,⟨⟨(R u15 Z634 15),Z5049,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,(R Z6028 u68 68),Z1497,Z1497⟩,⟨Z2859,(R (R Z6961 u6 6) u34 34),Z2859,Z2859⟩,Z3849⟩,⟨⟨(R u15 Z766 15),(R (R Z5342 u36 36) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,(R Z6264 u37 37),Z1813,Z1813⟩,⟨(R Z3119 u116 116),(R Z7124 u46 46),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4756,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1168,Z5659,Z1168,Z1168⟩,⟨Z2295,(R Z6663 u116 116),Z2295,Z2295⟩,⟨Z3318,(R (R Z7649 u34 34) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4942 u36 36) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1387,Z5831,Z1387,Z1387⟩,⟨(R u113 Z2575 113),(R (R Z6857 u37 37) u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3594⟩,⟨⟨(R (R Z695 u6 6) u46 46),(R Z5085 u86 86),(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨(R u90 Z1532 90),(R (R Z6091 u6 6) u116 116),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2956 113),(R (R (R Z6993 u6 6) u34 34) u37 37),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5370 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6412 u34 34),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3162 127),(R Z7183 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4422⟩⟩,⟨⟨⟨Z284,Z4810,Z284,Z284⟩,⟨(R Z1257 u26 26),Z5707,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u106 Z2381 106),(R (R Z6715 u6 6) u68 68),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3418,(R Z7720 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z543 79),Z4988,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5869,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6898 u6 6) u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3704⟩,⟨⟨Z720,(R Z5138 u36 36),Z720,Z720⟩,⟨Z1606,(R Z6156 u46 46),Z1606,Z1606⟩,⟨(R u90 Z3006 90),Z7038,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4038⟩,⟨⟨Z917,(R Z5405 u86 86),Z917,Z917⟩,⟨(R u40 Z2040 40),Z6490,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3227 u118 118),Z7247,(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4638,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,Z5506,Z1063,Z1063⟩,⟨(R u106 Z2170 106),(R (R Z6552 u34 34) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3258 127),(R Z7429 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4878,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1324 90),Z5747,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2503 u108 108),(R (R Z6754 u34 34) u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3505⟩,⟨⟨Z603,(R Z5020 u36 36),Z603,Z603⟩,⟨Z1470,(R (R Z5992 u34 34) u68 68),Z1470,Z1470⟩,⟨(R u63 Z2820 63),(R (R Z6928 u6 6) u46 46),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3774⟩,⟨⟨(R u79 Z752 79),Z5187,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1761 u102 102),(R Z6223 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z3082,Z7107,Z3082,Z3082⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4730,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,Z5631,Z1142,Z1142⟩,⟨Z2235,Z6600,Z2235,Z2235⟩,⟨(R u127 Z3291 127),(R Z7629 u46 46),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4905 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1340 90),(R Z5783 u36 36),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u113 Z2534 113),(R (R Z6819 u34 34) u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩,⟨⟨(R u79 Z647 79),Z5053,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z6040 u6 6),Z1503,Z1503⟩,⟨(R u40 Z2876 40),(R (R Z6972 u6 6) u34 34),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3861⟩,⟨⟨(R u79 Z786 79),(R Z5351 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6276 u108 108),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7134 u34 34) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z4299 u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4784 u86 86),Z194,Z194⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5664 u36 36),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2326,(R (R Z6675 u46 46) u108 108),Z2326,Z2326⟩,⟨Z3328,(R (R Z7664 u37 37) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z497 90),(R Z4948 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1392,Z5837,Z1392,Z1392⟩,⟨(R u49 Z2595 49),(R (R (R Z6874 u46 46) u68 68) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3615⟩,⟨⟨Z704,Z5116,Z704,Z704⟩,⟨Z1542,Z6106,Z1542,Z1542⟩,⟨Z2966,(R (R Z7000 u6 6) u34 34),Z2966,Z2966⟩,Z3978⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5376 u36 36) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,(R Z6430 u108 108),Z2016,Z2016⟩,⟨(R u127 Z3166 127),(R Z7197 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4466⟩⟩,⟨⟨⟨(R (R Z297 u86 86) u102 102),Z4837,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1264 90),(R Z5713 u36 36),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2390,(R (R Z6720 u6 6) u68 68),Z2390,Z2390⟩,⟨Z3451,(R (R Z7727 u46 46) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z551 79),Z4999,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1426,Z5891,Z1426,Z1426⟩,⟨Z2700,(R Z6904 u6 6),Z2700,Z2700⟩,Z3722⟩,⟨⟨(R u15 Z726 15),Z5146,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),Z6168,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7048 u108 108),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z4074⟩,⟨⟨(R u84 Z948 84),(R Z5412 u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z2050 40),(R Z6514 u108 108),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3234 63),(R (R Z7284 u108 108) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22995 ok22995)
