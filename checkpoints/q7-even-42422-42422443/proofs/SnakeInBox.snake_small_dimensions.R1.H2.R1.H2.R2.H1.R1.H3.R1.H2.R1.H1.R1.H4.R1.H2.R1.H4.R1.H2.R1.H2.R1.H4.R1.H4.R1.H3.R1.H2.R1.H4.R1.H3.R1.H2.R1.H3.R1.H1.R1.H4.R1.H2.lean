import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s18921 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135024766928781398) (lf 155653) (lf 155653)) (node (lf 33538661834773) (lf 122609640079442) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827035) (lf 909834881834975292) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 10403029131) (lf 9150422829054728552500) (lf 10403029131) (lf 10403029131)) (node (lf 1126004372998078618) (lf 8707754990291166740488) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13282196221107966115880) (lf 3342663)) (node (node (lf 14429642899) (lf 105012755988492) (lf 14429642899) (lf 14429642899)) (node (lf 5973286921) (lf 1062947375842476052) (lf 5973286921) (lf 5973286921)) (lf 68727597867061) (lf 107212047712272)) (node (node (lf 819750800901554310) (lf 1004411579695415334) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569875) (lf 111056580591652) (lf 14698569875) (lf 14698569875)) (lf 114852675792889672658419772) (lf 981883685752750132))) (node (node (node (lf 1335435) (lf 963849490866176016) (lf 1335435) (lf 1335435)) (node (lf 12349513906) (lf 74769206771720) (lf 12349513906) (lf 12349513906)) (node (lf 106994141370981130044981282) (lf 8707755023276515573828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 1171471) (lf 8265006136212335362102) (lf 1171471) (lf 1171471)) (node (lf 1581247) (lf 765688906493804556) (lf 1581247) (lf 1581247)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 12550627475) (lf 122606955347988) (lf 12550627475) (lf 12550627475)) (node (lf 1053962173196812426) (lf 1062957271447273492) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8121147495) (lf 1116999919636250640)) (node (node (lf 32438747488267) (lf 882803388063408178) (lf 32438747488267) (lf 32438747488267)) (node (lf 65426781003847) (lf 882796790993616934) (lf 65426781003847) (lf 65426781003847)) (lf 2105595) (lf 981884785264377910))) (node (node (node (lf 13221601413) (lf 9150666003643397701648) (lf 13221601413) (lf 13221601413)) (node (lf 100617327796375) (lf 891787497707962376) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 8707854105766852788298) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440943)) (node (node (lf 1224996691971768328) (lf 8043744296414825070664) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 680003) (lf 7748542315054057996300) (lf 680003) (lf 680003)) (lf 7449731119) (lf 3342697)) (node (node (lf 1826971) (lf 134153237331988) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 1062940778772611108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8121147481) (lf 117660831105064)) (node (node (lf 61026049810471) (lf 105015709204536) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626206978123) (lf 9002839868166017318962) (lf 67626206978123) (lf 67626206978123)) (lf 8658067577) (lf 1116994973108994106))) (node (node (node (lf 1122313) (lf 1117002666804314152) (lf 1122313) (lf 1122313)) (node (lf 136902151184567) (lf 7231925392399170682888) (lf 136902151184567) (lf 136902151184567)) (lf 843847) (lf 3350935)) (node (node (lf 945853788618670227) (lf 122606687084582) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 98531217821735768159698950) (lf 134148203511828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1990771) (lf 3187075)) (node (node (lf 1466531) (lf 122609640030244) (lf 1466531) (lf 1466531)) (node (lf 16174882961) (lf 1098979471933243428) (lf 16174882961) (lf 16174882961)) (lf 8255135803) (lf 878307492130979886)) (node (node (lf 92484965266054652776169490) (lf 1004423676336767044) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8389369947) (lf 9002902918560800620594) (lf 8389369947) (lf 8389369947)) (lf 17249018049) (lf 1135012670153392192)))) (node (node (node (node (lf 286739) (lf 1135026963804553306) (lf 286739) (lf 286739)) (node (lf 64324987412501) (lf 1099000918718709842) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555800609) (lf 1062957271447273532) (lf 53332555800609) (lf 53332555800609)) (lf 3293453)) (node (node (lf 11476885643) (lf 9150449850652492824628) (lf 11476885643) (lf 11476885643)) (node (lf 68723570860085) (lf 1062924286098604040) (lf 68723570860085) (lf 68723570860085)) (lf 7315742795) (lf 3457359)) (node (node (lf 12416376969) (lf 882810539720867852) (lf 12416376969) (lf 12416376969)) (node (lf 13490495625) (lf 1098979471933243412) (lf 13490495625) (lf 13490495625)) (lf 13724936103172250566708) (lf 819744752043212816)) (node (node (lf 8486322024707295297670) (lf 122606687289382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482323) (lf 134148203937828) (lf 16443482323) (lf 16443482323)) (lf 139105067180253) (lf 1080971125033140276))) (node (node (node (lf 1089541) (lf 1134986279256391696) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 828737101985120264) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 8707773037675025088580) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 5301985295) (lf 7379562422871689527354) (lf 5301985295) (lf 5301985295)) (node (lf 1581121) (lf 891789696731414540) (lf 1581121) (lf 1581121)) (lf 8389533805) (lf 3490145)) (node (node (lf 1261708) (lf 14965768212) (lf 1261708) (lf 1261708)) (node (lf 5033730061) (lf 1062960569982205972) (lf 5033730061) (lf 5033730061)) (lf 7986798679) (lf 107214061027368)) (node (node (lf 10994736874783047434250) (lf 1004411580500721714) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 999917328870719638) (lf 1062940778772791334) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105535) (lf 1116992774085738550))) (node (node (node (lf 4765048839) (lf 900818886352863272) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 1062924286098178056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 827461) (lf 3227955)) (node (node (lf 1187981) (lf 9150566955237920948296) (lf 1187981) (lf 1187981)) (node (lf 1728707) (lf 8707809035685718540300) (lf 1728707) (lf 1728707)) (lf 16040943791) (lf 3408241)) (node (node (lf 1564815) (lf 105014769303588) (lf 1564815) (lf 1564815)) (node (lf 16040714439) (lf 828760191729549348) (lf 16040714439) (lf 16040714439)) (lf 8120901689) (lf 123158389325864)) (node (node (lf 11745452199) (lf 122608834625596) (lf 11745452199) (lf 11745452199)) (node (lf 121510733439131) (lf 990889780730888242) (lf 121510733439131) (lf 121510733439131)) (lf 8658034801) (lf 900827140743299136))) (node (node (node (lf 9731907719) (lf 1117024657037197352) (lf 9731907719) (lf 9731907719)) (node (lf 16711688377) (lf 801715506368626696) (lf 16711688377) (lf 16711688377)) (lf 16040911015) (lf 3473729)) (node (node (lf 1243022085866012676) (lf 105012487421960) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8486466154191170060422) (lf 91265370996756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7718199347) (lf 3441021)) (node (node (lf 10773348927599102173218) (lf 122610311200804) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 131955221397648) (lf 5906071588) (lf 131955221397648) (lf 131955221397648)) (lf 16846315739) (lf 1008901984982138926)) (node (node (lf 100617462112403) (lf 1099000917779185732) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810651) (lf 9002920932959310135346) (lf 1810651) (lf 1810651)) (lf 3162371) (lf 1008916280780783688)))) (node (node (node (node (lf 1204357) (lf 1135030262339436640) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 129757338239064) (lf 31339638464533) (lf 31339638464533)) (node (lf 12987084341976450662432) (lf 111056580591676) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3490065)) (node (node (lf 1155085) (lf 9298059832039456702516) (lf 1155085) (lf 1155085)) (node (lf 1423205656265465914) (lf 1062926485121302540) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 7181262891) (lf 3277139)) (node (node (lf 12349259912) (lf 1004423672578670604) (lf 12349259912) (lf 12349259912)) (node (lf 7181295691) (lf 115454224334868) (lf 7181295691) (lf 7181295691)) (lf 139104933028021) (lf 878307490117713936)) (node (node (lf 31338833174537) (lf 1099000915765919782) (lf 31338833174537) (lf 31338833174537)) (node (lf 14765670596) (lf 7453250308979743342630) (lf 14765670596) (lf 14765670596)) (lf 1153060609606975724) (lf 1135014320561684532))) (node (node (node (lf 4630585349) (lf 8855256889685120040976) (lf 4630585349) (lf 4630585349)) (node (lf 65424633258023) (lf 74772696432648) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892547) (lf 1062957271447437380) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 13892706439) (lf 8043681241621995257920) (lf 13892706439) (lf 13892706439)) (node (lf 11806492703664705601568) (lf 7305793435686459179020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16980484331) (lf 3195235)) (node (node (lf 1802380) (lf 122609103093780) (lf 1802380) (lf 1802380)) (node (lf 7315628101) (lf 1098999263142838292) (lf 7315628101) (lf 7315628101)) (lf 16712130791) (lf 107214866432040)) (node (node (lf 8633913991695749628042) (lf 122607492595762) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53332287348809) (lf 801734196187250730) (lf 53332287348809) (lf 53332287348809)) (lf 2056383) (lf 900822190994817082))) (node (node (node (lf 11208302727) (lf 1135006070465789992) (lf 11208302727) (lf 11208302727)) (node (lf 31339772813353) (lf 747672310840082440) (lf 31339772813353) (lf 31339772813353)) (lf 7852564549) (lf 3473719)) (node (node (lf 5570207763) (lf 9298276015816687157320) (lf 5570207763) (lf 5570207763)) (node (lf 13490495621) (lf 97859890610196) (lf 13490495621) (lf 13490495621)) (lf 1974385) (lf 3539313)) (node (node (lf 6510092321) (lf 14965768228) (lf 6510092321) (lf 6510092321)) (node (lf 15101190345) (lf 909824986230177828) (lf 15101190345) (lf 15101190345)) (lf 1153058410315284664) (lf 136352529055784)) (node (node (lf 1433745) (lf 1004411581708681284) (lf 1433745) (lf 1433745)) (node (lf 9224371956933029675210) (lf 7748515314347014651954) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8657969217) (lf 981890282822516800))) (node (node (node (lf 13490069641) (lf 7379562416274619760686) (lf 13490069641) (lf 13490069641)) (node (lf 33539064422427) (lf 9002839845076273135624) (lf 33539064422427) (lf 33539064422427)) (lf 1108016365720617126) (lf 3178821)) (node (node (lf 3691175943) (lf 1004393985495842824) (lf 3691175943) (lf 3691175943)) (node (lf 4899528773) (lf 1098971775351734292) (lf 4899528773) (lf 4899528773)) (lf 16443662547) (lf 3383707)) (node (node (lf 1368103) (lf 134155384815652) (lf 1368103) (lf 1368103)) (node (lf 50033618214931) (lf 891820483057057828) (lf 50033618214931) (lf 50033618214931)) (lf 16846119099) (lf 1135002774548742190)) (node (node (lf 8929043885775664726162) (lf 1004423676470984774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16980386013) (lf 990889780731117618) (lf 16980386013) (lf 16980386013)) (lf 3285391) (lf 1008919579315667022)))) (node (node (node (node (lf 1204359) (lf 1135039060579942512) (lf 1204359) (lf 1204359)) (node (lf 64325524299813) (lf 1099000919389798492) (lf 64325524299813) (lf 64325524299813)) (node (lf 876645) (lf 134148203937852) (lf 876645) (lf 876645)) (lf 3293461)) (node (node (lf 1155211) (lf 9150666023434607001652) (lf 1155211) (lf 1155211)) (node (lf 532543) (lf 909804095509135372) (lf 532543) (lf 532543)) (lf 15906726059) (lf 3277145)) (node (node (lf 1269907) (lf 14965571604) (lf 1269907) (lf 1269907)) (node (lf 129207314768011) (lf 134148203708436) (lf 129207314768011) (lf 129207314768011)) (lf 16980549813) (lf 981891930814890000)) (node (node (lf 3825541157) (lf 105014769680426) (lf 3825541157) (lf 3825541157)) (node (lf 1761367) (lf 7453286337776762372134) (lf 1761367) (lf 1761367)) (lf 1153060609204256988) (lf 900819991971561526))) (node (node (node (lf 4630683653) (lf 8265042144118633463824) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 765686706262540296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925283) (lf 8707854103567829532742) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 10035172900632860393480) (lf 8265105220901695832128) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1597507) (lf 8117450174931155845132) (lf 1597507) (lf 1597507)) (lf 1135039063399416036) (lf 3342691)) (node (node (lf 86441664369572614215221262) (lf 14965997588) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1495254456089477132) (lf 91263491948580) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 16577781975) (lf 109964249595944)) (node (node (lf 1941645) (lf 1098976173398679602) (lf 1941645) (lf 1941645)) (node (lf 1549304248486510664) (lf 7453367404769078444074) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 1958111) (lf 981886984287633466))) (node (node (node (lf 11208417415) (lf 1080966172666970152) (lf 11208417415) (lf 11208417415)) (node (lf 35737953542185) (lf 6567806576947399835656) (lf 35737953542185) (lf 35737953542185)) (lf 15906676933) (lf 3178813)) (node (node (lf 14161207443) (lf 9298140915524447191126) (lf 14161207443) (lf 14161207443)) (node (lf 56630687883271) (lf 108856349065236) (lf 56630687883271) (lf 56630687883271)) (lf 1974511) (lf 3309941)) (node (node (lf 352291) (lf 122608834625572) (lf 352291) (lf 352291)) (node (lf 15101190289) (lf 1062947375842476068) (lf 15101190289) (lf 15101190289)) (lf 2056315) (lf 878300895061114926)) (node (node (lf 1974417) (lf 1004418178778546244) (lf 1974417) (lf 1974417)) (node (lf 9224371956382669815962) (lf 9002893911361545863218) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050849) (lf 1080969474624847936))) (node (node (node (lf 2885787659) (lf 6863008549512073887796) (lf 2885787659) (lf 2885787659)) (node (lf 102816351084699) (lf 882780299661443080) (lf 102816351084699) (lf 102816351084699)) (lf 8120770601) (lf 3162439)) (node (node (lf 1237127) (lf 1062972116733624328) (lf 1237127) (lf 1237127)) (node (lf 4899528713) (lf 909824986230177812) (lf 4899528713) (lf 4899528713)) (lf 16846315731) (lf 3506559)) (node (node (lf 56628003266567) (lf 1004400584578973734) (lf 56628003266567) (lf 56628003266567)) (node (lf 12470512451469747699730) (lf 1062957271447273508) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 68727329366077) (lf 864790095440904244)) (node (node (lf 33538930286643) (lf 1004423676739420234) (lf 33538930286643) (lf 33538930286643)) (node (lf 778331) (lf 101160975827000) (lf 778331) (lf 778331)) (lf 3383707) (lf 981902379597906006))))) (node (node (node (node (node (lf 90119) (lf 1008926174237950042) (lf 90119) (lf 90119)) (node (lf 64325524299827) (lf 1004423677276291154) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827031) (lf 945863679390810172) (lf 1827031) (lf 1827031)) (lf 3293449)) (node (node (lf 11476770955) (lf 9297996781644673400884) (lf 11476770955) (lf 11476770955)) (node (lf 1126004372998013082) (lf 909801897425715208) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 13282196226605658472488) (lf 3539277)) (node (node (lf 12282159239) (lf 122604942032908) (lf 12282159239) (lf 12282159239)) (node (lf 13490512069) (lf 1098976173398310932) (lf 13490512069) (lf 13490512069)) (lf 13724936103172250681444) (lf 783715955024183312)) (node (node (lf 1035927981531652258) (lf 1004413778718703654) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16309182611) (lf 1062960569982205988) (lf 16309182611) (lf 16309182611)) (lf 114852675792889672658288700) (lf 1008905283517022260))) (node (node (node (lf 1597579) (lf 1008885487810969616) (lf 1597579) (lf 1597579)) (node (lf 134152768102578) (lf 747672307484491784) (lf 134152768102578) (lf 134152768102578)) (node (lf 1892581) (lf 7748542345840383574084) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 3154255887) (lf 9150485880549023481910) (lf 3154255887) (lf 3154255887)) (node (lf 1564859) (lf 801717703512834060) (lf 1564859) (lf 1564859)) (lf 1941613) (lf 3375457)) (node (node (lf 14698111123) (lf 105015306240020) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 1098986069003108372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147479) (lf 1134996725959720976)) (node (node (lf 58827831894059) (lf 882810542271004722) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211661586583) (lf 891803990382575654) (lf 118211661586583) (lf 118211661586583)) (lf 2105591) (lf 1008906383028650038))) (node (node (node (lf 1105927) (lf 810743593928343592) (lf 1105927) (lf 1105927)) (node (lf 7010591510958326464662) (lf 909801896485879816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876069) (lf 3457327)) (node (node (lf 9731956873) (lf 8855401035659521736776) (lf 9731956873) (lf 9731956873)) (node (lf 1614019) (lf 909804096448970764) (lf 1614019) (lf 1614019)) (lf 16175194347) (lf 3244397)) (node (node (lf 1237135) (lf 134155384815636) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 801734195516096548) (lf 13893198023) (lf 13893198023)) (lf 8121131097) (lf 119857706909736)) (node (node (lf 11142328850567594852390) (lf 122607895248952) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398212635) (lf 882803388063383602) (lf 51133398212635) (lf 51133398212635)) (lf 8658067569) (lf 1116999922454822970))) (node (node (node (lf 40134926016521) (lf 1080987063388209192) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622839) (lf 7305712368694143107080) (lf 16711622839) (lf 16711622839)) (lf 843815) (lf 3375425)) (node (node (lf 151734014066692) (lf 107764958093380) (lf 151734014066692) (lf 151734014066692)) (node (lf 127008023060679) (lf 801731996492808212) (lf 127008023060679) (lf 127008023060679)) (lf 7852679251) (lf 3219847)) (node (node (lf 29139809902597) (lf 12818513956) (lf 29139809902597) (lf 29139809902597)) (node (lf 16175079569) (lf 107756703416356) (lf 16175079569) (lf 16175079569)) (lf 16980599019) (lf 963865988708352046)) (node (node (lf 92487031319406406334308386) (lf 1062957277017636932) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8389402717) (lf 7748542335944778924082) (lf 8389402717) (lf 8389402717)) (lf 17248952545) (lf 1135014321366990912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080987066810892384) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286629) (lf 120959097602136) (lf 33538930286629) (lf 33538930286629)) (node (lf 12987084341976450695256) (lf 909835981346619452) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3375377)) (node (node (lf 13624369291) (lf 8265042163909842763828) (lf 13624369291) (lf 13624369291)) (node (lf 68723839311925) (lf 76969840640012) (lf 68723839311925) (lf 68723839311925)) (lf 7315742763) (lf 3490127)) (node (node (lf 12349259912) (lf 1004410478438940684) (lf 12349259912) (lf 12349259912)) (node (lf 110514207752328) (lf 107756703416340) (lf 110514207752328) (lf 110514207752328)) (lf 139104933028083) (lf 878301992559493136)) (node (node (lf 31338833174565) (lf 1004423674323501094) (lf 31338833174565) (lf 31338833174565)) (node (lf 16443400389) (lf 6567806593440074252326) (lf 16443400389) (lf 16443400389)) (lf 141304224653533) (lf 1116991674574110772))) (node (node (node (lf 872488965) (lf 8855220860888101011472) (lf 872488965) (lf 872488965)) (node (lf 31339772796967) (lf 74770817384456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876131) (lf 945863679793578052) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 13892722831) (lf 8265006138411358617658) (lf 13892722831) (lf 13892722831)) (node (lf 70922862567457) (lf 909804095509331980) (lf 70922862567457) (lf 70922862567457)) (lf 13429788193594314408036) (lf 3514795)) (node (node (lf 14765211788) (lf 107764957872148) (lf 14765211788) (lf 14765211788)) (node (lf 7315628107) (lf 1098989367538040852) (lf 7315628107) (lf 7315628107)) (lf 7986798647) (lf 98966985670696)) (node (node (lf 10994736881380117200906) (lf 1004413779524010034) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1108007568553951382) (lf 1098969576328626214) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056439) (lf 1135007172595253302))) (node (node (node (lf 79187223900077411688054791) (lf 1008905279020367912) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 9076653868811560468630) (lf 1098953083654012936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 827429) (lf 3309875)) (node (node (lf 1187977) (lf 9298140907827865796680) (lf 1187977) (lf 1187977)) (node (lf 1613893) (lf 990868890010189836) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 3457393)) (node (node (lf 999903581216882830) (lf 105015306240036) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 13893165199) (lf 97860561813540) (lf 13893165199) (lf 13893165199)) (lf 136905775554745) (lf 131952334995496)) (node (node (lf 11745419407) (lf 12818513980) (lf 11745419407) (lf 11745419407)) (node (lf 138003542139083) (lf 1098976173398392882) (lf 138003542139083) (lf 138003542139083)) (lf 8658034785) (lf 927847087293972544))) (node (node (node (lf 13490004103) (lf 6862999539014284247086) (lf 13490004103) (lf 13490004103)) (node (lf 1116998273120780468) (lf 8117369107938839773192) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16577781959) (lf 3506497)) (node (node (lf 151736094466052) (lf 74773166194696) (lf 151736094466052) (lf 151736094466052)) (node (lf 8486466157489704943750) (lf 1062940778772611092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 111830139851395719213236274) (lf 3506557)) (node (node (lf 10773348921001831055364) (lf 129755190755364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131956429406352) (lf 120952453562404) (lf 131956429406352) (lf 131956429406352)) (lf 16846315707) (lf 1008913530592428078)) (node (node (lf 133603213598867) (lf 1004413780866187334) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353243) (lf 945853784188928050) (lf 16980353243) (lf 16980353243)) (lf 3187075) (lf 1117002671837872200)))) (node (node (node (node (lf 1335429) (lf 1135030264486920288) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 134153237332056) (lf 64325255864357) (lf 64325255864357)) (node (lf 17248821469) (lf 990902974870536252) (lf 17248821469) (lf 17248821469)) (lf 3522833)) (node (node (lf 1140957195) (lf 9150512901047276126260) (lf 1140957195) (lf 1140957195)) (node (lf 1423205656064114740) (lf 1098955282677137420) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 16040960235) (lf 3293523)) (node (node (lf 1507464) (lf 1062972117002059788) (lf 1507464) (lf 1507464)) (node (lf 7181393995) (lf 5906071572) (lf 7181393995) (lf 7181393995)) (lf 16712114405) (lf 927831143100301328)) (node (node (lf 3825541159) (lf 93464864194602) (lf 3825541159) (lf 3825541159)) (node (lf 16376365266) (lf 8707628905994274553894) (lf 16376365266) (lf 16376365266)) (lf 1153060609606975708) (lf 837769597188259894))) (node (node (node (lf 1409392645) (lf 9150404794865009737744) (lf 1409392645) (lf 1409392645)) (node (lf 93694038668630720082395158) (lf 1062924286098046984) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892515) (lf 1098986069003272260) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 13892968591) (lf 8265042170506912530496) (lf 13892968591) (lf 13892968591)) (node (lf 11806492703664705568800) (lf 7453367388276404027404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104396091621) (lf 3228003)) (node (node (lf 270359) (lf 115461539381268) (lf 270359) (lf 270359)) (node (lf 6241689613) (lf 1099008059235991572) (lf 6241689613) (lf 6241689613)) (lf 16712130775) (lf 105564055535656)) (node (node (lf 1400973) (lf 1004423675128807474) (lf 1400973) (lf 1400973)) (node (lf 66526963769431) (lf 7231925411090868355114) (lf 66526963769431) (lf 66526963769431)) (lf 2023663) (lf 900827140340645946))) (node (node (node (lf 13355786375) (lf 837769590141796392) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558569) (lf 8117315064743311228936) (lf 35737953558569) (lf 35737953558569)) (lf 7852564517) (lf 3522871)) (node (node (lf 5570256915) (lf 9150548944137946316878) (lf 5570256915) (lf 5570256915)) (node (lf 15369543813) (lf 101158828146708) (lf 15369543813) (lf 15369543813)) (lf 7584211053) (lf 3424627)) (node (node (lf 1335331) (lf 107764957872164) (lf 1335331) (lf 1335331)) (node (lf 16174932169) (lf 945853783786012708) (lf 16174932169) (lf 16174932169)) (lf 136905708437688) (lf 138549404860456)) (node (node (lf 1974447) (lf 909834889686761540) (lf 1974447) (lf 1974447)) (node (lf 8191345281055680184474) (lf 882803389405626418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8657838145) (lf 981891934036115520))) (node (node (node (lf 900799099506311300) (lf 8265042160611307880494) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 67624059232299) (lf 909801896486076424) (lf 67624059232299) (lf 67624059232299)) (lf 8121098313) (lf 3260741)) (node (node (lf 5838659591) (lf 1004411577682149384) (lf 5838659591) (lf 5838659591)) (node (lf 40136939708425) (lf 97860561813524) (lf 40136939708425) (lf 40136939708425)) (lf 16443662515) (lf 3408255)) (node (node (lf 30239724216359) (lf 1004396186532397094) (lf 30239724216359) (lf 30239724216359)) (node (lf 63227757748243) (lf 909834881834975268) (lf 63227757748243) (lf 63227757748243)) (lf 9298289549712696230074) (lf 819754099167117364)) (node (node (lf 8929061900174174208146) (lf 1062972120894373958) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2072797) (lf 1098976173398622258) (lf 2072797) (lf 2072797)) (lf 3293443) (lf 1135020366734786638)))) (node (node (node (node (lf 1335431) (lf 1135043456478969976) (lf 1335431) (lf 1335431)) (node (lf 64325524299797) (lf 1099008064269221996) (lf 64325524299797) (lf 64325524299797)) (node (lf 942181) (lf 1098999263142838332) (lf 942181) (lf 942181)) (lf 3326229)) (node (node (lf 9731940485) (lf 9298239976024551850036) (lf 9731940485) (lf 9731940485)) (node (lf 516155) (lf 76971719819276) (lf 516155) (lf 516155)) (lf 16040943819) (lf 3359067)) (node (node (lf 1269899) (lf 105014500835348) (lf 1269899) (lf 1269899)) (node (lf 1053962173398212802) (lf 891820483057057812) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 9298276040563618513076) (lf 1008895936393117712)) (node (node (lf 2751766537) (lf 1098983323848310826) (lf 2751766537) (lf 2751766537)) (node (lf 48934106587207) (lf 8707664934791293583398) (lf 48934106587207) (lf 48934106587207)) (lf 1056879) (lf 900827140072210486))) (node (node (node (lf 4630814725) (lf 8855401004873196158992) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 801715503818375176) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990851) (lf 8707809069770579001418) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 1224988445433233416) (lf 9150593972437638709312) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 565315) (lf 8707745985290935238668) (lf 565315) (lf 565315)) (lf 7584211023) (lf 3178857)) (node (node (lf 1269911) (lf 122610311200788) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 882796790993436708) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 113260637044776)) (node (node (lf 15839084684) (lf 1099000916571226162) (lf 15839084684) (lf 15839084684)) (node (lf 1549304248956297288) (lf 882798991359115306) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 1827007) (lf 1008908582051905594))) (node (node (node (lf 13355901063) (lf 900825483422728232) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023593) (lf 7305676339897124077576) (lf 66524816023593) (lf 66524816023593)) (lf 16443547845) (lf 3244349)) (node (node (lf 12013756563) (lf 8855446079352376918102) (lf 12013756563) (lf 12013756563)) (node (lf 98531217821735768226848834) (lf 111055640756244) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 17248952557) (lf 3342709)) (node (node (lf 417827) (lf 111063492804644) (lf 417827) (lf 417827)) (node (lf 16174932113) (lf 1098976173398310948) (lf 16174932113) (lf 16174932113)) (lf 8389615707) (lf 819750800632234030)) (node (node (lf 131954281660560) (lf 107758045659199) (lf 131954281660560) (lf 131954281660560)) (node (lf 1810525) (lf 7748524321546269409330) (lf 1810525) (lf 1810525)) (lf 17249050817) (lf 1080971125838446656))) (node (node (node (lf 5033271307) (lf 9150404814656219037748) (lf 5033271307) (lf 5033271307)) (node (lf 138001260109995) (lf 8117450172732132589576) (lf 138001260109995) (lf 138001260109995)) (lf 13282196226605658701896) (lf 3211591)) (node (node (lf 1499287) (lf 1098983321566609416) (lf 1499287) (lf 1499287)) (node (lf 5973286981) (lf 945853783786012692) (lf 5973286981) (lf 5973286981)) (lf 16846315699) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 1004403883113906214) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470512453668770955282) (lf 1098986069003108388) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 68727329235005) (lf 900827139937992756)) (node (node (lf 31339638579237) (lf 1062972121162809418) (lf 31339638579237) (lf 31339638579237)) (node (lf 778327) (lf 1098979471933276216) (lf 778327) (lf 778327)) (lf 3408135) (lf 1008923977362178134))))) (node (node (node (node (node (lf 155655) (lf 1008926176385433690) (lf 155655) (lf 155655)) (node (lf 29140480991253) (lf 1062972121699680338) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 107758045659196) (lf 1827023) (lf 1827023)) (lf 3326217)) (node (node (lf 13624254603) (lf 7379562419573154644020) (lf 13624254603) (lf 13624254603)) (node (lf 35738222026805) (lf 8707773004689676255240) (lf 35738222026805) (lf 35738222026805)) (lf 13282196226605524254760) (lf 3359055)) (node (node (lf 14429642887) (lf 1004393985764278284) (lf 14429642887) (lf 14429642887)) (node (lf 110514274869385) (lf 101159096746004) (lf 110514274869385) (lf 110514274869385)) (lf 13724918087124272316468) (lf 810737552788455440)) (node (node (lf 1035923583015338118) (lf 945860936248999974) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 1062964968028782628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 114852675792889672121417788) (lf 1008913530995081268))) (node (node (node (lf 1597587) (lf 1080943082922639376) (lf 1597587) (lf 1597587)) (node (lf 16376045746) (lf 765686706262409224) (lf 16376045746) (lf 16376045746)) (node (lf 1925349) (lf 909834882774548548) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 5301739535) (lf 8855446061760190873654) (lf 5301739535) (lf 5301739535)) (node (lf 1564855) (lf 9002812825677532119052) (lf 1564855) (lf 1564855)) (lf 68727060930667) (lf 3408225)) (node (node (lf 14698373275) (lf 122607492284436) (lf 14698373275) (lf 14698373275)) (node (lf 6241738821) (lf 108857557303316) (lf 6241738821) (lf 6241738821)) (lf 8121147447) (lf 1135014318145765392)) (node (node (lf 10994520702000933650442) (lf 882803389875388466) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 135804116066455) (lf 909818389160493094) (lf 135804116066455) (lf 135804116066455)) (lf 2105583) (lf 1008913531129298998))) (node (node (node (lf 2617319431) (lf 837768490630152232) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925158) (lf 74772696563720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 893029) (lf 3506479)) (node (node (lf 9731940489) (lf 9150548940839411433544) (lf 9731940489) (lf 9731940489)) (node (lf 1630403) (lf 8117477196528920117260) (lf 1630403) (lf 1630403)) (lf 16175194343) (lf 3285391)) (node (node (lf 1564823) (lf 105014500835364) (lf 1564823) (lf 1564823)) (node (lf 16040714443) (lf 882798990016725028) (lf 16040714443) (lf 16040714443)) (lf 8121131065) (lf 119859854393384)) (node (node (lf 11142328850567594852366) (lf 107764957872188) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 909824986230259762) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067553) (lf 1135009371618508858))) (node (node (node (lf 79791760605864921497911300) (lf 1117015860944044072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953526453) (lf 7453286321284087955464) (lf 12953526453) (lf 12953526453)) (lf 6912794663) (lf 3408193)) (node (node (lf 151736094466066) (lf 1004379691844468744) (lf 151736094466066) (lf 151736094466066)) (node (lf 7896134315035445444742) (lf 91263491948564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7852679219) (lf 3391869)) (node (node (lf 55528894308389) (lf 14965997604) (lf 55528894308389) (lf 55528894308389)) (node (lf 131956429406408) (lf 108856349261860) (lf 131956429406408) (lf 131956429406408)) (lf 16980599003) (lf 963877534318641198)) (node (node (lf 92487031301390908245950482) (lf 1062972120760156228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101305051) (lf 909824987169898546) (lf 15101305051) (lf 15101305051)) (lf 17248952513) (lf 963880284506996808)))) (node (node (node (node (lf 1106053) (lf 1080987068958376032) (lf 1106053) (lf 1106053)) (node (lf 33538930286613) (lf 122610311200856) (lf 33538930286613) (lf 33538930286613)) (node (lf 12986944728738600517664) (lf 108857557303356) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3440913)) (node (node (lf 13624500363) (lf 8855337974269622157364) (lf 13624500363) (lf 13624500363)) (node (lf 1423172670715281460) (lf 882782497342128140) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 7449960491) (lf 3162451)) (node (node (lf 1228936) (lf 1004411577950584844) (lf 1228936) (lf 1228936)) (node (lf 1663051) (lf 108856349261844) (lf 1663051) (lf 1663051)) (lf 16980549875) (lf 837759150552727568)) (node (node (lf 22542605918217) (lf 1062972118746890278) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443482309) (lf 765703200144965670) (lf 16443482309) (lf 16443482309)) (lf 139104664527069) (lf 1116999922052169780))) (node (node (node (lf 1409359877) (lf 9150368766067990708240) (lf 1409359877) (lf 1409359877)) (node (lf 31339772698647) (lf 891787497707831304) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925351) (lf 8707809066472044118084) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 11745222795) (lf 9298059835337991585850) (lf 11745222795) (lf 11745222795)) (node (lf 11806492703664705601592) (lf 945832893065166860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 139104396091627) (lf 3539297)) (node (node (lf 1802394) (lf 122608700391444) (lf 1802394) (lf 1802394)) (node (lf 6241738765) (lf 1098993765584617492) (lf 6241738765) (lf 6241738765)) (lf 7986667575) (lf 100066497314856)) (node (node (lf 12550791339) (lf 1004418177570586674) (lf 12550791339) (lf 12550791339)) (node (lf 1108007568553853078) (lf 882796792335859750) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056431) (lf 864793393975787578))) (node (node (node (lf 9597689991) (lf 1080962874132037672) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 747672308961034248) (lf 1515577) (lf 1515577)) (lf 7852630117) (lf 3326259)) (node (node (lf 1204243) (lf 9150593976835685220424) (lf 1204243) (lf 1204243)) (node (lf 11953940559313576148996) (lf 1062926485121859596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040714415) (lf 3482023)) (node (node (lf 4362346513) (lf 122607492284452) (lf 4362346513) (lf 4362346513)) (node (lf 16040714383) (lf 882803388063301668) (lf 16040714383) (lf 16040714383)) (lf 141303956283577) (lf 131954482479144)) (node (node (lf 8781505959233624260750) (lf 14965997628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733373595) (lf 7305793456577180106802) (lf 121510733373595) (lf 121510733373595)) (lf 8658034753) (lf 927848738507571264))) (node (node (node (lf 9731907717) (lf 9150395804158429397038) (lf 9731907717) (lf 9731907717)) (node (lf 1531963) (lf 9002812823478508863496) (lf 1531963) (lf 1531963)) (lf 16577781927) (lf 3522881)) (node (node (lf 1237015) (lf 122604673466376) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 1098969576328445972) (lf 1646665) (lf 1646665)) (lf 16577896691) (lf 3539325)) (node (node (lf 88255274414891845003001860) (lf 129757338239012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131956429357200) (lf 129749620326436) (lf 131956429357200) (lf 131956429357200)) (lf 16846250203) (lf 1080959579020197934)) (node (node (lf 6863008549520194945170) (lf 1004418178912763974) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16980386013) (lf 8117513246216660074546) (lf 16980386013) (lf 16980386013)) (lf 3195139) (lf 1135017068199903304)))) (node (node (node (node (lf 1597573) (lf 1117024662070427760) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 134155384815704) (lf 64325255864341) (lf 64325255864341)) (node (lf 140752589668572) (lf 1062960569982206012) (lf 140752589668572) (lf 140752589668572)) (lf 3178773)) (node (node (lf 1206973497100812292) (lf 9150566944242804670516) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1423205656265465908) (lf 76969840771084) (lf 1423205656265465908) (lf 1423205656265465908)) (lf 16846266603) (lf 3342675)) (node (node (lf 1269787) (lf 1098983321835044876) (lf 1269787) (lf 1269787)) (node (lf 50033081278475) (lf 120952453562388) (lf 50033081278475) (lf 50033081278475)) (lf 16712114357) (lf 963877532305375248)) (node (node (lf 2751782921) (lf 882810541734133802) (lf 2751782921) (lf 2751782921)) (node (lf 16376283332) (lf 801731997163995174) (lf 16376283332) (lf 16376283332)) (lf 1153060609606910172) (lf 864791194952532022))) (node (node (node (lf 2483134469) (lf 7379562399781945344016) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855654) (lf 1098953083653881864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990891) (lf 8707854102468317904964) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 7600842263877932630150) (lf 9150485886046581620800) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 17248559289) (lf 7748515293456293724172) (lf 17248559289) (lf 17248559289)) (lf 16175177957) (lf 3260771)) (node (node (lf 270351) (lf 122609640030228) (lf 270351) (lf 270351)) (node (lf 7315431437) (lf 801731996492808228) (lf 7315431437) (lf 7315431437)) (lf 16712130743) (lf 107215269134376)) (node (node (lf 1941675) (lf 1098976173398417458) (lf 1941675) (lf 1941675)) (node (lf 66526426882121) (lf 801734198066298922) (lf 66526426882121) (lf 66526426882121)) (lf 2023647) (lf 927843788759089210))) (node (node (node (lf 11208351879) (lf 900819985864507432) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023607) (lf 8707610875103090622472) (lf 66524816023607) (lf 66524816023607)) (lf 6778560549) (lf 3391803)) (node (node (lf 5570453523) (lf 8265123247394833252438) (lf 5570453523) (lf 5570453523)) (node (lf 1026930679425286276) (lf 4026826772) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8657969261) (lf 3178869)) (node (node (lf 303139) (lf 122608700391460) (lf 303139) (lf 303139)) (node (lf 13893181585) (lf 97862440861732) (lf 13893181585) (lf 13893181585)) (lf 140754200477880) (lf 138551552344104)) (node (node (lf 1581201) (lf 1004413780731969604) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029675162) (lf 8117450195821876772914) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050873) (lf 1008911880586788928))) (node (node (node (lf 1138699) (lf 9150485876150976970798) (lf 1138699) (lf 1138699)) (node (lf 67623924949035) (lf 1098953083654209544) (lf 67623924949035) (lf 67623924949035)) (lf 8121098281) (lf 3293509)) (node (node (lf 5838921751) (lf 1004413776705437704) (lf 5838921751) (lf 5838921751)) (node (lf 5973286983) (lf 882803388063301652) (lf 5973286983) (lf 5973286983)) (lf 16577880275) (lf 3441023)) (node (node (lf 30239724199943) (lf 860285396503117862) (lf 30239724199943) (lf 30239724199943)) (node (lf 63228026183699) (lf 945863679390810148) (lf 63228026183699) (lf 63228026183699)) (lf 2072701) (lf 837768497676632116)) (node (node (lf 8929061901273685835922) (lf 1098987173548294214) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 9003001997752602951730) (lf 1826911) (lf 1826911)) (lf 3326211) (lf 1135020368882270286)))) (node (node (node (node (lf 1597575) (lf 1135043458626453624) (lf 1597575) (lf 1597575)) (node (lf 64324987297813) (lf 1099008066416705644) (lf 64324987297813) (lf 64324987297813)) (node (lf 942183) (lf 7453376426261984362564) (lf 942183) (lf 942183)) (lf 3359007)) (node (node (lf 1187981) (lf 9298276004821570879540) (lf 1187981) (lf 1187981)) (node (lf 516151) (lf 1062926485121433612) (lf 516151) (lf 516151)) (lf 16846250187) (lf 3391835)) (node (node (lf 1532059) (lf 122606686879764) (lf 1532059) (lf 1532059)) (node (lf 981897982089117834) (lf 909834881834975252) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023543) (lf 1008913528579162128)) (node (node (lf 3825541129) (lf 105015306321970) (lf 3825541129) (lf 3825541129)) (node (lf 65426915254343) (lf 9002812839971183280166) (lf 65426915254343) (lf 65426915254343)) (lf 1007727) (lf 927848737836482614))) (node (node (node (lf 9463472261) (lf 9150548910053085855760) (lf 9463472261) (lf 9463472261)) (node (lf 101717107859607) (lf 828737101985251336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 990902974870650954) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 1224996691971784716) (lf 9298167925027583557696) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 581699) (lf 7453376395475658784780) (lf 581699) (lf 581699)) (lf 7584210991) (lf 3211625)) (node (node (lf 1269903) (lf 129755190755348) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 91265370996772) (lf 61028197556295) (lf 61028197556295)) (lf 9150697582724241866934) (lf 113262784528424)) (node (node (lf 1433647) (lf 882810542673657912) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 828760191998033970) (lf 1794139) (lf 1794139)) (lf 9445859000902036996286) (lf 1008913531397734458))) (node (node (node (lf 13356032135) (lf 1008911876090232872) (lf 13356032135) (lf 13356032135)) (node (lf 12416639157) (lf 765686709349597192) (lf 12416639157) (lf 12416639157)) (lf 134156258156740) (lf 3277117)) (node (node (lf 14161240211) (lf 9150666047623862812768) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 5905874964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1974509) (lf 3252619)) (node (node (lf 1368227) (lf 122609103093796) (lf 1368227) (lf 1368227)) (node (lf 16175079625) (lf 101159096746020) (lf 16175079625) (lf 16175079625)) (lf 8389615675) (lf 837765199141748782)) (node (node (lf 1466419) (lf 107758515585092) (lf 1466419) (lf 1466419)) (node (lf 6510321755) (lf 891810588660383794) (lf 6510321755) (lf 6510321755)) (lf 17249018097) (lf 1116998271643877440))) (node (node (node (lf 5033517067) (lf 9297978767246163886132) (lf 5033517067) (lf 5033517067)) (node (lf 855786745484361882) (lf 8707745983091911983112) (lf 855786745484361882) (lf 855786745484361882)) (lf 13282196226605658701864) (lf 3260743)) (node (node (lf 1761431) (lf 105012755857420) (lf 1761431) (lf 1761431)) (node (lf 48933166948361) (lf 97862440861716) (lf 48933166948361) (lf 48933166948361)) (lf 16309182643) (lf 109964249595939)) (node (node (lf 88859811120682653817520134) (lf 122606687060006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698602707) (lf 108857557303332) (lf 14698602707) (lf 14698602707)) (lf 68726792364093) (lf 927848737702264884)) (node (node (lf 64325255864371) (lf 1098989372571549770) (lf 64325255864371) (lf 64325255864371)) (node (lf 778319) (lf 882806687940509752) (lf 778319) (lf 778319)) (lf 3457287) (lf 1080981571400237142))))) (node (node (node (node (node (lf 155659) (lf 1080983768276009050) (lf 155659) (lf 155659)) (node (lf 64324987412517) (lf 1098993770618060882) (lf 64324987412517) (lf 64324987412517)) (node (lf 70925010313305) (lf 990899676335603772) (lf 70925010313305) (lf 70925010313305)) (lf 3244301)) (node (node (lf 13624270987) (lf 8265006135112823734324) (lf 13624270987) (lf 13624270987)) (node (lf 68723839311931) (lf 945830694444744712) (lf 68723839311931) (lf 68723839311931)) (lf 1925227) (lf 3408207)) (node (node (lf 14429905047) (lf 122604942229516) (lf 14429905047) (lf 14429905047)) (node (lf 13490512009) (lf 101160975794196) (lf 13490512009) (lf 13490512009)) (lf 13724936101522781798452) (lf 878300893047848976)) (node (node (lf 1035927981061849222) (lf 1004418176765280294) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832787653) (lf 129749620555812) (lf 14832787653) (lf 14832787653)) (lf 139105067245805) (lf 1080962877555081268))) (node (node (node (lf 7158066364012550996100) (lf 1116971880478474256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16376070325) (lf 801715503818244104) (lf 16376070325) (lf 16376070325)) (node (lf 1990885) (lf 8117477227315245695044) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 3154239495) (lf 9150593966940080570422) (lf 3154239495) (lf 3154239495)) (node (lf 1564847) (lf 882782497342455820) (lf 1564847) (lf 1564847)) (lf 8389501035) (lf 3473761)) (node (node (lf 14832328845) (lf 12818284564) (lf 14832328845) (lf 14832328845)) (node (lf 7315480645) (lf 1098987168514752532) (lf 7315480645) (lf 7315480645)) (lf 7986896951) (lf 95668450738216)) (node (node (lf 10994736881380318601250) (lf 1004410480989077554) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1108007568553951430) (lf 990883183661121574) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105567) (lf 1080963977066709046))) (node (node (node (lf 4764803079) (lf 864790088797028392) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925142) (lf 990866690986508296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 958565) (lf 3162419)) (node (node (lf 9731940489) (lf 9298122893429356281928) (lf 9731940489) (lf 9731940489)) (node (lf 1663171) (lf 8707773006888699510796) (lf 1663171) (lf 1663171)) (lf 16175194319) (lf 3375473)) (node (node (lf 1826967) (lf 122606686879780) (lf 1826967) (lf 1826967)) (node (lf 13893197967) (lf 93464394285092) (lf 13893197967) (lf 13893197967)) (lf 66528305946681) (lf 123156241842216)) (node (node (lf 11142328850567594819598) (lf 122608700391484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439179) (lf 97862440943666) (lf 121510733439179) (lf 121510733439179)) (lf 8658067521) (lf 900825489529700416))) (node (node (node (lf 9740205152082650513412) (lf 1135030259721961512) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16711622837) (lf 7748434226463977652232) (lf 16711622837) (lf 16711622837)) (lf 16040911047) (lf 3440961)) (node (node (lf 1243022085866012676) (lf 74771018711048) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8486430125394151096454) (lf 882796790993436692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8255332435) (lf 3416479)) (node (node (lf 10773132748219717271556) (lf 120959097602084) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 123159128375440) (lf 111055640952868) (lf 123159128375440) (lf 123159128375440)) (lf 16980598971) (lf 981880387217866798)) (node (node (lf 92487031319405306755432466) (lf 1098986074036666436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101305051) (lf 8117477217419641045042) (lf 15101305051) (lf 15101305051)) (lf 17248821441) (lf 981894683016511560)))) (node (node (node (node (lf 1138821) (lf 1117015865977405536) (lf 1138821) (lf 1138821)) (node (lf 64325524332597) (lf 129755190755416) (lf 64325524332597) (lf 64325524332597)) (node (lf 12987084341976450695200) (lf 945866977925742652) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3457297)) (node (node (lf 7453250302387237781643) (lf 9150485879449511854132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11658900736126696767540) (lf 909804095509004300) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 8255266859) (lf 3195219)) (node (node (lf 1507478) (lf 1004413776973873164) (lf 1507478) (lf 1507478)) (node (lf 6107553867) (lf 111055640952852) (lf 6107553867) (lf 6107553867)) (lf 16980582645) (lf 864780748316999696)) (node (node (lf 2751782949) (lf 1098983323579875366) (lf 2751782949) (lf 2751782949)) (node (lf 134155184259268) (lf 7231889380094826070054) (lf 134155184259268) (lf 134155184259268)) (lf 9445872513900345131228) (lf 1135006070465912884))) (node (node (node (lf 2483101701) (lf 9150395787665754980368) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508519) (lf 909801896485748744) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990887) (lf 990899676335767620) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 13892706443) (lf 9298167921729048674362) (lf 13892706443) (lf 13892706443)) (node (lf 96718788228421268288241696) (lf 1062926485121630220) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16175177963) (lf 3162467)) (node (node (lf 14765211788) (lf 122608834625556) (lf 14765211788) (lf 14765211788)) (node (lf 7315480589) (lf 134148203937812) (lf 7315480589) (lf 7315480589)) (lf 16712130803) (lf 102265520603176)) (node (node (lf 15771984011) (lf 105015306551346) (lf 15771984011) (lf 15771984011)) (node (lf 9076798001593970114710) (lf 8707745999584586399782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056415) (lf 878307492936286266))) (node (node (node (lf 10134560903) (lf 1116991671687872552) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558581) (lf 7453232278088559411208) (lf 35737953558581) (lf 35737953558581)) (lf 7315693605) (lf 3424567)) (node (node (lf 3422724115) (lf 9298167929425630068808) (lf 3422724115) (lf 3422724115)) (node (lf 15369576645) (lf 8707854071681992327180) (lf 15369576645) (lf 15369576645)) (lf 8855513644349823500462) (lf 3506545)) (node (node (lf 6509830161) (lf 12818284580) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 891810587452260388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140754200477940) (lf 136350381572136)) (node (node (lf 1581231) (lf 134155384815676) (lf 1581231) (lf 1581231)) (node (lf 120410684874907) (lf 7453367409167124955186) (lf 120410684874907) (lf 120410684874907)) (lf 8657969249) (lf 963877535526600768))) (node (node (node (lf 13490004101) (lf 9297969756748374245422) (lf 13490004101) (lf 13490004101)) (node (lf 33539064487979) (lf 828737104132898824) (lf 33539064487979) (lf 33539064487979)) (lf 15503777959) (lf 3547567)) (node (node (lf 3691175955) (lf 105012487553032) (lf 3691175955) (lf 3691175955)) (node (lf 48933166964805) (lf 93462515236884) (lf 48933166964805) (lf 48933166964805)) (lf 16846332147) (lf 3359103)) (node (node (lf 10773348927598900822020) (lf 134153237332004) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728595) (lf 134148203708452) (lf 1728595) (lf 1728595)) (lf 16846250171) (lf 1116988376039227438)) (node (node (lf 8929061901273753084066) (lf 122608834773062) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843421) (lf 9002956961756329164850) (lf 1843421) (lf 1843421)) (lf 3219847) (lf 1008919577168183374)))) (node (node (node (node (lf 1138823) (lf 1135039058432458864) (lf 1138823) (lf 1138823)) (node (lf 33538661720085) (lf 1062972122370768988) (lf 33538661720085) (lf 33538661720085)) (node (lf 843877) (lf 129749620555836) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 9731940491) (lf 9150593965840568942644) (lf 9731940491) (lf 9731940491)) (node (lf 1564735) (lf 882782497342259212) (lf 1564735) (lf 1564735)) (lf 15906726091) (lf 3178841)) (node (node (lf 6107389979) (lf 12818087956) (lf 6107389979) (lf 6107389979)) (node (lf 129207314800843) (lf 129749620326420) (lf 129207314800843) (lf 129207314800843)) (lf 16980549861) (lf 981874338628845584)) (node (node (lf 31338833158153) (lf 1004411579963850794) (lf 31338833158153) (lf 31338833158153)) (node (lf 16376365252) (lf 7231925408891845099558) (lf 16376365252) (lf 16376365252)) (lf 1139548161054703836) (lf 878307492667850806))) (node (node (node (lf 2483200005) (lf 8265006115321614434320) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407855638) (lf 747672307484622856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925315) (lf 8707773038774536716358) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 1187857) (lf 9298059838636526469184) (lf 1187857) (lf 1187857)) (node (lf 140750441922744) (lf 882782498684698636) (lf 140750441922744) (lf 140750441922744)) (lf 16980517101) (lf 3309923)) (node (node (lf 778273) (lf 12818513940) (lf 778273) (lf 778273)) (node (lf 7315628045) (lf 828753594659684388) (lf 7315628045) (lf 7315628045)) (lf 16577880279) (lf 109955995164712)) (node (node (lf 15906201741) (lf 1098983324385181746) (lf 15906201741) (lf 15906201741)) (node (lf 66526963769417) (lf 9002812842170206535722) (lf 66526963769417) (lf 66526963769417)) (lf 2023615) (lf 963877535123947578))) (node (node (node (lf 13355835527) (lf 864793387331960872) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136297) (lf 9002758780282980319240) (lf 66524279136297) (lf 66524279136297)) (lf 16443613413) (lf 3506491)) (node (node (lf 12013723795) (lf 9150566962934502342742) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 107756703219732) (lf 1630279) (lf 1630279)) (lf 1657395039200723052) (lf 3277173)) (node (node (lf 319523) (lf 108864469516324) (lf 319523) (lf 319523)) (node (lf 16175079631) (lf 990889780730806308) (lf 16175079631) (lf 16175079631)) (lf 140754200461496) (lf 810743601377476654)) (node (node (lf 1974465) (lf 945863686705791044) (lf 1974465) (lf 1974465)) (node (lf 9224371956933029609626) (lf 8707746006181656166450) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050865) (lf 1008913531800387648))) (node (node (node (lf 1812045835) (lf 9150593962542034059310) (lf 1812045835) (lf 1812045835)) (node (lf 94905178124558541550665754) (lf 7305793433487435923464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7583899689) (lf 3342661)) (node (node (lf 1237139) (lf 1004423672310235144) (lf 1237139) (lf 1237139)) (node (lf 48933166964745) (lf 891810587452260372) (lf 48933166964745) (lf 48933166964745)) (lf 16577880243) (lf 3473791)) (node (node (lf 56628540203047) (lf 801731999512805414) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470404365078690807826) (lf 107758045659172) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 70926889558077) (lf 878304193998700596)) (node (node (lf 1482805) (lf 1099000917913403462) (lf 1482805) (lf 1482805)) (node (lf 794719) (lf 9003074055346641010738) (lf 794719) (lf 794719)) (lf 3482023) (lf 981902377450422358)))) (node (node (node (node (lf 1204363) (lf 810727101253877776) (lf 1204363) (lf 1204363)) (node (lf 134702591025331) (lf 630578720528236552) (lf 134702591025331) (lf 134702591025331)) (node (lf 942187) (lf 891820484265033796) (lf 942187) (lf 942187)) (lf 3473695)) (node (node (lf 1155205) (lf 7379562420672666271798) (lf 1155205) (lf 1155205)) (node (lf 516143) (lf 747674507984289804) (lf 516143) (lf 516143)) (lf 15772246187) (lf 3490139)) (node (node (lf 1794203) (lf 105014769303572) (lf 1794203) (lf 1794203)) (node (lf 1053955576127045770) (lf 107758045659156) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8121147507) (lf 1116982327450206224)) (node (node (lf 1400875) (lf 122607492366386) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 828753594928267302) (lf 48934106488855) (lf 48934106488855)) (lf 115457138689183988937637950) (lf 963877534855512118))) (node (node (node (lf 13221568645) (lf 8855446040869469945872) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669479) (lf 74770817515528) (lf 135802102669479) (lf 135802102669479)) (node (lf 1597603) (lf 1062960569982320714) (lf 1597603) (lf 1597603)) (lf 3359023)) (node (node (lf 1224996691971784712) (lf 9150512912042392404040) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 614467) (lf 8707754992490189996044) (lf 614467) (lf 614467)) (lf 7449927727) (lf 3309929)) (node (node (lf 1564827) (lf 129757338238996) (lf 1564827) (lf 1564827)) (node (lf 43435743043599) (lf 990883183660941348) (lf 43435743043599) (lf 43435743043599)) (lf 2039929) (lf 117658683621416)) (node (node (lf 25841409253391) (lf 1004411580903374904) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 7231952437086679138354) (lf 51133398278219) (lf 51133398278219)) (lf 2105473) (lf 1080966176089964602))) (node (node (node (lf 7305658333200028598407) (lf 1080973869248479272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953526455) (lf 8707628889501600137224) (lf 12953526455) (lf 12953526455)) (lf 1892455) (lf 3326269)) (node (node (lf 14161436819) (lf 9298240000213807661152) (lf 14161436819) (lf 14161436819)) (node (lf 98531217821732469624815622) (lf 129749620129812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2105585) (lf 3449251)) (node (node (lf 1400995) (lf 115461539381284) (lf 1400995) (lf 1400995)) (node (lf 15101141137) (lf 101160975794212) (lf 15101141137) (lf 15101141137)) (lf 8255332411) (lf 864786796906020910)) (node (node (lf 32439284441139) (lf 122608700555332) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057755) (lf 8117459203021131530290) (lf 68725987057755) (lf 68725987057755)) (lf 17249018081) (lf 1116999922857476160))) (node (node (node (lf 9597722763) (lf 7379535397975390371892) (lf 9597722763) (lf 9597722763)) (node (lf 1126004372998078634) (lf 891787498916200456) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 13282160192310947151912) (lf 3293511)) (node (node (lf 12282159251) (lf 122604941901836) (lf 12282159251) (lf 12282159251)) (node (lf 4899512329) (lf 990889780730806292) (lf 4899512329) (lf 4899512329)) (lf 2007157) (lf 89619861667856)) (node (node (lf 127005875298439) (lf 1004410480183771174) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430134419) (lf 1098987168514752548) (lf 14430134419) (lf 14430134419)) (lf 114852675792889672658419804) (lf 963877534721294388)) (node (node (lf 33538661834789) (lf 115461539430482) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843423) (lf 891820483057057852) (lf 1843423) (lf 1843423)) (lf 3178761) (lf 1117010368419266646))))))
set_option maxRecDepth 524288 in
private def p18921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184e337861282731aac09c468b8d561a2a330c6ab0d3d1846355861080171984005465f8cc2197a316c6610c59181633086048c9b198432645f38d4217ca304c6a10c111a4e35086928beb1b342fa46cb8d9a1b2a344c6cd0d11190e366864289d71b7c27546d78dce1b9234ec6e70d39195637386548d671bc435946858de21a12362c6c50dad1a6636286988cbb1b1432e465b8dba196a303c6dd0c0d188637086208bd31b842f4468d8dc21a322cfc6f70b3d1b4e37d859e8d731bcc2cf46b78df2167a35ac6f50b3d1ace377859e89d71b4c27544218d6a1082358c6b308411abe35884208c431abc210461f8d7210822fec6b7084104e631081388bf7187c09c404b8bf6012a2fac5fd0095002e2fa800a8be717cc00545ed8bda002a2f4c5e9001509de14d827686f70b041bd440b87ee102a206c3f70819131615184c4856f0a8415b4cbf82ba32fa658c403196132f61518cbc99d709946484c9b88de326a66dc14f1949320e2e98c82995712446554c99858e326264ec4fd1939322e1638c8a98df113c6374c8185363202649c2c7192531d615e8c7485ab0b0c16a469b87d61a6a0e6c2a703990d3e202834e87a310041e84323858e0c8a18ec2c706390c6e163831a848b0a941224249854a0922125c2a5049509fe151827e84fb0a8c13e418782ba061a0c1c15d030506260ae818883db05840f641f182c207c21c2c2c9070906060ae818085d30b1417443af88060eba1d6c40307590eae20183aa84870a941214247854a091a0fac16103e907be0b081ee83e705840f941b182be06c2175c2c505d50b9e16282e685cb0b14172431f858e0c7a190c2c706410e9e20183a68753100c1d4441587fe10521ecc40107b10f5620083d487a710041e943d788020f5a5a4c2c7169133261628cda887f10fc6644c618806318263cc16118f133a601c82cc99cf03446684ce5885e146a327c6df0c9d338e0d6827c99c304740944cdf8a0a0b3433a86d88967033c66844ad895a12cc2204cdd80a201741854cdb80ba11bc17542cd85760b3266cc431003a06121f6c3ed0829335e0858ccd00d6009a171c0fd05c513162b3827e88230fdc20844c3898a130c2204cd5854a03ec1214cd3813a04c2668c2bb0072039c31c82cc999f0b241618394999b046c04c81289997175c25b859085c7100c29c82e307593326218801d030d331e1ff85d908290a061518280998b122c03c842103521ae431ec6610c79330e0858cc1827604b265fc051030d11a623684690b7907960ad81e4997b159c1404c7f8bae31fa15bc5db056d32ee2308047090232e603386798d7e180e35086028c7f19e431f4cb78146071a141c2a305052b3e151856705052b1608e812e8997132c26484409577056403c81aa95730bfc17c8c1e95672acc55d8ab9064e2b3a55dcab3158a0c9455d4ac785fe11241664ac586562ace5638ac506622aca65ac5ab0b421552659c5c30b0532c607e83aa995f0cb41948c34995b04ec0864cab82b201f40d546758d4219d2088c13b022132a60688037043a317463146198d42186231cc6770c37198430d4631885a10bc2b945f988de17e230ec2a10bce0ada307c14f0b9e0fdc25e829f014609b435186a70de21b3430e863f0dde183c3658ca9038e02f405f84d7033e118c02280790056122c22281ab0c7618e435086dd0be61acc318800b084205f407785270272167c08a8559050532a625e829f01460712653c5c7055d32961fb85cf081d328e227848b02b201e463781a90c6a188a650c2c5080a100c1754c9f80fa06a2323c6e10c8d327606f8384846f0a7411b4c838532320a64dc23b0bf13266042831c992f1bc431f4c958cf21a120c2c15d0309324e042831e8bf305742fc4c9185420ada647c56507d61652646c4bd02e6071a645c085064132261fb81511906103c643c66b0d531aac3544c85853a094c641c151056532062b0811704ed31fe26185bc98fb0ffc1f7841498f7143c2c94c7989fa037c0f84c77819e03a263ac46500920b7a639c18d02d61b8e03286250c031b8c30045578ce20b322a9c5570b46154a638c19b02d505a60aa816898df055401a816e98db055410c816e8d871b743614c6b843231a62bc850698cf032c0394c6581a203a2631c453043a05ba630c53b020e0eaa62fc2c109c603441bd4c5d81d2316e31486178d8a185a16ac04105a93166163849f011a0c7a62bc2c306060d0c16a8425063d166620284cd069d165e2cb85a10b3119fe350867e8cf31bc436346378cf618da2f5c5eb0cf1315607d814a98a719e437086ba98a306e45c346358dc218d25dcc0fd02951a462458489177117c62f886908d7b118416e45ef8bde1af2627c2c305a919ee2f7867a8c5f1b843174c4d8dba18e2625c463090131260608c478d4e0416366860e82070404082802681ff040c07f8026988b03e407b80268d37159408f83d48bf301740c342b185320ac22fbc4bd0b9e0fe4051814f081e1a8c35385f90bee1a6c30786cb078a02f419784d6977b04ec0974b498236047c19041fd866a30020fdc2f105fe0bec53f416b82aa05aa0fcc1f9177a07f45b781fb179507e65a4820f03f2082c5ad41fd83fa084c5a54bbd977a2d26622820304322d22622cb6103fe2f025decb5d177a081c5fd4c438b52169c02a80590295) (ReplayFast.packedGroup 6 0x344e0a2810e8b6f16a42db854e931f263c4ba891b040a25124c7c2a3054a263a688c1450219263e0f784f31236263c10e89449a0f099c0874d03854a0a9c680c051030133e625e84d699e30a2c36e48a985361574359487f91522214143887e91530a2414588a899bb174427dc14d19f113de27d84f699af15742c24cc7806e059a65ec45b05a9168e07e84150b460eb21a0c0a9068132ee2f88420995f03f408645518baa143c2a84c8587de01b62ef841480d3046c08c806d00d2009a63fccbb056531ae2e283df081d08e60a7841081eb14b407a8238987f115416641e981fe009c0f48246984f12ec26b43af820e0eba566c1190251037655986e5184e0cd462040d981ba03640a54ac7987e2b341948c30958b171c2ad83e11a0d2276151811d0295226608e82828f1b03d43c6489782a232ba44ac11d1979224e3598c7e911f311c05e45fb8bf602f2444c04502f91a2634486a69103077c640487b820e0eb2436c0fd0759213e32986d287a70b2416383d2905f0474096478d8a5a08da34ec2a31a391a0e1b783948c7f047c1f3812e8b7f103c6238d0c8ad7340c16642418482076444c82410ad60d7c4478477109d15ae44b82410ad605440ea88888b3b12f4646863f09ad15ae44c88970b9e09042ce8889019215ac20786ef0d46325c2df82408bb3046408d80268b7f0744436884f097a32140c9888f038e0d5405488928b3b0754120456b87b60f7463542418b3a09041f6c4df18f90c363098682848316744178241029a22242f38cdd082909062ce82410b7e22642e183ed1139090644c859d105e213c12080a51a25090642788990b3a344412085d910da073c44488990b3a20bc44984bb061a024434e42418bb221b40e78889054e22642ce83ff07b60f9c1f88895113a12a42ad8d07050e220408e86e7035a0a0c2d6856b0f1a02840a581cd01ae09040f8478d8b3a0fc444e85d910da073c44483e7112a156c1ed88990952341c1438881023a213c4178d150f17024409445d9913216744178cd7111233742ec8ac48bf704142fd45d9897a028c14f878d0f16024404f809903722b1c05e84a90c16041444e8c970cd2176464785950dbe0acc44a85ab0ab205c412683f90d6608bc680887a958b167444c88890d3b2b144408d23198e2272186cac7017a12a4305830d11391a1e34e868699bb0fbc2ce4cd7913220bc051859d0bce213c23b888f06a2224c20a84bd07ce0fc444a889d1a3e12a43428c7f8d8e135a567c11d159d16762ce882f112e053c0eb81d31112213c43685d30146348420786ef0d461a9c64b8105017e018c0c8888f0dbe0d4c678469b995a04a22cec8971132173c417878d0f16167444e8c7f054e073c427888906d60db420284cd0166335c09880910366027c04c81b9039a165c69383dd112a1a6c1c0838b19ba009a693c5cf029e1bbc624824d00c2330a66bc78d0f160f6c377824d04a621ec07d814b023204440378cd68bef045c2b085f69a17168c2d5859498ff21b444b8899105e053c4278d0b19b60f6c1ee889518ab047c096459d912e22642e7882f06d60f8c254840519b61a9c35686cb0cda135c2ce84bd18fe21b415381cf0166213c444866f050e21ec440811d18a934962e3828719f1348e2e884a90aba0a1c68383db07c231aa690c3e307ba227444a85d7096e323a29bc5370b79347e187834189820d0268ec56b050213de27b85bc9a3713040e24d198902345e2f786248adf2d241a743d58cd61aa420843ab8ade0a0a1bec37d07aa16ac1d54c6b98d604ba68acac70976344e4498d1186a211dc4474d0f8bb20fb2686c0a30179342e35381050d46325c05184bd0dbe065405f4bb988062ee2684c5c71a0f0ac42c28d058dae1992186c68506820c3418788950aca0f5a639c15118e531fe2e78c7f19b5340e3168676878b158418783c49a0303fc1244cff8ae20f6267ec4b50881329e25d8ca699f7028c67cc2b1197602f267bc6d109ad33d608b83c499e7050c0864cf18982224a677c0fb049133b6028818487af047c1eb4ce388de0ba2662c5d1056132ee308866a996f100c1be869a995f174c1584ca98c2a039a639c5d318e5329e05283408da319b43684c9f98c601ca644c40f0d521b3a642c1d908ee226263fc5850dae1a9263dcc6d055d31ce1588c6d8cd61aa42074c6b823e2252631c04d009e052a2fec5f30bf931266248cda8d6f04e435b4ac7817a135c30986d08df7114466f46f981be13f40f9460f8546183a2abc4510aad1bde0ac8cc48bef0f742fb46f585f232ea379c02f18e51bc62298c6a8ddf0a6464446e78546338a1f6c3ff07d91b961978cae8dc300c456345638ac631fa36fc29f196d1b7614c8ca68d9b055465446bd8922327a355c2bd0d791a8601b8c628d3f114c636466f8ba632120f0c5d518f5056e0ad81e082cf05540b342b385320aca0e2c29f0389069e0ac81a6835705640d541a982b206a2207c3f7081d0b6e15e82da85bf0af416f4239853a08e20bec15702f905ee0ab817a838f0a7c0e34235853a08d2119c29d0465070e14f81c282db05540b641a582b206920b7c15502dd079e0ad81e683c7056c0f142af85320aba156c29905590de6160837885bb0af416e42e1857a0b821bbc2c106ed0f161fc83c486830ff41a0466d8cde19b2329c66f0ca5)) (q (ReplayFast.packedGroup 6 0x12fc2ae85c10a421ae432a8276831300fc0c4852901aa0344513452988a600340088029007e0b444ce84e3092e127c0b786290d8a141428385c102aa121c16086230c421a34216837b06f20fe41cc855b05d219342948a5b07362972294c52902aa01e465185e9053e12fc07980a702f20b642fa859e8c9b297c540807905b217a20c4c00d002200a401f82d1133a127c24b842d090e138c1608a21149228e451d80d1089a056403c86b1035206f45228a0706f21a542f8864d001610840f281790452062451b4a0787320e6c50346b1885a121c160863b189a1a4c2f986b106f20e6416c8a06933b267450dca1b040e08245104a1b944e087451d499d83ee127c24b8435085a138c16081f303e209b44ce8a21149228e4068821502b201e46978a3d0c7608ec34985f3146e0de40248399140f0ba4520499d893e125c2438155043a114c1098a33144a28a4697823b189a288c23186b090f300fc51a8a4b00520044006899d10f127f60688d2090f3034462e8878933b00fc51a8a4b042e29d24cdc2e9145925ae00282de92cf086c6324879889605bc0b582050422063c5368a7114ae08ec43c842f030d257e10b8d2092b7140c4a7c4a908f5252e24f83209293345c0b540778582034c03b85e887b3047c1ec494588c20be402382dc924f086c2ab86d90c323192491c23b030d222623188889203118417c848090f307dc10881f1047629c232dc65b05b521ae355865b9a860dda324cc5d18dd0ebe29d83ae8c3f1094211834305ce005c18f441b8cb6189a041c86b0932020c20d861f03fe0814493461f807611540b7862b0cea0b3430c841b18ee251220dc4550076248c4ce821702de18ac30c80ea883311540adc03b02dd020e43584991212268c48d892b02b6033c1028037138a187c0b784190836113c4f18083132a09bc66381e702e6192462681a68c3f268c49580cf040a34f20adc0cf040a00dc0dc89e30366113c4e2899502de09bc311864702b505de48d815705460a9c0bb81750c3e17a42438075036121ae24c894b12a624044af8917129e08044a9891b05460a94153895b129209bc435887902e621124afc917129608944b584e912be259c4fe496b929e07dc067895b129209bc01c81e71a8a192a4adcd510106256c193896a927b028c0a68d2489330a8c1528499127a254c480899b03ee281c4b784f3122e07d449980110032245c01c80e70c2e19cc16682ed0192286c03988ee94370bf44b14a07893224044fe84991a6e257c49e8901133607dc4a98a1b122e0a8c15281f5019a00645038557129d281e01c84e305761b5436c86c50d1a19d41bc82cd07320bb46348a0713f931a648d8157090e10b421082e908ca255a50dc9fd143635b448b4a1b886a34dc4af84e303ee281c36c8a1b0a0d281e2718a06943715e44a7499b9a6e0a8c15281ed03de0334279899a940f1a4c1bd83bd064e322c4ad499b92de257c4a98917129e266c4fec1b912d5266e01c821b0aae351436c493d9ace12660ee891b093211542298d3113ce07dc10f89bd1256062c01b8d29126703346b7491591d205b247ec2a3054a13cc10f81ee91d3034462e455789c631a22a2c5450a09126624c891511fa00ec15d891b031e155c474804505fe353437045578076246c0c782a3054a00f42ab894109e607d40f7801903ee059c3158675059a0bb448fc0c700e5155e69b893300760aec48d846302ae0a8c15282a709c6266c0fb81ed03de007c21a81b1123e25142ab8621091606e449e499b8076246c0c781670c5619d4166894585f624da48ac4990076246c0c78d37122a059c31586190cea0b3417d8c6513fd245624c803b1236118c0c78d3705460a9415381f7043a07b40f780cd003e138421a84f3036224544cd8a0702d60aec48d81570c461a34310837b091612441de8a1b128a27f224cc1dd093207dc698821d1255126648d818f02d218ac30c8d3713ae24ac01b8c6481070a8c1538499010535de17c8d5a9aeb0a9c15081da9ae7118423f4d71886a06c26b7c0d105460a9469b81f509e6281a6b6c0cf01a2252c69b895e9ad701e403d89951aa2274a6b4c44b1acf11244a94d65885a12e26b1c4350a35358615282a11a39357e0b48d1708f9129e25386209abb00ec2b5816c9ab7011c0334d3185460a944f38d311345020e04181b09ab30cec3554d57807615ac0b5496786620e244b34d5585f2354e0238d3f805e34fa6a8c2a3054e353e24f808d0361353633b860500cd352e315860300cd352668b847e9a8f122c3104d458c3203a2681c42d063d246e48d8d031a21350e2f8867c9a33112c68c81669a83174c1ee86ee9a7f019c300862502d534ee06782051a51251624b8c8a9237251448d498f868631624bac05305d125164ba8d3b131e07dc4a28d3d806e317269dc945006e263c0fb844b02dd34e601f8309189d26162a1850492eb0344067898512ea34de15182a509fb037c27e81f49a6b125c25c46c3807e313a255c6c3095534ce2ba84b89a6313cc0f74d2f89162aea303c6070c4d34b617682cc9a57150c1204d2981ce316c0b34d2785f2118402382de9a4700dc0738c5b02d930fe01d8c3e9a3b16dc135498f928a112c48d8d1d128a00dc4c78d2181ce185c314816e9a3b0a8c15280cd019e07b44ba4d158a0a1b6e36d862d02dd) (ReplayFast.packedGroup 6 0x1b04316890682db07944e481e502da10b44ac83c304ee0c8c4f580c7007a26040288073061227440dc832713e50fd610b83c0878705b4217844b07ea0f0c204c03712bd0f0e2018401019a03441c288f283cb0c1c47f416d8de22564378898102da0f0c1e0416d878205b40f285f511e610244b580370332091e225891482db1bc44c08051028e16d40ee816d048e061a0b6c6f1130232fc67689590782112c102845f037a260402881c9132e05b413b88bf807a247a0b6c03702d9117e22f83c082db01e40b786230c6a191c0d4841f02d9117e17682050896033c1848cd113a1035622f846308c2192c47886f101aa0f02204c6f10811035623184610c9623c406a845f130222fc1e1c205042207941e1896a8c97018425f439f847607c400c892283cb100c202898481ab118423180d5124d05b6114823b1352033c0f240d588c2118c06a88d70c960e7c0b688be8c97118423180d511ae25ec2b8845f028e043412e86b9197e2602204c98107870144491416d8a86105c20e840881ab118423184170806100406a88f3071613c41e1839f070a0bec0668cd081ab267406a88bf08c611844788301082e00bc0cd816d0c5618643018067000a26fa06ac57108c2118c20e845f0d72260465f8051124608a44d488bf01aa07943258619137f0f04073c03701cd267620b839f05f6339c1e14409807610224c2c9a9199225e2479c403080a261c66489ec91e3100c20288f3199223c24bdc4ff08c2118c2d385b50a9e34ac493496b880610144df8cc912f509de201840504ed24fe0178d4a917f100c20288be926323ac490c5eb12d523fe201840502f1056e0ad890a88f70ffc20284dd1335101e22c82d487831bcc47f83c1037224fa1e0c6f311fe26741e0891902aa101c4fb8943130a0f0c22582bf0d5e17bc37988ff0192246422583c307fe101449c836b0a86134423d4323880210140428322880f1224245892112610f06203892d078224e24fbc6f311fe27dc496838d1276240c195893093ef0c9c4cec9031261266e064836a930b100c20084e309ca24d416c8924925f0bd417889de923b053c62448ed82b211146a346f387ea2462252c4a508f50fd61fa83c3006a112c1ff8401080a0c7418d8017085a1bcc26881d903a60d9c0c282ed123a063c4c246f387fe10141b58365016e032c0e882ed030a23b448e80450de5101e20382f1125d248631c8920930b35240b54907889631c2469c44b02d523260658366917f118c230894719922562204c2fb19bd0fd6483893107ea1024194892c8813169c2da838d128624e42a78543070e234c1cd893487eb0fd449843758bd20dd431044078806101417682ff05ca014c47643f5925e051c194892d0d7204321e1c403080a118c230891d199224ba1e0c30105ea23b435c892e873f100c202846308c225fc66489d0873b0ffc20183f50802101445f88cd1192231419f833d0812101c1e183c1073e0e7435b4927880610144c48cc913dd235e2018405132233244fb48d38806100420288d7061e234a486c98b199227c2483c93b065a24c2481c401080a3262475c5eb0d1a0de41bb841d061e0b6a16ec04908ca0b72473c0c906cd21e618381788de3014c65046b988061014029830505c91ac669c810c8cab100c2008405063a0c6c00f864d886a0e1231cc401080a023424f83228beb100c20082d88ae3051c08745478152346a294c63901c51486184810c897f051c08643138ba20ab20bdc1510ba6156c1ef828b19e234142c1415b91fe00e40bd8449059a19dc31689071206085c0ad42d98592327213bc90d199224120c4c401080a125c18d417b8806101417682ff05e22394486817980a60b92079c571024a0a0a069c05d19c5012e2a48193090100a6025803f144221e4014821b147d00a601486d9007e138c5228447130900a601f8a2100521864069404b90f21b3402540a7809205ea025c87908a6138c01f80290096286c079404b90f2114c271803f0052012c514821302de18a436282770a09012e007803f009605e443c845309c60b441698029002200340c4816b0c4618a4312868d0d8a17bc1bc839914620e6c51682e908be029c519854308fa140c2688d328313062449182d88313114c0aa84e30582117c0c48321145e12fc0fb816f0c461a34310831306f512fe21781f104760b660c78a228313114c27183bd06f61a54316818882f300fc068887902f200fc068845309c600a4079c16f08a618a436280f30a0909de2a38a3081e7150c51840a78de228aa025c87909c600fc014804b01a2288422980a70c521b1451881791309029e2298188809721e402584e305a200fc014800d014e2884517815508a601ec0798623031305bc0bcc219145503ce216848705821a3431085e906f20e6416c899a814f21e4366803f085a138c01480a70d2a186c069c967147d029e168803f001a0de45038a448097121c27182d1007e00a4008800d0582125c24f899d031207740698a21149228e4068844d02b201e449386b1157606a4053804b0c41029e01f8a21005232a2025c2c10d1a17a41bd837901e6029c0bc82d91902195402540d3831207740068011005200fc168899d093e125c24384e305820554229852902de034406986230c5223ac4738a33144a18d431086c50de2328c55d85070a0a))) (q (q (ReplayFast.packedGroup 6 0x13b627784ed0b7927064e189c102950f562e9815107a92a66298852f0881297e0a68a5e952f03ec131810e9503098c6774a758a66153a538c3db0d61297e63f80be8473173c11c4a5d81fa043a52dc0210641142e285861a947711ac2de41c790fe071a456ccad025511ce239884c89e305740e644c1829a28ea1a0c39709e20e42158c14d0561071e45b8285115903ae260834101d6071a52bc05300e5295624e831a94a7143c4c0c3f30b2d23c628c85968a2314442cb468b8a1e186a2a3c547068203ae345864481cb174467b82ac800303ac00080e4913f03440678bd08aaf11342ab48698aca21a22cec46f13010dd6160837484af0a7c2ce425584aa23c412b825b113d23c6451825311690d261a488f0949b06640c98b3c94972eb40c58b76949330bc565832918790e8e1d18384948f2ea40c78b6c9483014c4784a3f9756063c5b74a399742063c5b14a3795ae063c573485b9472066c51b48558b9e322426b425590b6218412a88548da31b445124a3d94a2063c5224a33946629240c78a549467066c5194a3b998a1b463688a229473294c0c78a46946f065459f456b8832115401d856a946706545a04a2f844e08ec1124a2d833a066c0ca8b369453138c2834a27944e28fc0c78a4c944f066c0ca8b388df700e437d4a258ba20aca511c5d109ad0f561ea8c828dcb0b14161830a8ca3037c1ca408f8276050c0478c44868b126c1a2831a81bb2acc06e86e5066e0ccc614417d809205f2321c4a919ad0f5e1f383d68673190c328430d861a0ce2510c4930971286e05c840e940f0bc46b9499d806a26724fec03b006e2c7a157c5cd055d27de1948b2093db2b7c1048b58933f081c5804103933e040a3f5c7eb076b0ed44f683b30fc91fae3f5880e93db0edc1da47eb8ffe0ec43f543b58ff60ed43f449d1810201fc0a549c983be1e321c7c2c905860e3a4dfc0ed049526b61f981e0899f10bc21a84ce935705740b082448dc700bc3718322935313fc1ca4973982a25cc604499f85920b141d3499d889e05aa081c1030759265e0a885d307c631b412c8cf08d1317143444991816a052a344c3e308151a1e3448914878b0f143438914931b0344691486987d60f5a208c5cb0821041e083824a909f16942d9854e8c67172c43440a78c66029a07ac29d0a5a213c07a498b963e0bc459249858ba631ea46bc8d7130907ee55c81fa8c4f00bc19182f9008e1b8a255c4ab0c4d02e662380b8814f11940534989806e05aa4c3c059030d26165bf8ad904122d3a4c1cb79153a0ca45c1498180ba06120fdc1fb14f118ce319867f18e9069e13681a692ff0fbc1b5497d81b20e124bdcaab064e2a9a4bcc97916e60cbc54b4979866a0c9c54c497386522aba4b5c543170d259e02982e692bf109c211823b124600640fa494782320382324c0350c91151622385448aaf086c2ab4931806e34ea493c14d19f51bbe0a786ee878711241e1491f8066259a48ac0a91a3d0f1608b83c4920f05346864889853e3232370c19511110aee15d86e08d7b056435e46a182aa1a82482c5db19d5240e03c848b035123ce1e3832090f714ec43d42378a4a08da172c05b05c923c623382e680af015c0a548e191c22bf40ff8adc91c3085c1008b5491af235c1038205164d235e57b821d17c11bc63788331064e304a378cc0706563002377c0a3111e336a358c5d30ddd18e604583cd0641186e2ea854e8ae30f7466d4521829e31aa188c5eb0c420c444a2445f843a08244a643c385e233a20a0c141073b116c0a3c1470d6105061e0814108be11240b6892f073a26c40678cd1040a25921cec45f02da24bc22485f51402259406883c319a105061ce845f02da24bc2248039059a19dc30d86710bd61bc41cd8571028214844b089ad019e08146684521828218e4066852119a11bc60b680d511c118e6201840109e313c41c2445f828e04341e08403080218e44ec84f1070a2554066844b006e117c69046398782255422f8037089627f20a0c21f02811486290894d042e267a290c205040225420a0c5af028213cc11d81f103de006446b439d9312051c290863912fe0e74086463987821bc40b682f508920b3433b861b0ce217ac06a863911c30b7c071c00501c518e6378816d05ea112416686770c36100c200839b130e0b2464e8979019e038a290c4010c72100c1648c9d12f205b417a852112fe112437882cd0782033c29448c18c36038a378c03b128d18e64c3816d073614844bf84490c72260c17a80d5126219c41668039078118e60b682bd01aa18e44b981591206241437986f103122634222848b11820e341c38991130e03441cd84e3118b32ec1bc48c1831226344818905066a25fa378c98b0a4225fc4818333120914860a38520873b0504460839d0de2260a460c16d05ea169c20185b5071a153c47888c5070e0e6c4c3439d82da0bd4470814113160e744c888c102550e7617a85a70b6a13fc2a1854f073923064818983080610041c6898b06120e2c4c3839b077e2302478c9910a86262222fc21d042e273c10b83c3138e051c087816d05ea081410b81f70b5e05041c5838d08be13cc4be8051047607bc46bc18103920a0a22fc141136626b41cd845f13561bc6481812a88bf100c20083bf061223021e1c21713990c8e017890682db05b425f4277805e) (ReplayFast.packedGroup 6 0xcbc22186cd17d219545f0444396a219545a742d381a20cbc023853708862d441698b548a6f011c5f48bf305a70c8418f839b05ee0ef419d886a82470b0c19783370856116c16982cf0246009c021853717d2155c190831f0c3e2fbc1de833b17c22fcc06882f50af70e6c435453785860b4c2158123004e010c167832f066e15ec29b86a10c4617ac2d4838717ce2fc42c9831f05ea35622d4c2cf17c60c7c30f833b17b62fac17a86aa8b272f9c30f8bde8a6f14dc5a9457b859e116c197836f08862d44190831f0c3e0ef419d8592888703442bb4123859e116c221842300660cbc19b857b02462f945f1837b96a22fa42718543043a13d2091c019019a0c8418f83bd02460cec08082e90b260dec5f78bf317c20bd4230839b0cb5164e5aa8b4f16a62cdc17a84610736126624c868e86f7087435086230c52189434686c50bde0dec5f58bdb0a860bd4230848e8af70e1c1c0832117cd15de10e86488aaf2fa44798bf48a6f2d5c4798b50812700cc2848b5517d6024c5ee45098066038c5a78b530736349c068850791821a0227ec30317bd024e0aa83230582034402380e90c46024c2f444f186762512071c0330646066c31586190c06038c03344998cf60b6a247c94f0a1112361038219043a2bca204c409040a085c5e54409963207fc581418b828601bc08641778a6a2a020a4c5e114b503a60cd8626819f272c2048007027e033c1c6812c819f24dc07482a3054a0a9c509821b12c600dc229818b02de188c314862d0d8a05dc50785790aae220c3c7887d10de27fc69b89af019e1394137814882ef06e40bb418b92c624dc509821b0812001c2d885a90aea164c24c838713fd05de09f8128829305dc4cc40e9926e258c24789af1a6e27fc2468a0b139603440fb891b028a052409f803701d2185c30c86290db215ec50988fd1382062c663448d891a272a24cc4e309311236246848f135e34dc4ff8a1303ee24dc4b1803711d21a7a24cc453006e1b6c283448f83ba123c09f812c891f0894246c409071a001a204c963091a26bc22a8937019e1022246cd37091a0b2c1ca448d88aa13fc49b8933081310244e5441f880614da150c4f703e90a5e1cb88f3072906160e58184817702ec09a80c0851b170c32141c3897a05cc14681c284c317841304293992a2452097c11f07d6323c0dc812e851b0ce411a4247892e0c82117c15f037508b601a816f0c0e02520f3c437085212e20f1c42305d106fe0af84f082eb31842fc40778bb204a2003c9c505460a9c00389951a9e06d40d989d313c60cbc48440078d8207dc4a9891b05460a94003826f134613f424c89d7006a01dc4f388fd137a24ac0c5824680ef001c13789a30932254c01a82a5054613f44eb869f0c56186448f892a800f254c15182a5000e268c27e849913ae00d403b88fd03c624ac4f3862b0c32247a03bc2a50546001c4d184fd13ae0b044a98499006a35ac36081f71236055c4718297137a062c0b386230c5618a431a86090cba06940d581c1037e123c0f38175045e08b42f98077019a07d427989e7052602541468577029a1ada0f3c953123626f40c582a3054a214a003c00712a6078c01a808283c71b040fb89531ad205ba003c6c103ee246c31186350c8e1234150841f03ce078c003817303490a8631182a1091b18d455d80828543188c32386c103ee246c20f848d091e122c0f1823105420a8c42b89e311c60a5c37984dd10b11bce2e888928d831b04495895312361b8e0c789308d83254c15182a5134634c427e89d70d9a24aa35cc46308fd19561a1831e8c03056403c85e880eb25a41ff840500ea0d9417686f300ea19544f083ff080a0c241b588f7016e1804371407588961344379807501aa11fc360862d0d7205aa03ac07507fe101417688e68de72cfc35cc0371275195635c84d10caa23dc17f845500762cfc06a8d4906451ae603a83ff080a266a32ac455007601d459f80d502d618942f7865508fe13441ff8405018e0daa32ac2ed05e223fc4f84075922200d459f807511ee1004202865513c21ae44fc831b084a34e235cc44b122201ec03a88f70caa278401a815502d61bcc35c8a191366087469146b98c561ae44f882bd127626cc2f9804902811956488832913f20cd40c48a1680eb01d4300c403080a0114023890c80eb244401a815507fe101403a89f9057e01ec194832f13c2285c26e893b06ca26cc17683030bda2cfc4f886011ab501d601a8401080a0c6c32a831d085a280c03a801719420b045a089f10d0228345acc39b1a4d2d060aa800b127626ce06880cf13652cfe0c7814114322cfc49d821d09ea150c5064b3f89ca138c4d9c9b30bea280a59bcad116b6317c5a9437b89c60dea592c4591a69048e09180e0944b112c0cd83231a2e240211cc239190e2892580c09d025d2abe01e8aae95cf160c68282ae95b3115c25c426184c2324252dc269192115b652d8440824b049467f45698ad215b4220457b88a615ec10c8a28959707242ce4545842a151253ac5dd14e92ae62ef8a74956700fc1828a56955f02140134aab8a6632c2553c1f70ad501960158064953b188c19149c38d0218b419140eb815203aa4c2c1511309252e15285350b7912be2578cfc88df02344a5405d80ba11bc17344f989ee07ba27ac4531a2913be27c84f50b79)) (q (ReplayFast.packedGroup 6 0xee2032c029066a0cbc5e7833717aa269c00383c701c603641c48bd908de2ecc005802b14c20c1c5e68461057a052c07e8109070a2bd45df84e111da1b542a2402b80160cd40148007134e0cdc5ea832f179e01840158bd1078e038c06c830b06860c7418d808b086a0e8c0a5402b80520184005830b00520cd4160836f0056002c176832f179e263c1a18bb3014e056403c8b97032a011407580650bd103ae2ff8066814f05d46644065913e2bd202ec36b063a13441e38bd1088a0e6c63a85eb0d7603ac6b940338322019a007c017001e01ca005c029066a0cbc5e7800b010e022c00b8007134e0cdc5ea814b00662f341a1834900ca0b9c1d2842d06360f2c2de841309be0d92019c029066a01745cb80a714c22f4c19b8bd505ae048c2a18bd907122f441cd80328247065401584450de901760148335014e29841978bcf02e201745e68b4d13862a744a2863506f5029e0148335065e2f3c005808b000e269c00780cb193d01961a182e4801700a419a8065172e002c5308195008a00ac1978bcf066e2f540538bb308c611144d089a517a60c04091823d08fe120426a84d30a92150403385ff0c6a18bc69786e10f1a193c35a87370abe23b211ec029066a002c5308bd3060201945cb8195008a00ac65c412380520cd40058a6117a601945cb832f179e048c019834302af0d9c0ec836482470cdc19a802917aa2f4c0058a61065e2f3c0328b9700660d0c1f2831c80670cd40148301032a00ac5e68d270d0218146ad400b80520cd419b8bd5065e2f3c065800b063a0f941b3400b866a00a41978bcf066e2f540328b97014e2ecc03c846302ae0cec1a18bcd009208f415e83c711e610d457a803305c21a5c0918681001603341c2838907322f4c5ec82f50a860ee2170c2bd0bd617a417080cd07320e1211ec029066a01945cb832f179e0d0c5e6804906760cdc5ea80a7176601e40ab82bd15ea00cc44f85ed0cf6048e35582f517a5029e1bc849f131e18e44798bcd02462f440de8bd305ea0e6c05380eb831e2d32032c029066a0cbc5e7805d179a05c419b8bd506f2001c4d38373085a11a431c831f0826137c19d834706da02dc065814b1886298417c8047128a03ac340863b0c0a0e2c0328181033a08f45df437380520cd420e86350c462d346378af5042e2f0a075c67f08c20af42228337066a00a45ea832f179e00ac02389451a4e0cec0758c59063a2ecc1e3815900f21bdc5e883730be510760b8833500520e2c6768a6106f600a419a832f179e01745e689450d0218b41918b4c86f70cbc19a8029179e0cec0758c5906f50e2e0148335037a07241bdc90317650de624e83cb064101761a1805c82470a046a740e3810e0d1c18e409387962952014c09300520cdc2228aff071a0e1c5818afd15f60bd4004c39b08c20af42a184e301c6002400282df0cfa17ac33d86c50d761abc2528502812700a4197809306062bda049caf915ee023630f8343189e00340078d0305cd00a619b832f0052003c046809306de048c17683090606298c2848bdc82470cdc1978029001e02340498033189e116c1bc861f0aee2f745a788d702450de6019837b17c9048e2a184e309e9024e0498c4f0b260e1c5ed861f17c5024e049838709f9024e1818bda811b024c04640e389c61184226839b0a860de4347868d0bde1b544ad40938246038c1c38155043a1a8404986230c521b1415e846105ea0e2c5f5408d824611340718387057a00a41978b5316aa2d4406884e3073602341bc8b430be2056424584610841024e09180e3070e055410e86a10c4618a431286c50bde113415e84610716024c5f5438b889a138c2538a288247038c1c3838d00522fcc5f7841d14da0c2400b800f18cd038e014800f066e038c5fa845b0716313c0918bf10a0e2fb2071c337089a2d5c10e86a108c218a431286c50bde2fc417a80938a86123a014c33700520e1c1c5849917e900a6071842d065e121c5f1802917b60c0c2ab8c568053121c5f5802905ee0b5c04944878052038c2438033065e0cdc16080d10a6e15ec0238bf117ca1114230838d093e2fcc5da84e302b201e42fe457b8a6e2f740718337065e14dc2d486cd0af516a6212842d0aee0c0c627800d05ce0d0c5f245378052038c212842d065e0cdc29b8507189e003420e857705ce0d0c5f3838d17d110760688033008e0bdc20e450781a200cc17683030aee011c20ec39b0b52107428382de8aef2f7c1c68be08a6f00a406880e300660cbc27185770af614da2d4c0d100660e6c1bc88c10d2914de5a88b4f093e2d0c0ac80790a6d15ee212842d0606313c5a88557801a0d0c17345378582011c1cd800b0d2a0de2014c33701c610940918387071a121c1978d3914ce29945368a6905820344014849f089a138c62b8a5914c605641cd84611189048e69c8a6a81c70cdc09180e31a7214dc535838714cd14de0718537070e2fac1978be3063e0d0c5ed82f70a1114de19b832f01c62fb41c5855709332d5c10e86a1088718ac169c6190001038e091832f066e03440718be706420c7c69c83bd06760d0c5358bdf17e2011c17b857a81c70344091832f071a14dc17680e31a720c0c5368a6914ca298c271831f08c20e6c19d849906f1038e1c680e3065e0b4c22140e38a6e0bb40714537871a048c627802905a6) (ReplayFast.packedGroup 6 0x29bc22a80310dca1dec11d831594d20814518423b8dca0b1416483af0fca0b1c5418a8714fe1bf421d8025057208ec0f98a5104da01241d28371059a19c42f585e9062a0b72179c6e50ef608445184031806200ec52242e585860b1c5bb8b8106520c9c6288a9a85370b0c1638a7915060c9c1948a890372287a0cfc14901b905f6232817c81bb01943b0829f058a0b941a487cd06b61f6c25e82f30fae173c16380dd0fc621a43e983dd033e0dec20586a307ee02ac1a7829b0f5e1584359831d0fbe16b44d6434981ba1f8c17283490f5e0a6e1f9829a869301943b082c701ba1f8c43487d305e61f5c18cc3dd07890a6e08e8b00833f0b943e4835501ba1f8c0cf829b0fa5067e17987cd0fae03743f180650ec20f7418783c50f5e2b3c0cf854685e7037468787e285cb01940ed80dd0fc6175c25b83f30b2a159c3d7838f0fae03743f183f3058e21a43e980650ec20f741e287cd05ca079e09e812c81bb037417987d707b60f7c18c40dd83ce01943b080dd07d21f4c25487db06921c441ad87cd0d0e0d421a4c1e701ba12a43ed83e90fa60bcc3eb85c500ca1d840a7840f0d461a1448a87cd05ca04f409482f30fae03741f487d300ca1d842e2814f081e1a8c34289150f9a079c25487db06a61f2405180911436018c39a40dd83ce128c17987d70b8a01943b080dd01220274170871083cf079c3ed834906a30bcc3eb83e30b8a1a24207837b029e1f241b0871086930bcc3eb83e30b8a0d2416182c90d4a1b5c4d4857e85c3028c0a7888f081d079e17987d703ce0f6c0328761097a17141a484d70d921b5c2bf84ff199d079e26882f30fae15d417087d307be0d440f380c901b90d460328761097a0ee438842f387de15d41c787db03ce12a406e809106ee1f4c1f080650ec20b1c620830f0f9a0d5c1ac83510fb61c443e485c319f20bcc1b94349858e0b242ae834880cb074403240dd85860b1c06e43cb891a10221dec23f030d0ee60a78854874b0b1c16487b3024a1f9a1d1c3a3101e173c40a43a38b92172c40643999466216c2be8a2680cb073c032438f8bc6105218ec2c506390e2e26e80dc80cb074c03242f385860b1461c82f318690dee16483b707621f7c55587ce86ef0f9c1704317858a0b2414ec0fd0751019639a82e70f9a1c44032829d062e1f6c3f185c305860b1c0f384a914fa2a14613832906e71b3c30880ba862f019438882c3058a0c5a14ec0650e220b0c162829d062f018c18587c8853b1f6c17387cd014a0a72032c7db0e220b9c3e680a500c201943f1829d853a343c3eb429d829e02fc08286a719b60f6c23a87df0a1e0e3a14dc2c710d101963ed82e70f9a12ec1fe82c5058e0b242e1829d0fa604943d7829b0aba0c5c032859f0fbe0c7628e852310da1f3a18bc5c3062d0a763ed82e70f9a170c25d855b053a019418bc6cb0952135a14ec7db08ea1f7a032c5c300c20b9c3e684bb07fa0b2418b8aab00ca1f3c1318797053a14b42cf42e7899a0b9a032c5c305922aac3e783fb00c20b1c25d831d0fae0ffc0328cb50aaa12a44a5851d184e1e5c36386cb053a22a42cf83498f5e156c09287d2863b02940a780bf020a1a9c66d852107b60c6617087d2862f0b1c16485a10b4a177c2ea82e70fae1f8c3e6814f014a02fc08286a719b614841ed83d10fa50b9e16282c701660d3a172c2c5058e131c1a742e1823e0f4a16bc0b30b310b064bc89828407080c10c840884070b04570820315a10b06100821b16b50af62c585890b7908f6235853b12e9064612f8cd482eb131c5204159892612542de412393a22642083c4551aad03ae29a855081c710946b140658b6616942aa405d889611242228b78809711546ae40338b1a2b62015c5d50b2216ac30d4029829e1042005c53b020d001e0228032800b002c176833500520cbc5e7802b14c20c1c5e98bcd08c201945e8839b00ba001c16f82db000a0cec18d83bd00961a541bb404b80160bb40148335005629841838bcd08c22f4c0328bd10736001c16d81230c7a0dea003c029066a048c5cb80eb000e269c1978bcf0096021c0a5802b14c2318c340863d01c5048e07583350052001c4d3832f179e012c043814b001600ac5308307179a2f4c0328bd107360bb40ac404b80ba03ac0148335001600ac5308307179a2f4c0328bd1073611841768007134e0cbc5e7831f06760d1c16d814b0bd61aec091804b172d048e00582ed00520cd40158a61060e2f342308bd300ca2f441cd832f179e017418f833b05b61a0431e80eb000e269c1a3814b18c6038e1c580fb03010176014833500160bb40158a6117a60c1c5e6806517a20e6c230832f179e10b424f8bb301c60ef402e8b9719da06f4481863b0cfe1a4c16f800506ed0176197833500522f3c0718319062e002c176802b14c22f4c1838bcd066e2f5406583e500b9038e197833500522f3c2168007005629844d380eb00160c1c5e68bd300ca2f441cd82ed01c6052c0918b9702b331d4629804a824703ec65f404b866a00a40158a6100160c1c5e6846117a61114176804b02122efa075c029066a0cdc5ea832f179e128c04883cd014f11bc0dd4065866a00a4005802b14c20c1c5e6846117a60bb400389a7066e2f541978bcf078e038c06c838917b2150c032808b0c720c7421a833b070a0e6416d867d0d32)))) (q (q (q (ReplayFast.packedGroup 6 0x37454b83f307d2333c3d288130572201427f80b9033a0914177820516c901961f7831700621fac01283b10536067c1ed86b1152e05f2018c3ef00e200c40328317004a203403d880f08ea02fa03dc74901921c740d881b707f60b1c1648127152e05243d280dd0a5a17440a682530566199c331864f0d661e342ac81dd07b20a0440285610f7901c60328317004a0ecc038881505361e243a683f30292098440c4071806202441ed82c3058a0294185806100e2247403d40a5819202441ed8a97029203740a886b1194a093435681130cda018448e87010cde1c2a03dc3ef062e0b94012406587de00c41b083f303ae037407583db0dca018466784ff07d202441a980650a7e2a5c14d80a900f61fc415c80a509f501ee0a6840f14361ab4052807b0cda1fd43ce824f19e102a638e87250e0e1c64054870a80cb0fbc18b8025006202441ed806505cb1c741d9872081d7174c2e38812817f0fbc18b80250e920ecc3a84065829a02ec08286a70cd2103c159874904b6203a012c3ef00620094032876501ba02441ed87fb029202fc3f58ceb04ca179408987fd00e21bbc38a402585ca009405fc43b08520fcc05f402587de1fec172877f07b610ec01282f301d607c43cf82e7050a22543db40eb84c603aa179c7fb0efe0f6c400828b05ce2a5c3cf42e7849e2612172c3ef0ff60a6c3ff874104b629c214cc12904fb04ec087417d8ef6093c3cd4031806205f4214843704fa12e42c68cce84fb00c426e817c84c3265c06e41b785320a7c032876a836312ec25e87f105ce1daa0bec2c3058a0b240be81b1036e0cbc13e8ab482fb0b14164826102fa0ca4564839b157d09f61cd8ab0836f0b0c16282c7059206da0d8c335064e06c2130c2c3058a0b24616839b184106c616282c705922af41cd8ac080630c5c018416984ca0882018c03107b60fcc1f783e910021fec3fc855b02d20a6c3bf81b101ba09843cf81df19c21eda0d8c28b18e505a640087fb0b8a10ec21481b080630f6c21d8429062e00c41f9880107de0fa43fd87f90b8a156c0b481b18ffe1fac0948ccf027632b408e84ff0a36043c03887b7049a099438a80dd029e0a1c573416987e60b0c1648395100213fc14d877f07d21fe40a48a9701ba1e7c14580b880630fbc0b483f304fa10ec2148031103a333c094851b0276047408781b10f8500c61f98169053600c43c881490252037408e82870eed00c614d843b004a00c454b81f08573203c409829b0f0a0a2c0cf429b8a2a333a13ec43b085214fc1d988130252333c09d811d0a36043c3de81b184ca0a1c06e417d858a0b1c1648c3b073630da024c2650c3900c60188217009105a60b481b102f902e612780b8848b0b141648b0d07362c420dbcc23073630720d8c329033b0b0c16282c918060e6c5ff417d858a0b24554839b155905ee28a8267044d05a616282c70592302c1cd8c0e817f0b0c164817c81730f6c0bd80b90dd2193c3c683ef0ff502e62ad85c70b0502a6127817a80930b141648b5307362d3a018c2c505922bec1cd8af6805314d41224023823a09f200ec2f11819005601182ed0062032c018801d002a01ca011c12500520244011803100c20f6c024877b013a1c1c03d80a907de1e12054c14f0172103203dc0a501521df41738758809301ec1618049042e2c7c22a81691aad012603d80230876009421482c3058e30146088b13064e08741088205182e30645fc8bc70b1a02fc28d402985860b1c0148429086e012426e84b880930b0c16383f3033900a65638029009230920ceca4905e630941968ab682fb146c1ca4169842e082c00e843111c22c1c491818f15d102a605180a90e0e0d543be412585860b241c840bf84c607c203dc2c717020b0c5bb8023064e0ca45c38a9b036e2d1c56e803900f632ac31d867508920b3203dc2c717020b0c5bb8327170e0ca454d81b7168e2da421d802504da09bc0f98b5480470b94553802280530c9c14d4023858600a45bb81f7004601ec31180bf13fa05ba05fc2c308962dda03dc2c316ee112c16182c7184a06745bb8155059230ac1628c1f057201ec66c8bad149611945fe862109c613a4619821f17a501ee31a81bd0d7a2eec0da81b3186201261978ab680470b0c1638c25033a03740aa82c918560b1460f89db13ba07dc01880610572008c17381d303a21cf43a68701067a0cfc2e88317029a02fc3a084610896182c1d081690d66188c273862080470b0c0fb8cd9175a30140118bbb0092188c4fe816680930b0c1638c25058a307c21d80250c6a18bc655817d04da09bc11481f517a5008e16182c5183e33645d6846500920b1c612819d02aa0b246158023086e06d40d981b118622adc092844f133a00d403d874506ea188a0cec48909220674618402985862ddc0aa82c918560b1460f89dd0572073c0eb81d519b20c5c0a48265120a2ff430e8a4d07461d24394874d0eaa1c043a08751005212f430783a10d4622a439842f3864a0ccc561429b866a2b0a018c2c3058a07ec018419d836a2eea018c6e5006210fc0ce87390336065459e419d8dca28f439c4031853600c412e86e5033a1ce40cd8b5e833b067439c40318dca0b0c0188a7905e62dda018c03105c90bce0cd8738806300c411dc19b020d00c6372877b08760094522803103e20c52018ca4505e6) (ReplayFast.packedGroup 6 0x8dc0b98889067208ca11bc1490e9d070e06084bd053e172429281c305620ab436981330ca608da158c3f908ea1d0a0e1c0c10ac209cc0e18742855b14942e480c1014612f414f81610da61acc30986c719f2001405e42938f0e08e4395847502920902146cd0f00f508e606081bd03b505a63358611120d02a607d824a814b0fec1fc87f680f701ec16381690182029405487330ea61d0c15c85c704721bfc0a68ac5065e249a054c0a500f605a411c80a90fc21f441f0830f0f9603040de81db02be0d5c3ea85c5052502a61638239018206f40b481db014a01ec15680a910120c3c3f98357051902a606081610b8e0a2c14387750f721c341f080a30442093452f86b101520d743dd42ad847203040de816903b60574130828c85270a4c0f081ba83bb047c1f4812a8363063c54a40a5858e03040af82ad058a137405287530e5e07640dd86ff012224f2052c2c509ba0ab403d842b02ba004c146836306ba077462781b11466029419383e7065629ea146c2c709ba057c0ec81bb051a204417282b0851b024414683e305630b2463942ad82d2057c39987e1058a13740d881bb0faa17141f181e0836305741b181dd09ba0b8203dc2c702d203040de815d03620ab439987e10f5a08e40ed81dd00f606e415882e187ce0e62158c0c10fa20f841ab83c50f950ab61568169047203040de80210872076c1588357063d0ac60ee82b906ba0ac4054828701490ac60ae8a43031e293a156c2e10b8e0ac43978239002a05a406081bd087a10ac21c815d0866076c0ee82ad0ada2e945b3818d14e50b860b480c1037a05743a9823904c2076a158c2b1047310ac21c815f03b208e2158c169018206f40ed801503ba15742e3843d085610e40ae8433055a15b45d28b6714e606343a186ff05620f84335866119e90ab60ee80c102ba18fc0488927144e1bfa0d8c2c703620ab41708811050e1eea170c2e105cb0f6c1ee83e318aa2022170c2ad02be0b140ec80710593174c0a880c101220b2414385bf0e190b2606085bf0e450b160b480c1037a076c215843902be08e604e823885731d4c143872e855b05a4215843902be1f843ea85c507c607840dd829303b212e2149c0c1037a13740ed41b1858e05a40d887e10f5a1f541f181690fc217142ae873302ba057c0f081bb0946335c375866119ea1f441f48275974e063c5b541e18182024404e82e10e1d06c616381b10f8a204463988970cc61d4c1ed81e1012204c20f0c5d307ee030414f816102ba057c1498bbd153e2a845518173038209d43d581e10d650a4e2e980c1013a249c39141b1858e171c0d886650dae0a4c1568091013a0f8c146c0c1051a1eea156c5c70362199436b829307b604c20d8c16102ba0ab444b824d03621d1a149c5c7058e03040af82930b0a128c0dd809118e61eec04e828c8527157463987ba851b24f438d426183ba289a122c1df172905a60eb843d085605240b481910a360a343a9874f0e5614041308244851b10ac21e851b05260a3440d8475102d0a36060816102ba080c51f8501091a0a343d442938f0e11d4120419182c205740c8428d82e62ce20eec01b00260772130c16102be0a24011872e847312e40dd41b184a633543d140c1818207440d841bf844206fa0b4c16102d108be12e816102ba33520dfc72b04a61dca0d8c1b1018206fc1b581d30181078628e824a83630784060406380c606c20f0c3ef025a04f40f041bf816613340df41e1837e169420a41dd86ba01ca060c1dd03c21da406083db071d078606083db03ba0f8c1ee87710ece175c25b85650b290306163875d03ba0a4c3af81d90e0605341f6876903c20244149875f029a174c20786a7020a057435880c10e4e093451641e183ba0a4c3af822f094612dc3b882870aba34220eec16105720a340ee875d0472078413082250ead098611c82930ebe0a1413083f1130a1da2130c16118362dac1038bc88473058413041e1851a0784687876883c30a341ed876d05261d7c0a883dd0ece159408f8cb703c22c043b1876f0e060ecc11c428d857205841468261849a098414982c50ebd0a3616486650dae1db43b882930ebe0b1c3ae82870e4e0a3423a83e305ca1dba164c77105261d7c163875d050e0c4c3b642b985261d7c15c877105920a1c163875c85931db415c82c90ee213fc149875f0ba20b1c3ae84a90aba1604376866d06260b9e0b0824d04410b2621e842b0a360b24172cc850ed10b26149875f0ee21d5c14584ff02a20b1c3ae855d0592199436b83e319650b26149875f051605840ae86dd049a093c66a875a858f05840af8022858b096439342b985720a4c0ed42b98572057439382c38196289a15cc2930ebe05840af84c50eba0a1428c87568537179c63e429383ae1db4393814908ea1dba130c2230ead09160b0840916dd07760b0815f098906de26481cc8363173452f419f904e20841d98822833b118c225818f090102fe01c80be82fb087469e86a0824b14c423840eb8072034405fc529059902ae05880ab028604f41a980bf0219037601f8072817f01cc01e8128817301cc01f803d071502a6397870d00c61ec2052c7530e46018c3f6407b82be01c626e81ba80cb09a415b4031897a0a4c51140258366226200ac015024a0c5c1f78031076a1fac01282c500ca1fa414d87850292)) (q (ReplayFast.packedGroup 6 0x5421e8433085610e403d80310bae12dc647856d02be06ec04881d700260764031807107ba0084639870e80430f740af803100f612dc0dd81d700c603040b0815d18e60454399800b017a05cc3ca40138062018c03d80210872057c18f886903b212dc0eb81bb0122004c038802900c6030418c83dd18e61f2a038c0c10fa21c5c2e98926802700c403d84b703b210e4010831f10d2018c0ae807100261d0c130880280e300c4031815d0e7609843f7401380f60c3c1f98063182a05845e28b67006201ec21580130b2e1bc4627835d0a322c3c1028782806303b4052802900f6030414f816102ba057c038809d026e06ec43484a301de1ccc3a5872d0e8612f42e8800b01ca0fe42b0873f00621d3a077c063014a057416140e580f605840ae853504960fcc5de40718052030407781a1014a02dc031816102ba02740388173172a2ce454f81df089608b2038c0a5013a057c0dd84a3045203b403180c10e661d2c25e80e5049e01c2077c0ed014a00a4031807b01820a7c0b0815d02be2e345d8899302e608c411587330e960c4c09b84bd0ba2198c43486b30ac21d0a076c1d5014b03b403d8239056e00a403180c102c205743a582650f0e03bc05287a681df064411c40ed8472064403d8239018203b42ed812f005204cc03d82390bb603b40778ceb00f603c4395847500ca0902078c02900c601ec060816102ba077c4408b950cae05cc354857101e103be03d82390bb604bc15b802900c603040b0815d0e8609940b982450f0103b6014807b04720adc03180c102c2057437f826503221c1438480a582e60912018c523112500a60b0815f00f61314018870d00c602940eb87ad0e5e05340b28029020a1f04334825b055d02960af816100f613140768091018200c438680a300c61efc66e80a481db05840af807b098a00c43868063018206ec25184b70f7e12f426080a582721eb2018c0c102c2057c03d84c503b21efc0ea87ad00c610ac0108439002602943dd83f106b20d7c18f87b5189e21a437880310f7102960b0815f00f613140ea87ad00c631cc1ed8cd280c7018c0b0815f00f613140ea81d9022e04d409b8869014a1efc3ec8807050a1e1c17380ed1a82202a076c07b013a03ba052c09d00f604dc434815f0376128c0ea80c1097a0294076815106be11dc3e340a5818212f4251816102ba1b4412682590149054636887d50fa20f7442a4137802a01ec21e842b087210cc5a4856d07d62c0209ac0c100c607540ec81370fb2045c09a809d02be06ec251815d02a2173c12b879502ee11d43ee415180c6075414687d4826f03040a88153097a04da0a9c063013a076403d80ef101504de1558135022e018c04e807b02be06ec2518161098a030412b8d0f026a030451186c7192e07141558151026e0a7c0b0815d0f761e8c13980fb04961474449411780c6027403d815f0376128c0ec81d502c21314060874b0e5e1ccc25e82850e560b9c36881510e8e03be1f8813080c701ec060816102be03bc0a981a300c6045c0a68285096e06ec3958091120e04143348221049a099c15985cd0e9d045e03181630e650456263807b003610cc1f9812d027a0d3c1a982e880c7068c0b1807b01de175c060815f00c604543ca8173096e06ec64787d1017a343c3ea40bd81220304051814f07ba02f40f0860b0b36325c36f411581de01ec0b0815d01f6092c25b83f31a1503b60b0815d049a33543ca825104421de2031c15302c205741428063049a029666a8071849a05840df406383460304077815f00c6320c3358611120e0244038406382a60a140d180c100f603bc0af80a500c605cc25b81bb0122241c0a6860b020a325c33486df0b360aca031c0c1014601ec3d18773096e0fc41ae85110f32018c3d440a581de054c14281a300f6008421c80ed07e20d5c18f8869014a045409640ed80f6175c25b8c8f014a045c40140a582c2057400580a5029a0304051807b053e057c25b81bb0122070c3c185fb02c20574076825d0485070e06080a300f60a7c0b0815d07e2342c4df85fa834700540b1815300f603bc2eb80c1087a10ac21c84330e1e0a1438284b7191e15b438b86ff034605cc117870883470584215815d0026070c1378b9b17320c9c1878b9703461c4a0e1c42b02ba057c0098b9117260c3c1938713171e068e1a98c4e82a703bc0eb816102be01ec26281530f821c3407787ad0053030403d85d702c2057c26284b702ca323c30581050f721a14334872f0052320c3dd8357122a1ed2014c16102ba093412980290f25054e0b0815f00f6131438681630f5a053407781530e5e096c159866b0c2205960af807b018212dc0dd8091120d058e0eb80ee82a701ec0b0815f098a172c68787ba81df08e4077813982c2057c03d84c50f7e1cbc23a81490f8103be03d82390bb633ac11c829301de1d2c09c81910f4d04e6060816102ba077c0b98b35042e2b8a077c23901de1bfc23a81490e3d03be060807b0472176c097829301de0644099c7a10bee343c3d140ef802a0304051843d086610ac21c856d00f60adc12681df038604cc07787430bee03c6687874681df077c060829f02c2054c0ae815f02e622244bb8b8b166a2e64320864503460684138816502c60afc3278139046a03c4077852b0a4e17f2099c0c1014601ec15b824d0266) (ReplayFast.packedGroup 6 0xae623c8472856f0f241c242b381820c82118c0330b1a038a0cec50f15b1030624d8230812f06742258948806300c406080968563108c6b242ad80760ab2157c3431a06259a13cc2791ae207d2156c035006e2a32155c5ab0b42153a04bc5d5012d08065a68ad704022d8a079c39b11d6185206fc395044a037c079838480ef004c03b42578b92095a150c3090411039e0b880e681cb26ac072429f842e08645844293999a077a05cc01301710a361ca839707d20e1213fc0db00e9096e041815a817302e412d426190ea05cc4514259872203641a0423b84760352077c5d70b29025e077824f0b0e0352034c097018a01a409440bd8062143c34585ab0a6202f41304097812e04320c9c25916ba064c59c42598332096213ec1710306039e48d80e680b7016c0864259831e2e7a090c2830242075413f41018202096202dc05b01fa0baa139c0d9072906c60d88a9e83fb07f44bd427188b6313a0fec32f03f909862eb859082b7059c0ad822484b7128403d425986fe0ea212bc5cb0b82237a129c085069d05b60b3816d0729093e077854e848b011c174404b8096007c05a41c383860602121c0e1004d08ee20f853900f508e617d82f516e108de4fb8b28846b2a345488327151d08ce04680748463127406a422f871a154a116c54b0a9a0352115cb7705e22df2114c54316f5088617d82f517fd061e23683bc814b061c07880a500e908760938074842b2fec10e8b04841311643614207869e0daa102c10902f107a6084807483cb08545b741e181e201d20efc08d021d07560ad81f0838b075c135408b81160c8208bc3cb022e2b520e1c05900aa01d20dfc4471895015e18383ac808f011c02b4105808e04120d1c04709f1048e023812282b3011c0ac41a1808e0af20c4c047054105e602389d082db011c2774167808e13b20b2c047193d056e02384f68297011c44e40d9808e03620a3c0470d3905060238c6281db011c2b140e7808e11a206ac0470b7901d6023814a8097011c277897c808f012c02382ed01ce0b2c2028403097e05e449789ee808f012c49c804b008e01d406a8a0080eb039c1658682808f050407380ed008e01d41c48ce714010506073845512c90356073804700ea0e242fa8a1502b626c2025c3c101ce059417780d50736012c076814112e2150c0a3414181ce059417781888097011c03a83890282012c4b04165897e079407382fb02da2564025c0e701da063c02540d58782039c22480d505de03b41e18cd1124219c2073c16501cd002617a84470011059625f83ff080a0c2446440e793be039c4f4854301ce24b44f4816501da059c282845312a9059e07682d30db1039e023807507120e744ec80ed12aa24b4068803701ce185c3148141031e059a0a3c1470df5064631285ef1ae50626076856a82b711440ad415f831e041a076c0ed07ea057c0a080ed031e27341ce89c705f6041a076c15f097e0504076804700ea100c2028961078225941c6895500720bec22482cd0ce217ac097887912b105de17e810682bf057c4b889cf042e250a0b1c2fd0475057e0af8951043a24a20afc21904362462076c04700ea0dbc1c480ec82b70824259415383b20372097c39b18e903b6200840301da0b640978934829f0edc1d988c6828f138c27289610bea2532097ca09043a2582076c0ed12862464103892481db117c4dd820512e1011e0a380ed065a04bc023847b02b5011e097814701da0cb402383ff080a192c1b2830908f62392097c12f028f10042028189028e0c6a076c0ed02be27544fd833308f6243a076c04707fe10140768364825f011c1ff84051336054a076c04707fe10141b58303061227ac47a80b701d22572023c3ff0802101426880ed063604bc26e815313f603240af844506ce0bb4181830913d623d4023819b12b9011e02380d508fe1afc301802d078104be0978405080203b418d83ff09ba239c0a9412f89ba0c9419589e5061223e4097819b12d904be19580ed064a279418189f3061223e4508801301aa0bb426883db0b7616e42d785a70b6a058c238812f0b1e28744b681770a8600bc5028d190bea053a0b1c96d01aa0bb40b184e1059e01ea0b1c2bf02aa112c23f83110d7503b60b1842d086a10e4076417787fe100c20083bf073623641f188d482cb138c27289d90bea269a0b1c5b90b5e051c25081b302a5057e198832b13a9054e0a98913065a27ea0a9c3370656243a0a3c4250802101464c814702a6279419b890a82a70cc4199891282a30f8c358414f93da08744cf40f381e607d20a6c3e318e504e649f8322826f09f4095413580c2044a099c08d0219015e02d805682230444094412f82e20504234411796de08245a5409b8162009a04bc13b0252025c04d808c822b0fa462a4067890a105c241402d805a019a082c467147503fe1c184f301c1005600a8aae81eb00542b44077802a01da078c0150bb103be00a8a9881db0054257408f802a023a034c01500d1039600a81e88183005426540bd802a12b205cc0150985029600a80fe811b00546224027802a009a03dc015088101c601b8d2080c7053415940318a5e142a014c303011900860a78a1a80370fec07a401380f60fcc00a8021006201ec00983570e8e10f4219842b0872175c25b8c8f0ada0764031801b02ba0d4c05c8a268043))) (q (q (ReplayFast.packedGroup 6 0x2fa415f84890c422c0c01b81b3176e1af4655855f016e0704268847d02d6170428f86b509d6045c4c640b7812a2f840148be9000a2a94064800717ee0c0c1b6832b07de2fd204acb5b012a0a1453640958392188c0028aa5000e2fdc2f58095016e0cac5f440b79a7210940098041136e06a45a48140800b001c0028bf6812b000c5ce8bf5070e2fcc5f782f5025d001e0e4862b0c12188c5ad8007054206d45368bb7005e034405b80c9154a01e404a40d180062e741508a6d008a2d6c01784dd036a2edc0dc8aa502220da419d8b0303a22f840148be9057e180419680d083a3000c5ce85eb05ba0bdc5f9411196b60c0c1428be0800f2f6426e800700662f02003c003173a2d6c0888a6d00760724315860317e60bf400341c996b6112c4c48b028353021400a8c8b070202344a3415d80a222fa001c2af16b60574536819b053e07245db81bd03a20c8c31186350d7a2fa4119800317ee042c11181f91091000e0ae8a6d053e07245db81bd16b60c8c31186350d7a2fa4119819b0896122c0d480031a7d0abe5ad815d14da066c225829f03922edc0de81d303a2073c19180310c462fdc31a848b0d7a06a45f480031a7e08ce17f82f917b200a45f0415d82ba04445fb42118aa60ae20aec29f00a207245db81cb037a05744db82af178208440028aa5013203c4119421196b600f45528b030422328a157c29f03a201440e5815d136e042403a82af18ce081c01e8bd9066a2a92157c06f01e10646225819b06460be40c8429f96b6112c5818037053e045c0b7429f8b3a2f845ad828514da01a4581862b0cea16745f0805107862f6414dc30901b90a1e225819113110a16225828383363552068c0d117ea0e1c5f7423b800a2a92088cb5b16062f2c08b811105422f62088c4430471041611d8104801709ac1d786f90015027604e811084f318d432c427380d2042a09fc1b3159d020e09f878b010505ae227816a84b700f406381648497109c211839e80970764025418982960622123c4150bc60da2122c2450b9e18ca122c8630b92219211fc2a1006501ce008801900e502d602680b4844304f404d41fd89ba00ca0f1c1e3189d07b6203803283ab11640194189858a092a082c10505d1050e0fe897281bf218c254886681b3209425488288137050c070809a80b713640ea404b81be075c11084df09b205b40e9839506a6012c53a828d003e006405a80d880970e5c1f4822102da0e54135805b060e01ac43d804b0519016e6578cf300b609cc217828c828f20cc4168173104d037e085801309be136422e825d03da02440d9808304b6089406f865103120b8c08e814683db09740e9810b02522b341128089037507560f681d4843715ac51b421580d604ca109ca2b03362b52085c4dd0215083e4228851050e211a044c08904f1083618382ae8273065409c40a582ba02920f2c209195d02f600980bc811707c414181ee810f022c04382468217042c018829b0316042c019845914422c940dc825302b5023e109808f041a079456a420d841e08345704213842a0a7c5b0821b15a5042e00981b902163334566820b80de06860358026831706e4142408f8422082c1098b18806300cc04784590d8600c45928a21056232bc6568d1119e609141b4408f80660b440188b25036a06e400982a1011d039e1758b648063343c1b6803300622c94181836b05ae076a018c1db054e12c40da81b9002600cc22c836b03161334018813108b2068411f80e704d5081e02880dc82b7081c1b640e782e2246c2c4858b0342039c0ad823b0a79081e181820684430a9468e401d8442007460241ed854607b202fc05f004d0b262e484d6834b09bc0d2428b8132027c01342898132027c099428587e604c2129c13d0251090e0838b2284632da42a18b6e815f0db4034c01300d100ce01981b90d35016e02d830a813702bc04d408f811e0432054c0a904d506de31c82528317076c0e6836a82b30d3c1b440d783da068c0f780d7069a133a056c2c903b501de144828b050a22ba024caab18c209aa019c013036a01dc17984570212343c18783891a6a00cc0ac823104ba012410f80cb03b60b240db8369027a0134056818b04850566131814904ce056406581da861f06e409842f380ee0fbc1cb42eb831e2e8a173c2ed06d901de065807682b30a9c0e7826b0a9a056203bc1b906da01bc035807682b3152c0ac408b892e022a164c1cd0bf20b5a088c1270245042e085811080bf023402f410b813e0264046810a828f051c1644253868e01d205cc531017101fe03f8252810f021c03a416983a6167203dc50d0a2e01ea031c16900c50b9617f810685c30d1c05a416b895605aa16cc30114ed0916122834e85a7179464840b98b5614bc05c41cd899a02cc0e642c9875601ea0fac0d703e90b1e0698c610bf20e9c1d4846d130d0a0e06d8282842b08545ae42c581ae07ca15bc3cf0725059e2a68167056d0b0e5d6818f16ed0af645b88b307be22c2144c8ab051222f20e3c87f038e22420dbc42d197e06da15bc5730459080e1378844822f080c08b42ad855a05ba09dc13b025109fe1cb82b7072908e610b8418846f108c67240d781ae09fa115c239045508d629a854e833b08d411b832f066a2c720acc15903390a5e1ca8397052e0f1c32642b984820ae442484751119) (ReplayFast.packedGroup 6 0x13c4586402d95aa0024515802f04260114585806900ce13441c68b1300060c042a1802d144a234c5728b0d0106034c1b68ab910c1020e315860315aa0024515802f0426011458583031aee2c32033c009042628ac56a804516160e3458980030602150c13b806680ab00245158ad5008a2c2c0148191161900260228b0b006a2c5c69c842508b6000c02a8b0d1626020c1c380091621020e01a8b17162a0cdc1958a8b02d62c3a02ac045161601a4559404580aa10b40038045145600d458b801306620c9c19a8b15161e2a2c01e8085192602340db4055800e0114515808300a200d458b8055064e2c3c19a8a8b007a0214052408395ca2b540af82fb1625011656a8061042605dc589403595aa011451583230c5619d40418ad5008a28ac10981b9151600d40da8aef0946025c58a832d064618942f786230bd6112c5878029161a2514480819101d212ec6538c950591025e191862b0c06188c2f5863516260c040648b0f0d7a06f46bb8b0d0b3a0e3457280030a86025a064c029070e2c345ac8b1081070aec585404583720a8426e80330531001e68980831a2200fc06d808304e2001a016c02f031a0c0404b400781ba0344078891b031e020c01688fb00d2000c0648d75019e27d42688006805b0c8c31586031236063c48d8045000600b406740f181a2112c48d8463031e01a46b08d75019e07dc26885431abd0346068896f01ba036c041891b054a0a9c06480cf0b6e255c2a182f504c22182068c96f11de246c0ca8917019e0c0406840dd8106051401f810c81b7020c1848d1081a30114016854301a100b6180802c81a319e40ca81be8193014c1828c66818f32ac13c828e818b08e410b8442812713641b6408f81960a6a044c0f7128d015602a818480f3036c044404f896a0752011c2a30241001e17a8286800b00142e585cd1165001646685d31169000e0028b3300062c8c0888ae1165e000c59182fb000e2c240cc8106800f000c5918b2f05f625040038a35040a008c570818f15da042402880c5000a2ccc0018b2312820c9c1988b2b166208740e582e080472b840018242800f2b84597800302c62c8a002c069000a28d45708007032e000c1728b22800f000c027803316110016027823f0216023c113804f0421000e0278941000628d40028a93000e031c1b48023164e04744a08003146a00145498007009e031c1b6836900462c9c16a8425080e2ccc6878b2f00f2024c1cd8b2d070e05c2049c8c30952231a03cc29d070e168a011c013007e014c0f1834b01e22ee2003c003027100160018a3515c20a845998005133a188c2f580c9164e052c0018a35061211840278387165e2cb417a839b05b60cec0658368800b000c51a83090196000c51a8ae1031e081c576400380462a4c0498b33000e2b845848005089606d41918b1915e2188c03c863500060a0c59340038b3a326c0de81a50005024e0118a9315c2024c222828280470344570844b00460b541768303026a2c9a011c1b916662b8419186230c6a06cc578848b1632066c002842301ba008c51782250306257c0de81a68047092c0018023022e080a06ec1b91666089c047898109522142068c04f01ba0344570819b10bd037606e8303164d03760c88ae0809f013c51a84d115c200140c88169164d024e197814d164d013e027809300a62c9c18481228127024c59381230612024c59381530245024e183804f809e024c591404f83b213441048b33009e2a4c197833716562cc40148387164e2cb4597839b05ea03742308ae10896010c02882df15da17ac0c786bb0d71013e361842504122ccc4a08153009a013c10e817196620cac595816b822a322a049c1d90596048c593805302ea024c5498155807a295a049c013066a2ccc26d809282472b84591844b09a20bc40aa8123140d0556570818f15da0144591815518ce00f4549833509ba2cca0aacae10332012c5844105810a004c01e808d0439024e4a0833306522cc4595861f092e0d0c0498104829b00a4595414b866e2cc209cc309146904d60cd8d52825f00fc63341238d7e19d461f411d85ea2cba088c33515250016576800501a30c0459740c980520cbc595405982e2246c02a8059043902b603481da8137071c4488885029a222a04ac0130511022e0098129159a082c6564081802604b40988cad0102046401e81a0804b004c087811300de3334046401f803e043c0098ce1199a027c046401f803e01a404a8109029604740098ce1199a1b9c04f812d050202d415583890135007e04a811d05460504009801f03d60a2c670401f823a04a400f82ab0049007e08e809500d22a5c13381f100e609a4094812d003e04240a582a3028203240458379015a048c0e9806912fd02b61a980ac81930a8c13d81ad045a0d3405a409580260a24670403b903e212c42686ef1085001e1268134800b011409c400380062e745ad818f000e2fdc00280c90475001601d8005154900ee04a8bd9000e2fdc01d832717d102de19d83688077001c5fb81b316b602545ec803b089e0724315867500460cc45fa8d2d179602141bc8117044a02dc66581d7041d02de04a8bd90392188c2f58003173a0da419d834317e62f8417782dc812b2d6c0038bf7089e072431285ef0c4618d40018b9d02aa26e44da8005154a118c04a8be10052)) (q (ReplayFast.packedGroup 6 0x1ac05a802e80170054005801b1175005e00a800f00d2004c04c809f011a076c17388b306d602cc017806b0219002e034801500160db4011800e8017005454b88a1001e0444443885d04a2005c00f88ab012201a441b8013004a333404f80f9011a018405d860d0c9e002c4e488b8801f005400788870276341c45d885d0252046c045801b88f222ca007c01519c204c41f980770252046c04588b310ba003c23c88ba801f04a4656803f0236022c14c8a97001e17e400e40178026005a004c11f0095000e0e7809b199a022c02b80f90212020403a825f1a02027c009806b004e049c022806101220bb404281d702920c24183834d0076016403883f300ba033402280a107b6097c132824d0552005405f8c3f020e002433b8673043207fc32f8699056a000c07f823702020e2429e808900aa025c2ac826d0522006c2e285c304ae237200dc01500d201f400d8021077621dc04e88a68037051c4208833107a2bac269801a80fb01f403f8475106220ec41583b3013b05cc574407f88ea20fa03ec02101761834327807d08ea236a03ec78d08ea2292038c0590076026c07c83070612333404580570212020412f8d01024e0114050809f00d2004c035802700c2024404281d70292005403e83db07e601c203eca37042e28e2038c24500e2008405d80df061901c606c8101033e30c202cc03b01f2026c184808500ba015c0848081199a022c093804500ea0d3403f83070676097c680809f002601ac01380cd04ca0bb415a81b300b201f403880bf15b501f6009811707120882038cc79064e03aa02ccb4516e208045bc869116e62cec04b807d05ba09b431b81aa807703e404d8309010a01746668057021202040458127008a01fc183825f1a02027c034801300d6009c066809107b6099417681d702920aa400a803b056a06cc04e8575159e035c03880a5168a2d8c5a6805916e5029666880ab15bd01c60388009146e0a5420d8418813b0f6c00a826500d2024401d824100ba097c68080cd013a02941c480a70ad601c451b40a780ba029c66880eb01570c9c56d40a795ae0b0c5b88b7516e603cc00040a580ba029c00180a519a201c411440a7814e05f410d40a7846215e44b540a5800601c45c4409d88ea226a04dc1d7010f0054057408583ae01a40858085006607b4104869a810b01a4085809a80ff030c042401183160042021c27309ba02ba01cc087014d003e065807f007e003c01c8155041a050a01cc009021201fc01f801d147201740738039059a19c42f5809d117e04ac0218d58813b291c0dd81b106660cbc13a809d18b2127c06a409d96ce063c5d2407f807e07f40c9403f807e0c24095403f8612027401f807f014701a4016409d8b4a032c63e80928137187416980ae80ff319c036c05301c9016613780c6809703f41be402b959606ea014c0a30041008e09185dd02f613640d981d700b200a401582350556008c04b812b06ae01fc055834f009601b408b809a80db041407683968097004c020809d026500ae02c81b9005500a61a98029022a3262014c059036606e42ee80290a9e0b3c05c402980b2012c01440598052074c09181d9002601641a98099013e01b409a830a80db0e340404059805213640e981230162049402c815700da03d202cc123005232f426c80b1024a152c0e9801300fe03d4006801900b205fc0818341023e0292058c02909b2048c2ee812b016222fc04a40b180fe152c00980b1069e144c0684135816a01ac084802e80db0164036412f94ea0a32095c01502ad03d6131818081cb01341a7406390e6018c41c40d180aa03d40684085868e02d2008c3f3026204fc0f384f302c202140f981ef00220064095408589e6087c6858cc103ce20bc661808501e200f40728051049104ae07d802e8247026404a8013060e00f404680150226055a04ecd39084a05aa03ac12700ea0272090c24d00af0a64014c09f0051002e02b8307030e14cc0054017801a005c10a411d802633340994015802a0fbc040411184ce009206ec1290236022a00ac3ef0029020e01e81270105033e17a8b1a802b005408880cf027a037409540cf822201a4123811d000e047c09083430b46033a090c111021201a412384150b4a0d3c089803d026104760888069007e0fbc63e8015048e16940848113023a02c4016834e823b04bc088411380260d2c029802e82230fbc04a88ac820b07ec17d82f505b103e6656809502510056034801307de31f452e81370b421694089810f007a03e407b81df002a0f5c1a08309048e078c03f40eb95be03ac5c24007800e07a2078c00703e903b6003810481d3001c102409d800e027206ec00704b5036e0038188810f001c04340d7800e035a06ac007036d034e003816681a3001c15940c1800e0302067c00704b10326003816c816f001c11640a5800e070a023c007008d025e00381a2810b001c0bc4083800e059203ac0070281019e00380ec80ab001c06a4045800e01d201ac053117d00be00381e0805b001c01f83091a72003c0b2842508b60c8431c82b68053004c149400995aa01145858069006a2c5c0048a2b042600b4545899d065e188c0418b0f0bd600a402a8b0d09a202dc4a2402d805a2c5456a8009145600bc1098035162e011458588d30c46020c2f582d5084a0cac58780291926) (q (ReplayFast.packedGroup 5 0x6cc0028007039600ba002c1cd002a0012000c001010d001e00080ac800b0064000c00501ba0002002c00100ae0d4c07c80e903a60012000c00100ad0016037801a80030004011813b021a00040118129023e094c566801f0bba00140068017002a13640648157025e152c0198389016e32c41a7863112e900060028001008a03e2000c129023e00540218007027609740fb80050376074c01c8079044a0e3402e8043033a0b040008c5b0559001e0028007001200440938047001603dc07e82e9084610bc11b82d50519002e0038009021a00540ab8109007a044a004c00703ae00540218ce104a604ec34d8053038a08f4004802b0041002602482c705d210bc06d4007802a055c2638007001204a400784251a7232b2004c007000a0104022811c800f075c135801502ae131c0038129159a094c08d800f069e127401d80e310f60a5a003c00501f601140864005826204b408c804b000a014407c4005825a005409881570232131c025800500da0252002c12d03ce001400a804f04c604c4008809f02ae046408d83431692004c212843501c61b0c00340058262008c096811f023204c4008809103ce20bc0eb824d002a010c13581f703a6012c07c8157007e018401a815d00da028c007843501e20074002800b001221c415e8029004d002e00a804d0015007600e802504560004062802d006e316c018404d800a0132027c25d00ad01360348062802f01a400b40138026017a025c013051501160348082805f004c017403f80d2024a013c069106900964c582fb019d001e0eb8c67009a001c034807304d621ec13f401187e6015c26e8597004600946858013002233040f3809f03ae009c0e280a9005e05fc03d402789ba23c2004c151024200240118015007e077446540098552009c00488cb07da00fe6a088ce801323441548027002a233c1ea86b1029e0f6c004403b89ba0fcc077402d975e2f5c3718b20804f095407d824d021d0066034836a801b003400c80f7011e0432006c5dd001a08bc131826700b50036009822f071a00fc2ee800d0046098c1c382ab005a0c0c18482d1059e32b4679824f0076009c0d781ba8077074c13e402d802a01a401d803f0046055c34d808f005a01b201fc03f014603e201fc03b002a01a40ad836d061233ca01dc38d109d00ce2a5854d068a03040694031889e05ba013c01300be023407040259a16019a010c6f9015100360218d0f09ba00cc592804f04e601a41588a21189e08240f28cf3001a0ba40ac401780ae294c05e80650061003e09e856e8017005442e800f0026027c04c808d002e074c0058353021a006e0348013011a) (ReplayFast.packedGroup 0 0xae000400180f90212001c037806b01ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18921 : (runProg 6 (evenMask 217) (s18921,get4 s18921 0) p18921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  intro h38 h52 h74 h76 h78 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u78 (R u76 Z785 76) 78) 79)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18921 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1294,(R Z6656 u108 108),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7689 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352⟩,⟨⟨(R u65 Z225 65),Z5530,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1496 u94 94),Z6854,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u52 Z2671 52),Z3651⟩,⟨⟨(R u79 Z551 79),(R Z6034 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u52 Z1838 52),(R Z7105 u74 74),(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z2978,(R Z3984 u84 84)⟩,⟨⟨(R Z964 u84 84),Z6260,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2116 106),(R (R Z7267 u82 82) u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3199,Z4402⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4778 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z6731 u74 74) u82 82),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u49 Z2524 49),Z7739,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨Z300,Z5604,Z300,Z300⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6935 u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2750,Z3756⟩,⟨⟨(R u79 Z656 79),(R Z6112 u74 74),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1922 u102 102),(R Z7135 u74 74),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3023 63),Z4044⟩,⟨⟨Z1037,Z6409,Z1037,Z1037⟩,⟨Z2203,(R Z7343 u94 94),Z2203,Z2203⟩,(R u127 Z3248 127),Z4450⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4901,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1381,(R Z6755 u82 82),Z1381,Z1381⟩,⟨(R u113 Z2540 113),Z7813,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3539⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5774,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7010,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2826 63),Z3800⟩,⟨⟨(R u79 Z750 79),(R Z6166 u74 74),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),(R Z7186 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u52 Z3079 52),(R Z4232 u84 84)⟩,⟨⟨Z1142,(R Z6474 u108 108),Z1142,Z1142⟩,⟨Z2303,Z7577,Z2303,Z2303⟩,(R u63 Z3265 63),Z4506⟩⟩,⟨⟨⟨Z141,(R Z5275 u84 84),Z141,Z141⟩,⟨Z1427,Z6808,Z1427,Z1427⟩,(R u52 (R u49 Z2597 49) 52),Z3613⟩,⟨⟨(R Z455 u74 74),Z5890,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1791,(R (R Z7052 u74 74) u82 82),Z1791,Z1791⟩,Z2912,Z3866⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6212 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2075 104),(R Z7237 u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u63 Z3140 63),Z4328⟩,⟨⟨Z1256,Z6556,Z1256,Z1256⟩,⟨(R u38 Z2356 38),Z7604,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3297 127),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4706,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1298,Z6672,Z1298,Z1298⟩,⟨Z2467,(R Z7695 u94 94),Z2467,Z2467⟩,Z3378⟩,⟨⟨(R u65 Z237 65),Z5540,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1507,(R Z6876 u108 108),Z1507,Z1507⟩,(R u49 Z2706 49),Z3684⟩,⟨⟨(R u76 Z599 76),Z6062,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u104 Z1857 104),(R Z7117 u74 74),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z2991 u42 42),Z3998⟩,⟨⟨Z969,(R Z6276 u108 108),Z969,Z969⟩,⟨(R u106 Z2168 106),(R (R Z7286 u82 82) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3211,Z4412⟩⟩,⟨⟨⟨Z35,(R Z4783 u84 84),Z35,Z35⟩,⟨Z1341,(R Z6736 u74 74),Z1341,Z1341⟩,⟨(R u113 Z2528 113),Z7746,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3493⟩,⟨⟨(R u15 Z320 15),Z5653,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1606,(R Z6983 u94 94),Z1606,Z1606⟩,(R u38 Z2767 38),Z3762⟩,⟨⟨(R (R (R u78 (R Z718 u74 74) 78) u80 80) u94 94),(R (R Z6128 u74 74) u94 94),(R (R (R u78 (R Z718 u74 74) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u74 74) 78) u80 80) u94 94)⟩,⟨(R u38 Z1931 38),(R Z7150 u74 74),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u63 Z3035 63),(R Z4196 u84 84)⟩,⟨⟨(R Z1046 u22 22),Z6416,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2237 u108 108),(R Z7351 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3252 127),Z4462⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5225 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1392,(R Z6762 u82 82),Z1392,Z1392⟩,(R u52 (R u49 Z2544 49) 52),Z3557⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z5781,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7025,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2847 127),Z3827⟩,⟨⟨(R u79 Z754 79),(R Z6174 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2009 104),(R Z7215 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u52 Z3091 52),(R Z4240 u84 84)⟩,⟨⟨(R u88 Z1156 88),(R Z6500 u94 94),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2328,(R Z7584 u94 94),Z2328,Z2328⟩,(R u63 Z3269 63),Z4516⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5310 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u76 Z1439 76),(R Z6813 u108 108),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u113 Z2633 113),Z3617⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z5958 u74 74),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1815,(R (R Z7063 u74 74) u108 108),Z1815,Z1815⟩,(R u49 Z2932 49),Z3876⟩,⟨⟨(R Z886 u22 22),(R Z6220 u82 82),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u127 Z3162 127),Z4354⟩,⟨⟨Z1264,Z6568,Z1264,Z1264⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7611,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3317,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1302,(R Z6684 u108 108),Z1302,Z1302⟩,⟨(R Z2479 u40 40),(R (R Z7707 u94 94) u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3397⟩,⟨⟨Z247,Z5550,Z247,Z247⟩,⟨(R (R Z1524 u14 14) u22 22),(R Z6899 u74 74),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,(R u49 Z2719 49),Z3703⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z6088,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u38 Z1874 38),(R (R Z7122 u74 74) u94 94),(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z3004,Z4008⟩,⟨⟨Z978,Z6292,Z978,Z978⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z7299,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,(R Z3225 u94 94),Z4420⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1356,(R (R Z6743 u74 74) u108 108),Z1356,Z1356⟩,⟨(R u113 Z2532 113),(R Z7761 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3501⟩,⟨⟨(R u79 Z344 79),Z5712,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1630 u24 24),Z6992,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u86 Z2788 86),Z3767⟩,⟨⟨(R (R (R u78 (R Z723 u74 74) 78) u80 80) u94 94),(R Z6140 u74 74),(R (R (R u78 (R Z723 u74 74) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u74 74) 78) u80 80) u94 94)⟩,⟨(R u38 Z1941 38),(R Z7169 u74 74),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u127 Z3049 127),(R Z4208 u84 84)⟩,⟨⟨Z1075,(R Z6432 u108 108),Z1075,Z1075⟩,⟨Z2247,(R Z7412 u94 94),Z2247,Z2247⟩,(R u127 Z3256 127),Z4474⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5234 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1396,(R Z6774 u108 108),Z1396,Z1396⟩,(R u49 Z2549 49),Z3577⟩,⟨⟨(R u1 Z415 1),Z5788,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u106 Z1753 106),(R (R Z7040 u74 74) u82 82),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2859,Z3832⟩,⟨⟨(R u15 Z768 15),(R (R Z6192 u82 82) u94 94),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2061 104),(R Z7219 u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R Z3120 u108 108),(R Z4248 u84 84)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z6536,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2342,Z7591,Z2342,Z2342⟩,(R u63 Z3273 63),Z4534⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5454,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1455,Z6828,Z1455,Z1455⟩,(R Z2645 u116 116),Z3632⟩,⟨⟨(R u15 Z529 15),Z5968,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u52 Z1821 52),(R Z7081 u74 74),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u113 Z2946 113),Z3881⟩,⟨⟨Z917,(R Z6232 u82 82),Z917,Z917⟩,⟨Z2096,(R Z7248 u82 82),Z2096,Z2096⟩,(R u127 Z3166 127),Z4366⟩,⟨⟨Z1285,Z6588,Z1285,Z1285⟩,⟨(R u78 Z2390 78),(R Z7623 u108 108),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3324,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4728,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1306,Z6700,Z1306,Z1306⟩,⟨(R u49 Z2510 49),(R (R Z7726 u94 94) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3418⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z5584,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6909 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2733 113),Z3729⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R Z6104 u74 74) u82 82),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1917,(R (R Z7127 u74 74) u94 94),Z1917,Z1917⟩,(R u106 Z3010 106),Z4032⟩,⟨⟨(R u52 Z985 52),(R Z6330 u108 108),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z2189,Z7324,Z2189,Z2189⟩,(R Z3229 u94 94),Z4430⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1366,(R Z6749 u82 82),Z1366,Z1366⟩,⟨(R u113 Z2536 113),Z7792,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3521⟩,⟨⟨(R Z375 u40 40),Z5739,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1659,Z6997,Z1659,Z1659⟩,(R Z2800 u102 102),Z3774⟩,⟨⟨(R u15 Z741 15),(R (R Z6152 u74 74) u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z7177 u82 82) u94 94),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,(R u127 Z3061 127),(R Z4216 u84 84)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z6447,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R Z2266 u12 12) u42 42),Z7445,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,(R u127 Z3260 127),Z4494⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5255 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1405,Z6780,Z1405,Z1405⟩,(R u113 Z2573 113),Z3598⟩,⟨⟨(R u65 Z447 65),Z5856,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1785,(R (R Z7044 u74 74) u82 82),Z1785,Z1785⟩,(R u104 (R u88 Z2895 88) 104),Z3848⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6200 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2065 104),(R Z7225 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z3124,Z4316⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z6548,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2347,Z7596,Z2347,Z2347⟩,(R u127 Z3293 127),Z4542⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5509,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1490,(R Z6843 u108 108),Z1490,Z1490⟩,(R u52 Z2667 52),Z3642⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6024,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u52 Z1828 52),(R Z7099 u74 74),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u113 Z2955 113),Z3885⟩,⟨⟨Z936,Z6244,Z936,Z936⟩,⟨(R Z2107 u42 42),(R Z7255 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3195,Z4378⟩,⟨⟨Z1289,Z6616,Z1289,Z1289⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7638 u94 94) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3341,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4694,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1295,Z6660,Z1295,Z1295⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7691 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3357⟩,⟨⟨(R u65 Z226 65),Z5531,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1497 u94 94),(R Z6858 u108 108),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u52 Z2672 52),Z3679⟩,⟨⟨(R u79 Z555 79),(R Z6036 u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 Z1845 104),(R Z7106 u74 74),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2986 u42 42),Z3990⟩,⟨⟨(R Z965 u84 84),Z6264,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2119 106),(R Z7270 u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3200,Z4406⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4780 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6732 u74 74),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2525 113),Z7742,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3488⟩,⟨⟨(R u15 Z308 15),Z5615,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6960 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2753,Z3758⟩,⟨⟨(R u79 Z657 79),(R Z6118 u74 74),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1923,(R Z7136 u74 74),Z1923,Z1923⟩,(R u63 Z3024 63),Z4046⟩,⟨⟨Z1038,Z6410,Z1038,Z1038⟩,⟨Z2230,(R Z7344 u94 94),Z2230,Z2230⟩,(R u127 Z3249 127),Z4454⟩⟩,⟨⟨⟨Z88,(R Z5208 u84 84),Z88,Z88⟩,⟨Z1388,(R Z6756 u82 82),Z1388,Z1388⟩,Z2541,Z3540⟩,⟨⟨(R u104 Z386 104),Z5776,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7011 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2834 127),Z3813⟩,⟨⟨(R u79 Z751 79),(R Z6168 u74 74),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),(R Z7189 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u52 Z3085 52),(R Z4234 u84 84)⟩,⟨⟨(R Z1151 u24 24),(R Z6476 u108 108),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2304,(R Z7578 u94 94),Z2304,Z2304⟩,(R u63 Z3266 63),Z4508⟩⟩,⟨⟨⟨Z160,(R Z5307 u84 84),Z160,Z160⟩,⟨(R u76 Z1430 76),Z6809,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u52 (R u49 Z2598 49) 52),Z3614⟩,⟨⟨(R (R (R Z481 u12 12) u14 14) u42 42),Z5915,(R (R (R Z481 u12 12) u14 14) u42 42),(R (R (R Z481 u12 12) u14 14) u42 42)⟩,⟨Z1799,(R Z7055 u74 74),Z1799,Z1799⟩,(R u49 Z2920 49),Z3868⟩,⟨⟨Z878,(R (R Z6214 u82 82) u108 108),Z878,Z878⟩,⟨(R u104 Z2076 104),(R (R Z7238 u82 82) u94 94),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 Z3152 127),Z4346⟩,⟨⟨Z1257,Z6562,Z1257,Z1257⟩,⟨(R u38 Z2362 38),Z7606,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3298 127),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1299,(R Z6674 u108 108),Z1299,Z1299⟩,⟨(R Z2475 u40 40),(R Z7697 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3392⟩,⟨⟨(R u65 Z238 65),Z5547,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1513,(R (R Z6890 u74 74) u94 94),Z1513,Z1513⟩,(R u49 Z2707 49),Z3686⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z6064,(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z7118 u74 74) u94 94),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z2992,Z4000⟩,⟨⟨Z972,Z6280,Z972,Z972⟩,⟨(R u106 Z2170 106),Z7294,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3217,Z4414⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,(R (R Z6737 u74 74) u94 94),Z1343,Z1343⟩,⟨(R u113 Z2529 113),(R Z7754 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨(R u79 Z335 79),Z5659,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1622,(R Z6984 u94 94),Z1622,Z1622⟩,(R Z2775 u22 22),Z3763⟩,⟨⟨(R (R u78 (R Z719 u74 74) 78) u80 80),(R Z6130 u74 74),(R (R u78 (R Z719 u74 74) 78) u80 80),(R (R u78 (R Z719 u74 74) 78) u80 80)⟩,⟨(R u38 Z1932 38),(R Z7151 u74 74),(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R u63 Z3036 63),(R Z4198 u84 84)⟩,⟨⟨(R Z1048 u22 22),Z6420,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2238 u108 108),(R Z7352 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3253 127),Z4466⟩⟩,⟨⟨⟨Z113,(R Z5231 u84 84),Z113,Z113⟩,⟨Z1393,(R Z6763 u82 82),Z1393,Z1393⟩,(R u52 (R u49 Z2545 49) 52),Z3560⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5782,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1712,(R Z7027 u108 108),Z1712,Z1712⟩,(R u127 Z2850 127),Z3829⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z6182 u82 82),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R u104 Z2010 104),(R (R Z7216 u82 82) u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3101,(R Z4242 u84 84)⟩,⟨⟨(R u88 Z1161 88),(R (R Z6514 u94 94) u108 108),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2329,(R Z7587 u94 94),Z2329,Z2329⟩,(R u63 Z3270 63),Z4522⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5419,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1442 u84 84),Z6814,(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u113 Z2634 113),Z3618⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u42 42),(R Z5959 u74 74),(R (R (R Z485 u12 12) u14 14) u42 42),(R (R (R Z485 u12 12) u14 14) u42 42)⟩,⟨Z1817,(R Z7066 u74 74),Z1817,Z1817⟩,Z2935,Z3878⟩,⟨⟨(R Z887 u22 22),(R Z6226 u82 82),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z7244 u82 82) u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,(R u127 Z3163 127),Z4356⟩,⟨⟨Z1280,Z6572,Z1280,Z1280⟩,⟨(R u78 Z2384 78),(R Z7618 u108 108),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3318,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4720,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1303,(R Z6686 u108 108),Z1303,Z1303⟩,⟨(R u104 Z2494 104),(R Z7708 u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3399⟩,⟨⟨(R u38 Z251 38),Z5564,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z6900 u74 74),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,(R u113 Z2727 113),Z3704⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),Z6096,(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108)⟩,⟨(R u38 Z1879 38),(R (R (R Z7123 u74 74) u94 94) u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u106 Z3005 106),Z4018⟩,⟨⟨(R u52 Z979 52),(R Z6307 u94 94),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z7305,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,(R Z3226 u94 94),Z4422⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4836,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1362,(R Z6746 u74 74),Z1362,Z1362⟩,⟨(R u113 Z2533 113),(R Z7762 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3505⟩,⟨⟨(R u79 Z346 79),Z5713,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1631 u24 24),Z6993,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2790,Z3769⟩,⟨⟨(R u15 Z727 15),(R Z6146 u74 74),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1942 38),(R Z7172 u74 74),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R u127 Z3050 127),(R Z4210 u84 84)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z6436,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2248,Z7413,Z2248,Z2248⟩,(R u127 Z3257 127),Z4476⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5235 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1399,Z6775,Z1399,Z1399⟩,(R u49 Z2550 49),Z3579⟩,⟨⟨(R u1 Z424 1),Z5826,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u106 Z1758 106),(R (R Z7041 u74 74) u82 82),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u52 Z2860 52),Z3837⟩,⟨⟨Z811,(R Z6194 u82 82),Z811,Z811⟩,⟨(R u104 Z2062 104),(R Z7221 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R (R Z3121 u108 108) u116 116),(R Z4250 u84 84)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z6538,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2343,(R Z7592 u108 108),Z2343,Z2343⟩,(R u63 Z3274 63),Z4536⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5469,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1456,(R Z6831 u94 94),Z1456,Z1456⟩,(R u52 Z2664 52),Z3637⟩,⟨⟨(R u15 Z530 15),Z5996,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1822,(R (R Z7096 u74 74) u94 94),Z1822,Z1822⟩,(R u113 Z2947 113),Z3882⟩,⟨⟨Z922,Z6236,Z922,Z922⟩,⟨Z2099,(R Z7249 u82 82),Z2099,Z2099⟩,Z3175,Z4370⟩,⟨⟨Z1286,Z6596,Z1286,Z1286⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7626 u108 108),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3325,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4730,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,Z6710,Z1307,Z1307⟩,⟨(R u49 Z2511 49),(R Z7729 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3420⟩,⟨⟨(R u78 Z284 78),Z5585,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6912 u82 82) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2738 113),Z3733⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z6106 u74 74),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1918 u102 102),(R Z7128 u74 74),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3013,Z4034⟩,⟨⟨(R u52 Z986 52),Z6346,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2191,Z7330,Z2191,Z2191⟩,(R u63 Z3234 63),Z4432⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4891,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,(R Z6751 u82 82),Z1369,Z1369⟩,⟨(R u113 Z2537 113),Z7806,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3524⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5748,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6999,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2814 63),Z3793⟩,⟨⟨(R u79 Z747 79),(R Z6156 u74 74),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R Z7178 u82 82),Z1977,Z1977⟩,(R u127 Z3063 127),(R Z4222 u84 84)⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z6448,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z7448 u108 108),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,(R u127 Z3262 127),Z4498⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5258 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,Z6784,Z1412,Z1412⟩,(R u113 Z2575 113),Z3601⟩,⟨⟨(R u65 Z449 65),Z5857,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1786,(R (R Z7045 u74 74) u82 82),Z1786,Z1786⟩,(R u104 Z2899 104),Z3849⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6202 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2066 104),(R Z7226 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u63 Z3127 63),Z4318⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6549 u108 108),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2348,Z7599,Z2348,Z2348⟩,(R u127 Z3294 127),Z4544⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5519,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1491,Z6844,Z1491,Z1491⟩,(R u52 Z2668 52),Z3644⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6026,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u52 Z1832 52),(R Z7101 u74 74),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u113 Z2956 113),Z3886⟩,⟨⟨Z940,Z6248,Z940,Z940⟩,⟨(R Z2108 u42 42),(R Z7256 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3196,Z4384⟩,⟨⟨Z1290,Z6624,Z1290,Z1290⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7642 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3342,Z4680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1296,Z6668,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7692 u94 94) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3359⟩,⟨⟨(R u65 Z227 65),Z5532,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1501,Z6861,Z1501,Z1501⟩,(R u52 Z2673 52),Z3680⟩,⟨⟨(R u79 Z556 79),Z6040,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1848,(R (R Z7107 u74 74) u94 94),Z1848,Z1848⟩,(R Z2989 u42 42),Z3994⟩,⟨⟨(R Z966 u84 84),Z6270,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2135,(R Z7281 u82 82),Z2135,Z2135⟩,Z3201,Z4408⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4781 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z6733 u74 74),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u113 Z2526 113),(R Z7743 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨(R u15 Z309 15),Z5647,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6970,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2755,Z3759⟩,⟨⟨(R u79 Z660 79),(R Z6120 u74 74),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1929 38),(R (R Z7140 u74 74) u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u63 Z3025 63),Z4048⟩,⟨⟨(R Z1044 u22 22),Z6411,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2235,(R Z7345 u94 94),Z2235,Z2235⟩,(R u127 Z3250 127),Z4456⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5223 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1389,(R (R Z6759 u82 82) u108 108),Z1389,Z1389⟩,(R u52 (R u49 Z2542 49) 52),Z3542⟩,⟨⟨(R u88 Z391 88),Z5777,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7012,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2837 127),Z3823⟩,⟨⟨(R u79 Z752 79),(R Z6170 u82 82),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2006 104),(R Z7192 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u52 Z3086 52),(R Z4236 u84 84)⟩,⟨⟨(R Z1153 u24 24),(R Z6494 u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,(R Z7580 u94 94),Z2319,Z2319⟩,(R u63 Z3267 63),Z4510⟩⟩,⟨⟨⟨Z164,(R Z5308 u84 84),Z164,Z164⟩,⟨(R u76 Z1432 76),Z6810,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u49 Z2610 49),Z3615⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u42 42),Z5956,(R (R (R Z482 u12 12) u14 14) u42 42),(R (R (R Z482 u12 12) u14 14) u42 42)⟩,⟨Z1813,(R (R Z7057 u74 74) u94 94),Z1813,Z1813⟩,(R u49 Z2921 49),Z3874⟩,⟨⟨Z879,(R (R Z6216 u82 82) u108 108),Z879,Z879⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z7239 u82 82) u94 94),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R u127 Z3153 127),Z4348⟩,⟨⟨Z1259,Z6564,Z1259,Z1259⟩,⟨(R u106 Z2375 106),(R Z7607 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3299 127),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1300,(R Z6676 u108 108),Z1300,Z1300⟩,⟨(R Z2476 u40 40),(R (R Z7700 u94 94) u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3394⟩,⟨⟨(R u65 Z239 65),Z5548,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z6891 u74 74),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,(R u49 Z2713 49),Z3697⟩,⟨⟨(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),Z6068,(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108)⟩,⟨Z1871,(R (R Z7119 u74 74) u94 94),Z1871,Z1871⟩,(R u106 Z2997 106),Z4002⟩,⟨⟨Z973,Z6288,Z973,Z973⟩,⟨(R u106 Z2179 106),(R Z7296 u94 94),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3220,Z4416⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1349,(R Z6739 u74 74),Z1349,Z1349⟩,⟨(R u113 Z2530 113),Z7757,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R u79 Z340 79),Z5671,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1628 u24 24),(R Z6986 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2781,Z3764⟩,⟨⟨(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94),(R Z6132 u74 74),(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94),(R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94)⟩,⟨(R u38 Z1933 38),(R Z7162 u74 74),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u63 Z3037 63),(R Z4202 u84 84)⟩,⟨⟨(R u86 Z1051 86),Z6428,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2240 u108 108),(R Z7357 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3254 127),Z4470⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5232 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1394,(R Z6768 u94 94),Z1394,Z1394⟩,(R u49 Z2546 49),Z3561⟩,⟨⟨Z406,Z5784,Z406,Z406⟩,⟨(R Z1736 u42 42),(R Z7029 u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u127 Z2852 127),Z3830⟩,⟨⟨(R u15 Z766 15),(R Z6184 u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2013 104),(R Z7217 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3110,(R Z4244 u84 84)⟩,⟨⟨Z1181,(R (R Z6516 u94 94) u108 108),Z1181,Z1181⟩,⟨Z2330,Z7588,Z2330,Z2330⟩,(R u63 Z3271 63),Z4524⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5429,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1447,Z6817,Z1447,Z1447⟩,(R u113 Z2635 113),Z3619⟩,⟨⟨Z512,(R Z5960 u74 74),Z512,Z512⟩,⟨Z1818,(R Z7067 u74 74),Z1818,Z1818⟩,(R u113 Z2940 113),Z3879⟩,⟨⟨Z888,(R Z6228 u82 82),Z888,Z888⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z7246 u82 82) u94 94),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,(R u127 Z3164 127),Z4358⟩,⟨⟨Z1282,Z6580,Z1282,Z1282⟩,⟨(R u106 Z2386 106),Z7619,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3319,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1304,(R Z6688 u108 108),Z1304,Z1304⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7710 u94 94),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3412⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z5579,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1526 u14 14) u22 22),(R (R Z6906 u82 82) u94 94),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,(R u113 Z2731 113),Z3706⟩,⟨⟨Z618,Z6098,Z618,Z618⟩,⟨Z1886,(R (R Z7124 u74 74) u94 94),Z1886,Z1886⟩,(R u106 Z3007 106),Z4028⟩,⟨⟨(R u52 Z980 52),Z6310,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z7321 u94 94),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,(R Z3227 u94 94),Z4426⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4849,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1363,(R Z6747 u74 74),Z1363,Z1363⟩,⟨(R u113 Z2534 113),Z7764,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨Z349,Z5715,Z349,Z349⟩,⟨(R u88 Z1650 88),Z6995,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u86 Z2792 86),Z3771⟩,⟨⟨(R u15 Z728 15),(R Z6148 u74 74),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1943 38),(R Z7175 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u127 Z3051 127),(R Z4212 u84 84)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6445,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2250,(R Z7418 u108 108),Z2250,Z2250⟩,(R u127 Z3258 127),Z4482⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5237 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z6777,Z1401,Z1401⟩,(R u49 Z2551 49),Z3591⟩,⟨⟨(R u1 Z426 1),Z5853,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1761 u102 102),(R (R (R Z7042 u74 74) u82 82) u94 94),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u52 Z2870 52),Z3842⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6196 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2063 104),(R (R Z7222 u82 82) u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R (R Z3122 u108 108) u116 116),(R Z4252 u84 84)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z6540,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2344,Z7593,Z2344,Z2344⟩,(R u127 Z3291 127),Z4538⟩⟩,⟨⟨⟨Z194,Z5471,Z194,Z194⟩,⟨Z1465,(R Z6838 u94 94),Z1465,Z1465⟩,(R u52 Z2665 52),Z3639⟩,⟨⟨(R u15 Z531 15),Z6000,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u52 Z1826 52),(R Z7097 u74 74),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u113 Z2952 113),Z3883⟩,⟨⟨Z934,Z6242,Z934,Z934⟩,⟨Z2102,(R Z7251 u82 82),Z2102,Z2102⟩,Z3177,Z4374⟩,⟨⟨Z1287,Z6598,Z1287,Z1287⟩,⟨Z2401,Z7629,Z2401,Z2401⟩,Z3327,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1308,Z6712,Z1308,Z1308⟩,⟨(R u49 Z2515 49),Z7733,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3460⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z5586,(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6915 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2743 113),Z3735⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z6108 u74 74),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1919 u102 102),(R Z7129 u74 74),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3018,Z4036⟩,⟨⟨(R u52 Z990 52),(R Z6406 u94 94),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨Z2197,Z7331,Z2197,Z2197⟩,(R u63 Z3238 63),Z4440⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4892,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1375,(R Z6752 u82 82),Z1375,Z1375⟩,⟨(R u113 Z2538 113),(R Z7808 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3525⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5749,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7001,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2815 63),Z3794⟩,⟨⟨(R u79 Z748 79),(R Z6162 u74 74),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,(R (R Z7183 u82 82) u108 108),Z1989,Z1989⟩,Z3068,(R Z4224 u84 84)⟩,⟨⟨Z1129,Z6454,Z1129,Z1129⟩,⟨Z2295,(R Z7567 u94 94),Z2295,Z2295⟩,(R u127 Z3263 127),Z4500⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5264 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1423 76),(R Z6788 u108 108),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R Z2593 u82 82) u116 116),Z3602⟩,⟨⟨(R u65 Z450 65),Z5869,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1788,(R (R (R Z7048 u74 74) u82 82) u108 108),Z1788,Z1788⟩,(R u104 (R u88 Z2901 88) 104),Z3854⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6204 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2073 104),(R (R Z7227 u82 82) u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u63 Z3128 63),Z4322⟩,⟨⟨Z1235,(R Z6551 u108 108),Z1235,Z1235⟩,⟨(R u38 Z2350 38),(R Z7600 u108 108),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3295 127),Z4546⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5520,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1494 u94 94),Z6846,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u52 Z2669 52),Z3647⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z6030 u74 74),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1833,(R (R Z7102 u74 74) u108 108),Z1833,Z1833⟩,(R u113 Z2958 113),Z3934⟩,⟨⟨Z941,(R Z6252 u94 94),Z941,Z941⟩,⟨(R u106 Z2110 106),(R (R Z7260 u82 82) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3197,Z4392⟩,⟨⟨Z1292,Z6626,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7647 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3345,Z4684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4698,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1297,Z6670,Z1297,Z1297⟩,⟨Z2466,(R Z7693 u94 94),Z2466,Z2466⟩,Z3375⟩,⟨⟨(R u65 Z233 65),Z5538,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1504,(R Z6869 u108 108),Z1504,Z1504⟩,Z2700,Z3682⟩,⟨⟨(R u79 Z557 79),(R Z6060 u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z1851 104),(R (R Z7113 u74 74) u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2990 u42 42),Z3996⟩,⟨⟨(R Z967 u84 84),Z6272,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2167 106),(R (R Z7285 u82 82) u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3208,Z4410⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4782 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z6735 u74 74),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R u113 Z2527 113),Z7744,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3491⟩,⟨⟨(R u15 Z317 15),Z5648,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6982 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u38 Z2761 38),Z3761⟩,⟨⟨(R u78 Z706 78),(R (R Z6126 u74 74) u94 94),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u38 Z1930 38),(R Z7144 u74 74),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u63 Z3031 63),(R Z4194 u84 84)⟩,⟨⟨(R Z1045 u22 22),Z6412,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2236 u108 108),(R Z7349 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3251 127),Z4458⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5224 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1390,(R Z6760 u82 82),Z1390,Z1390⟩,(R u52 (R u49 Z2543 49) 52),Z3553⟩,⟨⟨(R u104 Z392 104),Z5778,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7014,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2840 127),Z3826⟩,⟨⟨(R u79 Z753 79),(R Z6172 u82 82),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2007 104),(R (R Z7197 u82 82) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3087,(R Z4238 u84 84)⟩,⟨⟨(R Z1154 u24 24),(R Z6496 u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2326,(R (R Z7583 u94 94) u108 108),Z2326,Z2326⟩,(R u63 Z3268 63),Z4514⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5309 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u76 Z1436 76),Z6812,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u113 Z2632 113),Z3616⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5957 u74 74),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1814,(R Z7058 u74 74),Z1814,Z1814⟩,(R u49 Z2929 49),Z3875⟩,⟨⟨(R Z885 u22 22),(R Z6218 u82 82),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z7240 u82 82) u94 94),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u127 Z3154 127),Z4350⟩,⟨⟨Z1260,Z6566,Z1260,Z1260⟩,⟨(R u78 Z2378 78),Z7608,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u127 Z3300 127),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1301,(R Z6682 u108 108),Z1301,Z1301⟩,⟨(R Z2478 u40 40),(R Z7706 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3395⟩,⟨⟨Z244,Z5549,Z244,Z244⟩,⟨(R Z1522 u22 22),(R Z6893 u74 74),(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u49 Z2718 49),Z3699⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),Z6072,(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108)⟩,⟨(R u38 Z1873 38),(R (R Z7120 u74 74) u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u106 Z3003 106),Z4006⟩,⟨⟨(R u52 Z974 52),Z6290,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R u106 Z2183 106) u108 108),Z7297,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3224,Z4419⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1350,(R Z6740 u74 74),Z1350,Z1350⟩,⟨(R u113 Z2531 113),(R Z7759 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨(R u79 Z341 79),Z5704,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1629,(R Z6990 u94 94),Z1629,Z1629⟩,(R u86 Z2783 86),Z3765⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z6136 u74 74),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u38 Z1934 38),(R (R Z7166 u74 74) u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u127 Z3045 127),(R Z4206 u84 84)⟩,⟨⟨(R u86 Z1059 86),(R Z6430 u108 108),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2241,Z7360,Z2241,Z2241⟩,(R u127 Z3255 127),Z4472⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5233 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1395,Z6771,Z1395,Z1395⟩,(R u49 Z2548 49),Z3575⟩,⟨⟨(R u1 Z414 1),Z5785,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u106 Z1752 106),Z7032,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2855,Z3831⟩,⟨⟨(R u15 Z767 15),(R (R Z6190 u82 82) u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z7218 u82 82),Z2029,Z2029⟩,(R (R Z3118 u108 108) u116 116),(R Z4246 u84 84)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6532 u94 94),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2339,Z7589,Z2339,Z2339⟩,(R u63 Z3272 63),Z4532⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5430,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1452,(R Z6824 u108 108),Z1452,Z1452⟩,(R u113 Z2636 113),Z3620⟩,⟨⟨(R u15 Z524 15),(R Z5962 u82 82),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1820,(R (R Z7071 u74 74) u94 94),Z1820,Z1820⟩,(R u113 Z2943 113),Z3880⟩,⟨⟨(R Z889 u22 22),(R Z6230 u82 82),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2083,(R (R Z7247 u82 82) u94 94),Z2083,Z2083⟩,(R u127 Z3165 127),Z4362⟩,⟨⟨Z1283,(R Z6584 u108 108),Z1283,Z1283⟩,⟨(R u106 (R u78 Z2387 78) 106),Z7622,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,Z3320,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1305,Z6696,Z1305,Z1305⟩,⟨(R u49 Z2509 49),(R (R Z7725 u94 94) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨(R u78 Z275 78),Z5582,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1553,(R Z6907 u82 82),Z1553,Z1553⟩,(R u113 Z2732 113),Z3725⟩,⟨⟨(R u15 Z634 15),(R (R Z6102 u74 74) u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1911,(R (R Z7126 u74 74) u94 94),Z1911,Z1911⟩,(R u106 Z3008 106),Z4030⟩,⟨⟨Z984,Z6316,Z984,Z984⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z7322,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,(R Z3228 u94 94),Z4428⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4855,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1364,(R Z6748 u82 82),Z1364,Z1364⟩,⟨(R u113 Z2535 113),Z7774,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3519⟩,⟨⟨Z353,Z5716,Z353,Z353⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6996 u108 108),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u86 Z2794 86),Z3773⟩,⟨⟨(R u15 Z730 15),(R (R Z6150 u74 74) u108 108),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1944 38),(R Z7176 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u127 Z3056 127),(R Z4215 u84 84)⟩,⟨⟨(R u86 Z1112 86),Z6446,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2259,Z7422,Z2259,Z2259⟩,(R u127 Z3259 127),Z4492⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5247 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1403,Z6778,Z1403,Z1403⟩,(R u113 Z2572 113),Z3595⟩,⟨⟨(R u65 Z446 65),Z5855,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,(R (R Z7043 u74 74) u82 82),Z1765,Z1765⟩,(R (R Z2883 u24 24) u40 40),Z3847⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6198 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2064 104),(R Z7223 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R Z3123 u108 108) u116 116),Z4314⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z6546,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2345,Z7595,Z2345,Z2345⟩,(R u127 Z3292 127),Z4540⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5504,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1470,Z6839,Z1470,Z1470⟩,(R u52 Z2666 52),Z3641⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6016,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1827,(R Z7098 u74 74),Z1827,Z1827⟩,(R u113 Z2953 113),Z3884⟩,⟨⟨Z935,Z6243,Z935,Z935⟩,⟨(R Z2105 u42 42),(R (R Z7252 u82 82) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3190,Z4376⟩,⟨⟨Z1288,Z6600,Z1288,Z1288⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7632,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3335,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4770 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1318,(R Z6726 u108 108),Z1318,Z1318⟩,⟨(R u49 Z2518 49),(R Z7736 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3464⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z5598,(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6921 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2745 113),Z3739⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z6110 u74 74),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1920 u102 102),(R (R Z7132 u74 74) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z3019 63),Z4042⟩,⟨⟨Z1023,(R Z6408 u94 94),Z1023,Z1023⟩,⟨Z2198,(R Z7332 u94 94),Z2198,Z2198⟩,(R u63 Z3247 63),Z4448⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4898,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1376,(R (R Z6753 u82 82) u94 94),Z1376,Z1376⟩,⟨(R u113 Z2539 113),(R Z7810 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3536⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5766,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7007,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z2824 63),Z3799⟩,⟨⟨(R u79 Z749 79),(R Z6164 u74 74),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1990,(R Z7184 u82 82),Z1990,Z1990⟩,Z3071,(R Z4230 u84 84)⟩,⟨⟨Z1141,Z6460,Z1141,Z1141⟩,⟨Z2300,Z7568,Z2300,Z2300⟩,Z3264,Z4502⟩⟩,⟨⟨⟨Z139,(R Z5274 u84 84),Z139,Z139⟩,⟨(R u76 Z1426 76),Z6791,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2594,Z3604⟩,⟨⟨(R u65 Z452 65),Z5870,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1789,(R (R Z7051 u74 74) u82 82),Z1789,Z1789⟩,(R u104 (R u88 Z2905 88) 104),Z3861⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6210 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2074 104),(R (R Z7233 u82 82) u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u63 Z3137 63),Z4326⟩,⟨⟨Z1236,(R Z6552 u108 108),Z1236,Z1236⟩,⟨Z2351,Z7601,Z2351,Z2351⟩,(R u127 Z3296 127),Z4548⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5522,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1495 u94 94),(R Z6851 u108 108),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u52 Z2670 52),Z3649⟩,⟨⟨(R u79 Z550 79),(R Z6032 u74 74),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u52 Z1834 52),(R Z7103 u74 74),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2965,(R Z3982 u84 84)⟩,⟨⟨Z963,Z6256,Z963,Z963⟩,⟨(R u106 Z2113 106),(R Z7264 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3198,Z4400⟩,⟨⟨Z1293,(R Z6654 u108 108),Z1293,Z1293⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7688 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3351,Z4688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18921 ok18921)
