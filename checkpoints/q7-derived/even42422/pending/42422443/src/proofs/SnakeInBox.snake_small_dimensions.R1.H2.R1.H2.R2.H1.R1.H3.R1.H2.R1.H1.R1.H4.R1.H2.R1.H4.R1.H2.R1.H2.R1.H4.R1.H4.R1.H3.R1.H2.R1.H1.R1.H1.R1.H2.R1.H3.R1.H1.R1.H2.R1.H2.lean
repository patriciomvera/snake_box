import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s37832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067569) (lf 801717702841729036) (lf 57349)) (node (lf 270363) (lf 100066497314860) (lf 936856481612562500) (lf 270363)) (node (lf 1135012671898730652) (lf 102265856147500) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925283) (lf 860278797688422412) (lf 1925283) (lf 1925283))) (node (node (lf 1188963496369373188) (lf 3227941) (lf 8707664924895688933396) (lf 1188963496369373188)) (node (lf 32438747504683) (lf 864770297587499024) (lf 32438747504683) (lf 32438747504683)) (node (lf 13289160840) (lf 954863182198259756) (lf 13289160840) (lf 13289160840)) (node (lf 13429788193594314358828) (lf 105014501376038) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 18143082815497) (lf 3359055) (lf 9002812842170206535722) (lf 18143082815497)) (node (lf 11216124835161333678124) (lf 116557896908816) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 133605361377491) (lf 1080963973643681844) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 882808887433527356) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 3252619) (lf 1062963868517138480) (lf 12282159251)) (node (lf 35737953542169) (lf 13825064984) (lf 35737953542169) (lf 35737953542169)) (node (lf 189124053745688) (lf 138552290541646) (lf 189124053745688) (lf 189124053745688)) (node (lf 16980599019) (lf 134148204068959) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335431) (lf 3187075) (lf 6936804511016068513804) (lf 1335431)) (node (lf 1564823) (lf 105564055535668) (lf 8707854109065387671632) (lf 1564823)) (node (lf 96716463925156082222497824) (lf 105564391079988) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443613413) (lf 945860934504169484) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033385995) (lf 3506479) (lf 8117450179329202356244) (lf 5033385995)) (node (lf 3288703019) (lf 92368640835600) (lf 3288703019) (lf 3288703019)) (node (lf 8634058124478159274122) (lf 1135012667535654956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 1098983323848310826) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 3293523) (lf 1062942977796407338) (lf 720655664502898824)) (node (lf 1089973376620322978) (lf 819740897712504856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 46734814781461) (lf 16107044916) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 909834889686761540) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107144219) (lf 3473791) (lf 9002857882564526833714) (lf 6107144219)) (node (lf 32439015923739) (lf 1080956280015552540) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 7896161339924160348238) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 9002677715489687502856) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 172037) (lf 3195149) (lf 891789699013197836) (lf 172037)) (node (lf 1368227) (lf 1080971125838446656) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 13825802318) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 860285395295158292) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 24740957921293) (lf 3359035) (lf 8707628905994274553894) (lf 24740957921293)) (node (lf 4094009357) (lf 963849490866208784) (lf 4094009357) (lf 4094009357)) (node (lf 1071971074416623758) (lf 1080981565829988396) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111225898279995991999184944) (lf 120952655151152) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14161207443) (lf 3293533) (lf 936849882931986480) (lf 14161207443)) (node (lf 7852236853) (lf 105557411594264) (lf 7852236853) (lf 7852236853)) (node (lf 134704470319301) (lf 136351656640566) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 945864786217418822) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944730714125) (lf 1335320) (lf 7748515317645549535288) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 10469408796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832803997) (lf 107764958093380) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527069) (lf 8707664918298619166728) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 8707628896098669903892) (lf 4765048839)) (node (lf 127005338443943) (lf 981897979403911246) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664488512300269574) (lf 954858784151683116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 105013293416468) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301739535) (lf 3227973) (lf 8707709970787567370278) (lf 5301739535)) (node (lf 131403384938639) (lf 864770297587728400) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712273) (lf 7822284274044454305838) (lf 1712273) (lf 1712273)) (node (lf 7718199347) (lf 936846585403932722) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 3244397) (lf 936856480001851440) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 105557411659800) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 116561118134336) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 945870277333106768) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230797) (lf 954870333855924252) (lf 8707746011679214305340) (lf 121506572230797)) (node (lf 68723839311925) (lf 113260167282716) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 882780300131205128) (lf 942181) (lf 942181)) (node (lf 974943) (lf 6936642381429482881036) (lf 974943) (lf 974943))))) (node (node (node (node (lf 90119) (lf 8657969217) (lf 891789696731316236) (lf 90119)) (node (lf 221199) (lf 107215269134380) (lf 9002956971651933814852) (lf 221199)) (node (lf 1564735) (lf 117659019165740) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 860285394758287372) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907719) (lf 3162407) (lf 7748461254658811691028) (lf 9731907719)) (node (lf 10994736881380318609451) (lf 1116971880478343184) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12175328519692063694914) (lf 12482723884) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399416036) (lf 105014769352746) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 44533509398541) (lf 3490127) (lf 7231970447087142141994) (lf 44533509398541)) (node (lf 1466419) (lf 136349106503696) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1080966172666970164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582258228) (lf 936852082962071612) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429905047) (lf 3539321) (lf 120953259130928) (lf 14429905047)) (node (lf 106115288719529) (lf 16107044888) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608357357961242) (lf 136353669906516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 6272523563778688778248) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597579) (lf 3285391) (lf 9002839847275296391180) (lf 1597579)) (node (lf 2214830105) (lf 138549404860468) (lf 990907373722501202) (lf 2214830105)) (node (lf 96718788228421268019740704) (lf 864791195288076342) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 76972794044428) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3326257) (lf 9002920916466635718676) (lf 11476770955)) (node (lf 4094009387) (lf 954855489643642896) (lf 4094009387) (lf 4094009387)) (node (lf 100949364644900102929465358) (lf 14630469676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 105015708942384) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155233928) (lf 3211609) (lf 882803388063301680) (lf 936836693155233928)) (node (lf 3825639475) (lf 11274649624) (lf 3825639475) (lf 3825639475)) (node (lf 6241820693) (lf 1080980466318344244) (lf 6241820693) (lf 6241820693)) (node (lf 1135043461982748884) (lf 945863680263340100) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107389979) (lf 107213659176976) (lf 8707755013380910923826) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 837755296490553372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 8043744299713359953998) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 6936741458422261956616) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 936825695286984716) (lf 10000343173)) (node (lf 160535408967724) (lf 14228414548) (lf 160535408967724) (lf 160535408967724)) (node (lf 1613893) (lf 16107503728) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 860290892853379092) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9887652997286160605188) (lf 3522875) (lf 882796790993518630) (lf 9887652997286160605188)) (node (lf 90673421238059478307651596) (lf 1134986279256424464) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 184725470322766) (lf 1135043453861691436) (lf 184725470322766) (lf 184725470322766)) (node (lf 141303419347153) (lf 129755190755376) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 1062950674377408560) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 131948911886360) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 105565599039546) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 108858631249990) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 117658683621400) (lf 8117504242315940200504) (lf 51131384569877)) (node (lf 35738222026805) (lf 1134992876326256668) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 860268901815189512) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 882780300735184904) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 882786895388868628) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 1135023667417153620) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430101703) (lf 1135002771930857516) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 1098983322371915796) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 3162439) (lf 9002893904764476096550) (lf 11745239183)) (node (lf 1071961176664227982) (lf 1134986279256490000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 116559910174766) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 97863514972210) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848892909928580) (lf 3375473) (lf 1062957271447273520) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 136347495333912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254360342726) (lf 136352327729216) (lf 135254360342726) (lf 135254360342726)) (node (lf 136905708437688) (lf 990907373118521426) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506840682645) (lf 11275624492) (lf 8707773033276978577468) (lf 121506840682645)) (node (lf 33538661785629) (lf 131951865233436) (lf 33538661785629) (lf 33538661785629)) (node (lf 13060808272824844976194) (lf 945860934235734024) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105591) (lf 747674507178983436) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 9518817189505810874372) (lf 17249050817) (lf 990868890009862156) (lf 9518817189505810874372)) (node (lf 1319067) (lf 131952334995500) (lf 1098986069003403332) (lf 1319067)) (node (lf 516143) (lf 864786797241565230) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 860290892316508172) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342585993) (lf 3162411) (lf 9002839851673342902292) (lf 11342585993)) (node (lf 129205167055019) (lf 702640710196887568) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385788735498) (lf 1135009369000722476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573168868) (lf 882810541734133802) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 82209907429036952849072140) (lf 3244369) (lf 7748479281151949111338) (lf 82209907429036952849072140)) (node (lf 63225878454323) (lf 9298113855443775946768) (lf 63225878454323) (lf 63225878454323)) (node (lf 6241820755) (lf 963875879145439284) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028083) (lf 990895278490615868) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677893641) (lf 3391869) (lf 134148204068912) (lf 1677893641)) (node (lf 105565532897448) (lf 963883575726948376) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139083) (lf 136353804124246) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 7231754255613330292744) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1089541) (lf 3350935) (lf 7674692288364302270476) (lf 1089541)) (node (lf 4362346521) (lf 1135007172595253302) (lf 9003074078436385194076) (lf 4362346521)) (node (lf 1153027620231151800) (lf 1116992774421282870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 1098983321835044876) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3375413) (lf 8117513229723985657876) (lf 11476885643)) (node (lf 59927477723179) (lf 1134999474738790416) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405666967755) (lf 954876376337989676) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 107758515421232) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3342681) (lf 990889780730806320) (lf 5570207763)) (node (lf 3557187605) (lf 105564391079960) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045637) (lf 102266795671606) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 107764958167108) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 878307490117713936) (lf 9002947954557074407474) (lf 14698127515)) (node (lf 138001394393267) (lf 1080949679992438812) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567320846287667228) (lf 9150566958536455831630) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 139105067245789) (lf 828737101985349640) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 1098955282677825548) (lf 13221666949)) (node (lf 1368103) (lf 14631067738) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 1080981569588297814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098148) (lf 891794096455729172) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 702640716170477700) (lf 3408193) (lf 91266444820518) (lf 702640716170477700)) (node (lf 61026184060967) (lf 7084333429808762830864) (lf 61026184060967) (lf 61026184060967)) (node (lf 184725470322704) (lf 1080959575597154350) (lf 184725470322704) (lf 184725470322704)) (node (lf 1153054011731837136) (lf 860288695843356722) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46731190509587) (lf 3178857) (lf 936852081955274800) (lf 46731190509587)) (node (lf 65424633258023) (lf 837765192095219736) (lf 65424633258023) (lf 65424633258023)) (node (lf 990909030104334484) (lf 113262180548666) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147497) (lf 1098987168514957382) (lf 8121147497) (lf 8121147497))) (node (node (lf 85837127663781805736280084) (lf 107213659275292) (lf 8117513249515194957880) (lf 85837127663781805736280084)) (node (lf 33539064504365) (lf 102265050841116) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832771233) (lf 105012487651336) (lf 14832771233) (lf 14832771233)) (node (lf 9335178535360133824700) (lf 936823496263729160) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3359007) (lf 945837291111579668) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 1135043456478969976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 426028) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 860285396503117862) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3293511) (lf 828755793683021866) (lf 11745222791)) (node (lf 35737416622097) (lf 8855274904083629555728) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 8855401021365870575662) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 860290895269298232) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558702747780) (lf 3482023) (lf 1062958370958917680) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 1080963973643681816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 8855401031261475225664) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615731) (lf 1098993770618060882) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572181645) (lf 1376419) (lf 8707809062073997606972) (lf 121506572181645)) (node (lf 95509714830349899919687724) (lf 8043708243428550230044) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1876163) (lf 74773770788872) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 765688905688498188) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1335429) (lf 2105585) (lf 6936777489418304241676) (lf 1335429)) (node (lf 1269911) (lf 864786790463569966) (lf 9003074066341757288518) (lf 1269911)) (node (lf 1564847) (lf 1080959579355742254) (lf 1564847) (lf 1564847)) (node (lf 893029) (lf 891789698409218060) (lf 893029) (lf 893029))) (node (node (lf 1812045835) (lf 3457325) (lf 846758100785922068) (lf 1812045835)) (node (lf 1053944579064422562) (lf 8855139796094808195088) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173398212802) (lf 963875879145439276) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584210991) (lf 945860936517435434) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059469) (lf 3162451) (lf 882798992432857130) (lf 114908697059469)) (node (lf 11289920815357093109778) (lf 9298239956233342550032) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 51132995625029) (lf 13825065012) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 1062952873400983612) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84626873552489231146975240) (lf 3539325) (lf 9002839868166017318962) (lf 84626873552489231146975240)) (node (lf 1116998273120780456) (lf 1135039055815114776) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 990912328639266970) (lf 138553095848026) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 70926889558109) (lf 666607514862911496) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 9002857861673805905932) (lf 4630585349)) (node (lf 1319069) (lf 12886237248) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 963875884648546368) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 860280997248581652) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3408183) (lf 1098959680724336660) (lf 1155085)) (node (lf 7315267629) (lf 864770297587662864) (lf 7315267629) (lf 7315267629)) (node (lf 113813078204559) (lf 1117005965339246636) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 114362027737136) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403094675) (lf 3539291) (lf 846777889042399280) (lf 10403094675)) (node (lf 3825639445) (lf 136350717116440) (lf 3825639445) (lf 3825639445)) (node (lf 102762974726246480931749908) (lf 9150449851752004452406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130803) (lf 1098986074036666436) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 1080971122617221136) (lf 846777891995222072) (lf 14698111115)) (node (lf 102816351084699) (lf 8855220867485170778140) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766869) (lf 8855401042256591503444) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 74773770403848) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 9002758786880050085908) (lf 2617319431)) (node (lf 1324114368627269638) (lf 16644595832) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15369543813) (lf 819750793317302316) (lf 15369543813) (lf 15369543813)) (node (lf 7315742763) (lf 945860935041040404) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771571798148) (lf 3522881) (lf 7231925408891845099558) (lf 85771571798148)) (node (lf 91277957943850287122137102) (lf 8855220860888101011472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 8855256906177794457646) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 882803389875388466) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801187861) (lf 3309929) (lf 1062952873400696880) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 1116988373152940056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 138550948364346) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8658034793) (lf 1062960575552520266) (lf 8658034793) (lf 8658034793))) (node (node (lf 86322065875085) (lf 864780749122306076) (lf 1062950674377801784) (lf 86322065875085)) (node (lf 68723570860077) (lf 7822284264148849655836) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752254009504) (lf 860288693024784392) (lf 140752254009504) (lf 140752254009504)) (node (lf 1056863) (lf 6272559594774731063308) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13745036271623) (lf 3490079) (lf 1098959680723877908) (lf 13745036271623)) (node (lf 11342758024) (lf 79167790186512) (lf 11342758024) (lf 11342758024)) (node (lf 14027382921) (lf 138546787024940) (lf 14027382921) (lf 14027382921)) (node (lf 110016824881924623630630956) (lf 891817740720455718) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1187857) (lf 3244363) (lf 936842186350526506) (lf 1187857)) (node (lf 62126769446957) (lf 8855301925681393827856) (lf 62126769446957) (lf 62126769446957)) (node (lf 133605092925651) (lf 864791188308672564) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867123) (lf 101162049855544) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691175955) (lf 3195253) (lf 1098989367538040880) (lf 3691175955)) (node (lf 66524279136309) (lf 12885426200) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120868889) (lf 117661569302606) (lf 8120868889) (lf 8120868889)) (node (lf 8255332443) (lf 1098999263142862940) (lf 8255332443) (lf 8255332443))) (node (node (lf 8117288054694580748428) (lf 138549740724348) (lf 1098981670956892220) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 9298239962830412316700) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1098983321566609416) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 7674611223571009454092) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 90117) (lf 8658067521) (lf 828739301008605196) (lf 90117)) (node (lf 270359) (lf 102265520603180) (lf 8707800059272789360708) (lf 270359)) (node (lf 1135012671898730652) (lf 105564391079980) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 860280996711710732) (lf 1990851) (lf 1990851))) (node (node (lf 1188963496839159814) (lf 3260709) (lf 9002812830075578630164) (lf 1188963496839159814)) (node (lf 32438747488267) (lf 9663873040) (lf 32438747488267) (lf 32438747488267)) (node (lf 13960265864) (lf 1080963973643681836) (lf 13960265864) (lf 13960265864)) (node (lf 139104396091627) (lf 91266445205542) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175837705) (lf 3408207) (lf 6936804527508742930474) (lf 26939175837705)) (node (lf 11216124826914795126800) (lf 117657408552976) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 133605092909203) (lf 1116992771199516724) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 891817742196850748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 3375481) (lf 1098992666072973360) (lf 14429642899)) (node (lf 66524816023605) (lf 14227767320) (lf 66524816023605) (lf 66524816023605)) (node (lf 1794139) (lf 117661971955796) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1099008064269221996) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597575) (lf 3195139) (lf 7748461250260765179916) (lf 1597575)) (node (lf 1564815) (lf 1335348) (lf 1062963868517335120) (lf 1564815)) (node (lf 96718788228421268288241712) (lf 1376308) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 945832893937762316) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 3522863) (lf 8707745989688981749780) (lf 5033517067)) (node (lf 33538393350187) (lf 819747500822282256) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695823) (lf 13825065004) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1098971775352168490) (lf 16175194287) (lf 16175194287))) (node (node (lf 7674566190327676371080) (lf 3342675) (lf 1098971775352242218) (lf 7674566190327676371080)) (node (lf 1089971177395601554) (lf 864776894657298456) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158293) (lf 16643981364) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863572) (lf 909834883244310596) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3959644179) (lf 3506559) (lf 882803390479368242) (lf 3959644179)) (node (lf 67623924949035) (lf 1116985077034582044) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 8043735292514105196622) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 747672308155727880) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 8707754992490189996044) (lf 4630683653)) (node (lf 1400995) (lf 1135012670153392192) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 14228455508) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 801722103908155412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 801731996492890150) (lf 9887652990688889487364)) (node (lf 7315365933) (lf 981863889644126224) (lf 7315365933) (lf 7315365933)) (node (lf 1071970524325265550) (lf 1080983764853276716) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111225898279995991998988336) (lf 12818645040) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013756563) (lf 3342685) (lf 945857082320945200) (lf 12013756563)) (node (lf 7852171285) (lf 360472) (lf 7852171285) (lf 7852171285)) (node (lf 117112149942421) (lf 8855392018564662329398) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 945864779774967878) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477269) (lf 548888) (lf 8117450199120411656248) (lf 33537319477269)) (node (lf 9224227824150619963546) (lf 954848888547082268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353181) (lf 12818645087) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 9002812823478508863496) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 801722100888240148) (lf 9597689991)) (node (lf 100616656707719) (lf 963886881576763476) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736546106338197510) (lf 981880382318559276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 81370840555540) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3260741) (lf 9002857875967457067046) (lf 5301985295)) (node (lf 855780147877691534) (lf 9664102416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948497) (lf 7896071250339426730030) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 945860937054306354) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 3260781) (lf 945863679390810160) (lf 117108525670547)) (node (lf 135802102669479) (lf 426008) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 117660629778496) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754200477940) (lf 990906273606893648) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121508719730843) (lf 963877533110681628) (lf 9002893916859104002108) (lf 121508719730843)) (node (lf 35738221912093) (lf 116558702215196) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 891817738707189768) (lf 876647) (lf 876647)) (node (lf 909407) (lf 7231790286609372577804) (lf 909407) (lf 909407))))) (node (node (node (node (lf 155655) (lf 17249050873) (lf 909804095509233676) (lf 155655)) (node (lf 778267) (lf 1335340) (lf 8707854102468317904964) (lf 778267)) (node (lf 532543) (lf 131952670539820) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 801717705861644300) (lf 1876069) (lf 1876069))) (node (node (lf 11342520455) (lf 3211559) (lf 8117396136133673811988) (lf 11342520455)) (node (lf 10994736874783114616842) (lf 756690508969115664) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12175256455500754599946) (lf 954865381221548076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957302051044) (lf 860285396771553322) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 26940249612297) (lf 3539279) (lf 7305757423382114566186) (lf 26940249612297)) (node (lf 32439284441139) (lf 138548129792016) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 1135009369000722484) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434528969722038816768052) (lf 945860937725395004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 963870385950048390) (lf 3187075) (lf 1062970465587003440) (lf 963870385950048390)) (node (lf 136902151184567) (lf 16643981336) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 138552693194836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 630578717843881992) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335443) (lf 3293443) (lf 7231970430594467725324) (lf 1335443)) (node (lf 2214830097) (lf 138551552344116) (lf 8707854110164899299410) (lf 2214830097)) (node (lf 106115557171361) (lf 12215189558) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449944167) (lf 1062926485121654796) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3162419) (lf 936830093333495828) (lf 13624254603)) (node (lf 3020251149) (lf 963862688898400272) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 16107044908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 101161445556272) (lf 16040911023) (lf 16040911023))) (node (node (lf 936836693155217544) (lf 3227993) (lf 891810587452260400) (lf 936836693155217544)) (node (lf 31339638579221) (lf 95668786282520) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433477) (lf 1135023662652096564) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 990899682979577924) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 89619861700624) (lf 9002902918560800620594) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 864776894657429532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846287716436) (lf 8855401038958056620110) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852565098911132447113276) (lf 765686710423339016) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221568645) (lf 3375377) (lf 8707800028486463782924) (lf 13221568645)) (node (lf 160535408902148) (lf 14228676692) (lf 160535408902148) (lf 160535408902148)) (node (lf 1459221260487139394) (lf 16644374648) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1621357445551800420) (lf 882810540257738772) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 86321394720907) (lf 3277117) (lf 891803990382477350) (lf 86321394720907)) (node (lf 1433647) (lf 783705503489703952) (lf 1433647) (lf 1433647)) (node (lf 184723389923344) (lf 837765192095268910) (lf 184723389923344) (lf 184723389923344)) (node (lf 1153054011731837136) (lf 129749620613168) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220629) (lf 3195235) (lf 1098979471933243440) (lf 1220629)) (node (lf 31339772698647) (lf 136347495268376) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206549) (lf 7822284280641524072506) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 1062958376529264710) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 117660831105048) (lf 936849884542795832) (lf 51131384569869)) (node (lf 35738222026797) (lf 7084369465202851627036) (lf 35738222026797) (lf 35738222026797)) (node (lf 778327) (lf 666607518017028104) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 8707745983091911983112) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 891794094777827348) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 1117010366271782998) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503843527) (lf 100059182432300) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 1098959680724262932) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 3211591) (lf 936839988938145830) (lf 13892722831)) (node (lf 35737416622125) (lf 7084369458605781860368) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033618214931) (lf 131953073193006) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 1062954527366152242) (lf 16577880275) (lf 16577880275))) (node (node (lf 116558702747794) (lf 3408241) (lf 1098986069003108400) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 138546787024920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211594469526) (lf 138551351017536) (lf 118211594469526) (lf 118211594469526)) (node (lf 140754200477880) (lf 115461539561554) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 103914654638221) (lf 95668787241006) (lf 936852083566051388) (lf 103914654638221)) (node (lf 68723570810925) (lf 136349911810076) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 945830694914506760) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 6936723446222775697420) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1106053) (lf 17249018097) (lf 76972793659404) (lf 1106053)) (node (lf 1319063) (lf 131954482479148) (lf 9003074065242245660740) (lf 1319063)) (node (lf 1581247) (lf 11678318638) (lf 1581247) (lf 1581247)) (node (lf 860261) (lf 882810539720867852) (lf 860261) (lf 860261))) (node (node (lf 756683911430455428) (lf 3195179) (lf 7231970434992514236436) (lf 756683911430455428)) (node (lf 129204361715851) (lf 7084252365015470014480) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314800843) (lf 12885426220) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 882798991828877354) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072136) (lf 3260753) (lf 846770195413827626) (lf 82209907429036952849072136)) (node (lf 63225878470707) (lf 8855401004873196158992) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704933445) (lf 1080969471201902644) (lf 5704933445) (lf 5704933445)) (node (lf 136905641320661) (lf 105015977771068) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3825410069) (lf 3416479) (lf 1099008059235991600) (lf 3825410069)) (node (lf 1116998273120780456) (lf 981897974504865816) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733373595) (lf 138552827412566) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 630578721601978376) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3178761) (lf 7748479264659274694668) (lf 872488965)) (node (lf 4362346513) (lf 864793393975787578) (lf 1099008059235991656) (lf 4362346513)) (node (lf 9445602264933595545760) (lf 12886278208) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798631) (lf 1098955282677751820) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624369291) (lf 3391797) (lf 9002956945263654748180) (lf 13624369291)) (node (lf 59926403964941) (lf 783705503087034384) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300559) (lf 963883575726948396) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 108858027065392) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422773267) (lf 3359067) (lf 97863514603568) (lf 3422773267)) (node (lf 7852171315) (lf 1376280) (lf 7852171315) (lf 7852171315)) (node (lf 51132995510293) (lf 7822257256844736544822) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896951) (lf 107759119622212) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627475) (lf 10939924496) (lf 1062947375842918450) (lf 12550627475)) (node (lf 103916399583387) (lf 1116978477548273692) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 9298140911126400680014) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245757) (lf 846751500763267080) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1105927) (lf 3490065) (lf 9003074034455920082956) (lf 1105927)) (node (lf 30239724199943) (lf 14631329882) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940565910645915652) (lf 1117024660258488432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 909832138022010900) (lf 1925227) (lf 1925227))) (node (node (lf 79174300680324) (lf 3440961) (lf 1062940778772693030) (lf 79174300680324)) (node (lf 25841409253391) (lf 95667175669776) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712335) (lf 1135002771930906670) (lf 1712335) (lf 1712335)) (node (lf 140753663541456) (lf 860290894866645042) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 29139004497941) (lf 3211625) (lf 945859281344233520) (lf 29139004497941)) (node (lf 93694038668630720082395158) (lf 864786790262095896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 116560715481146) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131113) (lf 936859779543466058) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127663781805736280076) (lf 89620667007004) (lf 8707809059874974351416) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 8855274910680699322396) (lf 33539064504349) (lf 33539064504349)) (node (lf 17181671632) (lf 74773166424072) (lf 17181671632) (lf 17181671632)) (node (lf 9445872510601273245884) (lf 8707800026287440527368) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 990873288056373268) (lf 13356032135)) (node (lf 101716168335497) (lf 1135043458626453624) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466157489704943750) (lf 116553870114860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 860288695038050342) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706439) (lf 3342663) (lf 846770192460939306) (lf 13892706439)) (node (lf 62126769446959) (lf 105562780467216) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020455122562727954) (lf 9150666020136072118318) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 882810542673657912) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 3506545) (lf 1098987168514752560) (lf 1237015)) (node (lf 1515577) (lf 1116992771199516696) (lf 1515577) (lf 1515577)) (node (lf 8120885333) (lf 9150666030031676768320) (lf 8120885333) (lf 8120885333)) (node (lf 8389615723) (lf 1098993765584724050) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730837) (lf 117659019796566) (lf 9002956967253887303740) (lf 121508719730837)) (node (lf 95509714816837451367415836) (lf 8855392004271011168284) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876131) (lf 1062924286098399240) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 6789167508031340363788) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1597573) (lf 17248952513) (lf 7231925394598193938444) (lf 1597573)) (node (lf 1269903) (lf 11678277678) (lf 936859780147445834) (lf 1269903)) (node (lf 1581121) (lf 1116988376374771758) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 909832137485139980) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 3359023) (lf 8707709960891962720276) (lf 2885787659)) (node (lf 1053937981793255562) (lf 9150287701274697891856) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981897982089117834) (lf 981890277923356716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 105014769811498) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520417976457) (lf 3195219) (lf 8707746001783609655338) (lf 88520417976457)) (node (lf 102816619585683) (lf 9298275985030361579536) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045651) (lf 14227767348) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 1098981670956818492) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269787) (lf 3359103) (lf 7231970451485188653106) (lf 1269787)) (node (lf 136352328261800) (lf 92369446076444) (lf 136352328261800) (lf 136352328261800)) (node (lf 1126020867820241050) (lf 136355548954736) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329366109) (lf 6936642379230459625480) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 882782499758440460) (lf 1409392645)) (node (lf 12953329809) (lf 12885450816) (lf 12953329809) (lf 12953329809)) (node (lf 581699) (lf 1080969474960392256) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 765693306889125908) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559947) (lf 3424567) (lf 9003074038853966594068) (lf 15944059559947)) (node (lf 33538393350157) (lf 9664036880) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074416656582) (lf 1080980466318344236) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129722499121) (lf 114355585286192) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 3178845) (lf 882806686598234160) (lf 12013707411)) (node (lf 7852204085) (lf 95660598984728) (lf 7852204085) (lf 7852204085)) (node (lf 121510330785989) (lf 116560447045686) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 1098986069003329604) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 107212852920344) (lf 8707709980683172020280) (lf 14698373275)) (node (lf 138001260109995) (lf 819740897712701468) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733455517) (lf 9150666041026793046100) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 1062924286098276360) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 765693303735009300) (lf 4764803079)) (node (lf 1324114369164140550) (lf 16912769148) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1026937276495052932) (lf 837765192095219756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 945837291984273428) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3547567) (lf 9002812839971183280166) (lf 1171471)) (node (lf 96218744414351) (lf 9150368766067990708240) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 102266258800686) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 891817741525762098) (lf 7852679219) (lf 7852679219))) (node (node (lf 83417800140907063963435012) (lf 3342697) (lf 1098981670956531760) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 1135002771930857496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8855392020763685584954) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 1062960569982378058) (lf 8121032761) (lf 8121032761))) (node (node (lf 103914386186389) (lf 10940022812) (lf 9003074058645175894072) (lf 103914386186389)) (node (lf 68723570860061) (lf 7896071240443822080028) (lf 68723570860061) (lf 68723570860061)) (node (lf 17181573280) (lf 860290892048072712) (lf 17181573280) (lf 17181573280)) (node (lf 1007735) (lf 666609713886167052) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13745036271621) (lf 3522847) (lf 6936777493816350752788) (lf 13745036271621)) (node (lf 101166412513416) (lf 783705503086870544) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027366537) (lf 864791188308672556) (lf 14027366537) (lf 14027366537)) (node (lf 13429734148749317144620) (lf 909832139229970470) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9346855575561) (lf 3260747) (lf 93465468076074) (lf 9346855575561)) (node (lf 62125695672337) (lf 9150449830861283524624) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211795902611) (lf 12214255668) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329415221) (lf 1062954527768805432) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3691175943) (lf 3277173) (lf 945870276460675120) (lf 3691175943)) (node (lf 35737953558553) (lf 954868679756480536) (lf 35737953558553) (lf 35737953558553)) (node (lf 189124053745748) (lf 119860592590926) (lf 189124053745748) (lf 189124053745748)) (node (lf 8255332411) (lf 129755190755432) (lf 8255332411) (lf 8255332411))) (node (node (lf 8117414157133615939732) (lf 95668450738220) (lf 9003074060844199149628) (lf 8117414157133615939732)) (node (lf 139101174472861) (lf 95668786282540) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 1098953083654496264) (lf 1892515) (lf 1892515)) (node (lf 1153058960071049406) (lf 765688909446594572) (lf 1153058960071049406) (lf 1153058960071049406)))))) (node (node (node (node (node (lf 155653) (lf 8658034801) (lf 846753699786522636) (lf 155653)) (node (lf 778273) (lf 105564055535660) (lf 8117513256112264724548) (lf 778273)) (node (lf 138551150198940) (lf 1376300) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 765688908842614796) (lf 1990819) (lf 1990819))) (node (node (lf 1188963496839159812) (lf 3309861) (lf 6936804515414115024916) (lf 1188963496839159812)) (node (lf 58827831894059) (lf 954842291477086224) (lf 58827831894059) (lf 58827831894059)) (node (lf 13960249480) (lf 1116992771199516716) (lf 13960249480) (lf 13960249480)) (node (lf 139104396091621) (lf 1062954526560845862) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361882121) (lf 3440975) (lf 8707691958588081111082) (lf 44531361882121)) (node (lf 11216124835161333678096) (lf 119856431841296) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8929206034056162730178) (lf 864793387331960884) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329169461) (lf 891816086688284732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 3424633) (lf 1062964968028782640) (lf 12282159239)) (node (lf 66524279119897) (lf 14362001432) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398278219) (lf 119860995244116) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 1099008059235991647) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204363) (lf 3219847) (lf 828739304229896204) (lf 1204363)) (node (lf 855771900466610318) (lf 1597492) (lf 1098992666073170000) (lf 855771900466610318)) (node (lf 96718788228421268288241696) (lf 116559507521588) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 990896930777956364) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3211569) (lf 9002893894868871446548) (lf 9597722763)) (node (lf 26941055131661) (lf 864783497096069136) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523139655) (lf 14227767340) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 105015306240048) (lf 16040943823) (lf 16040943823))) (node (node (lf 936828446616682632) (lf 3391829) (lf 828760191729549360) (lf 936828446616682632)) (node (lf 1089973376418857106) (lf 10469212184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820741) (lf 16912449588) (lf 6241820741) (lf 6241820741)) (node (lf 1117027414004498644) (lf 936856481008582724) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107127827) (lf 3539327) (lf 8707746006181656166450) (lf 6107127827)) (node (lf 94902964506261946789871642) (lf 783712100156801052) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 8855392031758801862734) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 8707610875103090622472) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 565253) (lf 3260685) (lf 909804097522712588) (lf 565253)) (node (lf 1466531) (lf 13825761358) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 14362673238) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 860288693830090772) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887652997286160605194) (lf 3440955) (lf 828753594659766310) (lf 9887652997286160605194)) (node (lf 7315234829) (lf 1080943082922672144) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 1117024657037197356) (lf 1712209) (lf 1712209)) (node (lf 111225898279995991730552880) (lf 6980100144) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161240211) (lf 3318163) (lf 990893079265738800) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 113254932512792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 8855401025763917086774) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 990900776048754758) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 1597464) (lf 882806689014251576) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 963856087936040988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 860264503768612872) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 7231970428395444469768) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 828743699055116308) (lf 10134560903)) (node (lf 100617059360903) (lf 981901280086278228) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 1080959575597105196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 1062954525352886292) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3293509) (lf 882796793409601574) (lf 9731956875)) (node (lf 1071961176664260774) (lf 954842291477315600) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948497) (lf 8855301942174068244526) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 990896933328093234) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670533) (lf 3342701) (lf 990899676335603760) (lf 117108525670533)) (node (lf 100617327796375) (lf 117653515960344) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 119859653066816) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315284664) (lf 114356189388880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521223348365) (lf 1116999920441557020) (lf 8707755018878469062716) (lf 88521223348365)) (node (lf 68723839311917) (lf 117658213859356) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 891787499385962504) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 8707529812508821061644) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 155659) (lf 17249050865) (lf 936825693676109836) (lf 155659)) (node (lf 778255) (lf 1597484) (lf 9003002007648207601732) (lf 778255)) (node (lf 516155) (lf 136350717116460) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 860288693293219852) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907717) (lf 3309863) (lf 828743702276407316) (lf 9731907717)) (node (lf 10994736881380184383498) (lf 702640709660016656) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12175328513094792527882) (lf 1080966172666970156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 138554573168874) (lf 860288695306485802) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 44533509398537) (lf 3178833) (lf 7453331375972059414570) (lf 44533509398537)) (node (lf 30240126951443) (lf 8855391997673941401616) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929206034056095482002) (lf 12885426228) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 945859282216828988) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677910037) (lf 3219847) (lf 1098999263142838320) (lf 1677910037)) (node (lf 136901614297257) (lf 16912449560) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439179) (lf 119861129461846) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 6567671468958578475016) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7305757406889440149516) (lf 1597587)) (node (lf 4362346525) (lf 12215148598) (lf 9003002015344788996178) (lf 4362346525)) (node (lf 141300197728441) (lf 927841590071377974) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 1062954524816015372) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3195187) (lf 8707800032884510294036) (lf 11476787339)) (node (lf 7315234859) (lf 1080956279210246160) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644899552838074382) (lf 16643981356) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 105015977410608) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3277145) (lf 936846584397054000) (lf 1204243)) (node (lf 64325255864371) (lf 11274715160) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704818709) (lf 1080981565829988404) (lf 5704818709) (lf 5704818709)) (node (lf 8121147507) (lf 990899676537126980) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361547) (lf 107212047745040) (lf 9002920932959310135346) (lf 10537361547)) (node (lf 103916399648939) (lf 10469343260) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567303803656110108) (lf 9150548944137946316878) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 114852675792886373586534460) (lf 8707628889501600137224) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10000375941) (lf 3408145) (lf 8707854071681992327180) (lf 10000375941)) (node (lf 160535408967684) (lf 14362632278) (lf 160535408967684) (lf 160535408967684)) (node (lf 1459212463387459588) (lf 16912810108) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1621361843598311524) (lf 882786897200971796) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 86321394720901) (lf 3350935) (lf 936839987327270950) (lf 86321394720901)) (node (lf 26941189349415) (lf 6715398548333900709904) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513271052884099088) (lf 864786790262145070) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541484) (lf 134153237332016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944596496403) (lf 3309923) (lf 882808885621522480) (lf 15944596496403)) (node (lf 65424767508519) (lf 95661001654296) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 8855301948771138011194) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 1062958370959122502) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 136352529055768) (lf 8707800052675719594040) (lf 85835946946058649289785356)) (node (lf 35738222026781) (lf 100066027552796) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 860278797419986952) (lf 778319) (lf 778319)) (node (lf 9445872513900345000124) (lf 909801898499457032) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 909808493555744788) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 1117010368419266646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893165191) (lf 102258474123308) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 860280998456541222) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3227975) (lf 8707800042780114944038) (lf 11745222795)) (node (lf 26941189365777) (lf 8855256889685120040976) (lf 26941189365777) (lf 26941189365777)) (node (lf 102158438020456222141603906) (lf 136351119769646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 1098983324385181746) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558232961156) (lf 3441009) (lf 936857579513495600) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 864791188308672536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254360342678) (lf 7896134310629814681664) (lf 135254360342678) (lf 135254360342678)) (node (lf 140754200461496) (lf 115455701016658) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 121506840682637) (lf 11275624500) (lf 8707800054874742849596) (lf 121506840682637)) (node (lf 68723570810909) (lf 138548935098396) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 990866691188293640) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 747674510937079820) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138821) (lf 2105593) (lf 1062926485121531916) (lf 1138821)) (node (lf 1319055) (lf 138549404860460) (lf 936857581124190278) (lf 1319055)) (node (lf 1564859) (lf 927837192024866862) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 882782499154460684) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3309867) (lf 7305757411287486660628) (lf 1138699)) (node (lf 129205167022219) (lf 85771570872336) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410416439435) (lf 927847081589604396) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 891806191083634730) (lf 7584211047) (lf 7584211047))) (node (node (lf 82209907429036952849055752) (lf 3293521) (lf 8707709972986590625834) (lf 82209907429036952849055752)) (node (lf 11289668611578937106450) (lf 9150566924451595370512) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 7852433491) (lf 1116998268757737524) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576213) (lf 103361073111100) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2214797321) (lf 3473789) (lf 6936804531906789441586) (lf 2214797321)) (node (lf 136352328261814) (lf 1080977167783411736) (lf 136352328261814) (lf 136352328261814)) (node (lf 138003407855819) (lf 131956025983066) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084829) (lf 8707493781512778776584) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 846753702739410956) (lf 1409359877)) (node (lf 10805813393) (lf 12483584058) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231151776) (lf 927847087629516864) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 860278798225293332) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3424565) (lf 9003001981259928535060) (lf 13624500363)) (node (lf 4094042157) (lf 79168327221264) (lf 4094042157) (lf 4094042157)) (node (lf 131405666967751) (lf 981897974504865836) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084186217) (lf 111063492804656) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570453523) (lf 3391835) (lf 1062947375842476080) (lf 5570453523)) (node (lf 64324987412501) (lf 113260972589080) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 105565330604086) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 1062957277017636932) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 13087408144) (lf 1098976173398753330) (lf 14698111123)) (node (lf 138001394393259) (lf 1134992876326191132) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 9150666037728258162766) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180253) (lf 882780298319101960) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1006706695) (lf 3522833) (lf 747678905225494548) (lf 1006706695)) (node (lf 56628540203047) (lf 16107462768) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369674949) (lf 1135039058768003184) (lf 15369674949) (lf 15369674949)) (node (lf 8255283307) (lf 909808494965243924) (lf 8255283307) (lf 8255283307))) (node (node (lf 85771571798154) (lf 3473729) (lf 1098969576328527910) (lf 85771571798154)) (node (lf 61026049810471) (lf 7822203192758487072784) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948559) (lf 7084369475098456277038) (lf 16174948559) (lf 16174948559)) (node (lf 140753663525072) (lf 846774592856358962) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 46731190542357) (lf 3228009) (lf 990895278289027120) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 11677319192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 117660227125306) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077753) (lf 990902975072010314) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663780156267462668) (lf 89620667072540) (lf 9002956965054864048184) (lf 85837127663780156267462668)) (node (lf 68723570860085) (lf 9297996768450533867548) (lf 68723570860085) (lf 68723570860085)) (node (lf 14765654176) (lf 860285394489851912) (lf 14765654176) (lf 14765654176)) (node (lf 1056891) (lf 1062924286098735112) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 81370840170516) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 702640708586242064) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027382981) (lf 117653515960364) (lf 14027382981) (lf 14027382981)) (node (lf 68727060930605) (lf 860290894061338662) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 3162443) (lf 882798990016774186) (lf 13892968591)) (node (lf 62125695688721) (lf 7822284257551779889168) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020456222074355730) (lf 9298239972726016966702) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 891817741928415288) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 3539313) (lf 936859778536783920) (lf 3691192343)) (node (lf 35737953558581) (lf 12482723864) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167513) (lf 9298239982621621616704) (lf 5839167513) (lf 5839167513)) (node (lf 8389615707) (lf 120953259155548) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730829) (lf 131952670957680) (lf 9003002003250161090620) (lf 121508719730829)) (node (lf 106115557187741) (lf 8043744272225569259548) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 1062954524547579912) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 6936741460621285212172) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138823) (lf 2105537) (lf 8707664920497642422284) (lf 1138823)) (node (lf 1564827) (lf 13087653934) (lf 8707800062571324244042) (lf 1564827)) (node (lf 35738222010417) (lf 1135002774884286510) (lf 35738222010417) (lf 35738222010417)) (node (lf 958565) (lf 909804096918732812) (lf 958565) (lf 958565))) (node (node (lf 5033271307) (lf 3440943) (lf 9002857866071852417044) (lf 5033271307)) (node (lf 1053944578863022218) (lf 92368640770064) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1053955576127045770) (lf 1080969471201902636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 93465468461098) (lf 16175194347) (lf 16175194347))) (node (node (lf 114908697043081) (lf 3227987) (lf 936842187961401386) (lf 114908697043081)) (node (lf 133603213631667) (lf 85764859985944) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995624981) (lf 14362001460) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 891820491177246788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946378259) (lf 3383707) (lf 7748479285549995622450) (lf 1946378259)) (node (lf 1531963) (lf 864783497901375516) (lf 1531963) (lf 1531963)) (node (lf 1126020867820175514) (lf 138554572243056) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727329366077) (lf 7231790284410349322248) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 106501) (lf 3326217) (lf 8707745985290935238668) (lf 106501)) (node (lf 1319057) (lf 13087801408) (lf 1319057) (lf 1319057)) (node (lf 614467) (lf 1116998271979421760) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 105013292957716) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740152582155) (lf 3506487) (lf 765703199339659302) (lf 24740152582155)) (node (lf 59927477755949) (lf 927820693310373904) (lf 59927477755949) (lf 59927477755949)) (node (lf 936862535504150670) (lf 1117009263874179116) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 70926084153393) (lf 115455096930352) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161191059) (lf 3244381) (lf 891813885987192880) (lf 14161191059)) (node (lf 64325255864341) (lf 3490021400) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206611) (lf 117659958689846) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 909835982755938374) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 11275624472) (lf 9002857885863061717048) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 837755296490618908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 9298239993616737894484) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 1098953083654111240) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4764852231) (lf 3326229) (lf 6789167512429386874900) (lf 4764852231)) (node (lf 100617059377319) (lf 16913031292) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 864786790262095916) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 990896931314827284) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 3178821) (lf 6936804525309719674918) (lf 1140973575)) (node (lf 131403384971431) (lf 9297942718657935556624) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595473) (lf 8855274920576303972398) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986896947) (lf 891810589130145842) (lf 7986896947) (lf 7986896947))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 891820483057057840) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 100059182432280) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151175) (lf 9150666026733141884986) (lf 5839151175) (lf 5839151175)) (node (lf 113643749955258445950943288) (lf 1098989372571549770) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230805) (lf 10469531676) (lf 7674728343549600366652) (lf 121506572230805)) (node (lf 35738221977645) (lf 8855301932278463594524) (lf 35738221977645) (lf 35738221977645)) (node (lf 843877) (lf 846751503112175624) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 6567707499954620760076) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9739988966106397196292) (lf 3178789) (lf 7231925398996240449556) (lf 9739988966106397196292)) (node (lf 12349415560) (lf 79168327057424) (lf 12349415560) (lf 12349415560)) (node (lf 13960265924) (lf 12214255660) (lf 13960265924) (lf 13960265924)) (node (lf 13429788193594314407980) (lf 936853736994242598) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 26939175854093) (lf 3293515) (lf 1062942977795948586) (lf 26939175854093)) (node (lf 62126769446929) (lf 9298023783451228373008) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361361107) (lf 954863182198259764) (lf 133605361361107) (lf 133605361361107)) (node (lf 64329148440629) (lf 1098983324787834936) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5838659591) (lf 3309941) (lf 990906273405468720) (lf 5838659591)) (node (lf 66524816023607) (lf 1080969471201902616) (lf 66524816023607) (lf 66524816023607)) (node (lf 189121772027928) (lf 131955220676686) (lf 189121772027928) (lf 189121772027928)) (node (lf 8255135803) (lf 129749620686943) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414155484147122316) (lf 107214061027372) (lf 891820485338775620) (lf 8117414155484147122316)) (node (lf 105565801365660) (lf 11274715180) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990891) (lf 860268902083624972) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 8707628891700623392780) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 548869) (lf 8658034753) (lf 882782497342357516) (lf 548869)) (node (lf 221207) (lf 105557613084716) (lf 8707809066472044118084) (lf 221207)) (node (lf 138551351550108) (lf 116559507521580) (lf 138551351550108) (lf 138551351550108)) (node (lf 1597603) (lf 105012756086796) (lf 1597603) (lf 1597603))) (node (node (lf 92918464454791) (lf 3326245) (lf 7453313349478921994260) (lf 92918464454791)) (node (lf 10994520702001000833034) (lf 1080943082922508304) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1663051) (lf 864793387331960876) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 1098983323579875366) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26940249612301) (lf 3457359) (lf 9002839863767970807850) (lf 26940249612301)) (node (lf 11216124835161333661712) (lf 131951059927056) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8043744303020015894674) (lf 954865381221548084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582389332) (lf 909830485197799484) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 3449251) (lf 1098993765584617520) (lf 14429642887)) (node (lf 66524816023577) (lf 14630469656) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626072629275) (lf 131955623329876) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846315739) (lf 5460866824533992112136) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335435) (lf 3227907) (lf 8707691942095406694412) (lf 1335435)) (node (lf 1318945) (lf 116561319460916) (lf 9003074071839315427408) (lf 1318945)) (node (lf 96718788228421268288176160) (lf 131952670539828) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 134156258156740) (lf 990868890211549196) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 10403029131) (lf 3244337) (lf 9002902902068126203924) (lf 10403029131)) (node (lf 59926672416811) (lf 11275468816) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556239) (lf 14362001452) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943791) (lf 101159298072624) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233932) (lf 3178841) (lf 846774590507466800) (lf 936836693155233932)) (node (lf 8929061901273685835922) (lf 1080949679992307736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852499029) (lf 981901273039798324) (lf 7852499029) (lf 7852499029)) (node (lf 1135041812513980628) (lf 945863686705791044) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107127819) (lf 92369916657680) (lf 9002893911361545863218) (lf 6107127819)) (node (lf 94905178124558541550665770) (lf 85765396987932) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 9298113889528636407886) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 765686706665242632) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 8707773006888699510796) (lf 9463472261)) (node (lf 160532187676676) (lf 13826023502) (lf 160532187676676) (lf 160532187676676)) (node (lf 1728707) (lf 14631108698) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 828743701672427540) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9887652997285959254020) (lf 3506491) (lf 846767993437683750) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 1116971880478507024) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434513) (lf 1135039055815114796) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 129749620351024) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161436819) (lf 3514795) (lf 101162049536048) (lf 14161436819)) (node (lf 1499191) (lf 116553870049304) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 9150666024534118629430) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 108864469794886) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 116561319460888) (lf 9002893914660080746552) (lf 51129237020685)) (node (lf 1548349) (lf 1080949679992504348) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 630578720997998600) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104127525053) (lf 8707709954294892953608) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 846758097833033748) (lf 11208302727)) (node (lf 127005875364007) (lf 1117009268907638868) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 1116988373152940076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 1062930883168428052) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3342661) (lf 8707745999584586399782) (lf 9731956871)) (node (lf 1071961176664260750) (lf 1080943082922737680) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9150449847353957941294) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 105015306682418) (lf 16443662547) (lf 16443662547))) (node (node (lf 85771907383428) (lf 3285391) (lf 107759119401008) (lf 85771907383428)) (node (lf 135801968418983) (lf 131948911951896) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 131954281152576) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 1062963868517261392) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638229) (lf 1134996726765027356) (lf 9002902924058358759484) (lf 103914654638229)) (node (lf 68723839311901) (lf 119857237147676) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 936823495659749384) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 9002677717688710758412) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 548875) (lf 2105597) (lf 945832893065068556) (lf 548875)) (node (lf 86441664369572614215221262) (lf 116561319460908) (lf 1062957271447568452) (lf 86441664369572614215221262)) (node (lf 516151) (lf 138549740404780) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 828739303625916428) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520453) (lf 3326247) (lf 8707691946493453205524) (lf 11342520453)) (node (lf 102816082649227) (lf 6420169578360718196752) (lf 102816082649227) (lf 102816082649227)) (node (lf 12175328519691862294538) (lf 1116994970222805036) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554371817700) (lf 860290894329774122) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 82208726765350394861289480) (lf 3211601) (lf 7674692304856976687146) (lf 82208726765350394861289480)) (node (lf 63225610018867) (lf 9150539902853831098384) (lf 63225610018867) (lf 63225610018867)) (node (lf 1744981) (lf 954868679756480564) (lf 1744981) (lf 1744981)) (node (lf 112434676557187076642734132) (lf 990896933999181884) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 31337759285257) (lf 3375485) (lf 129749620686896) (lf 31337759285257)) (node (lf 136902151184553) (lf 954876376337989656) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003542139091) (lf 131955757547606) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 6936606350433440595976) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 7453331359479384997900) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 13087719478) (lf 9003074072938827055186) (lf 2214797329)) (node (lf 869299194305118368) (lf 1080963977402253366) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274567) (lf 1062926485121916940) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3326259) (lf 9002947938064399990804) (lf 13624270987)) (node (lf 33538124898317) (lf 1116985076229275664) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858300615) (lf 16912449580) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 107764957872176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3293529) (lf 945853783786012720) (lf 3422724115)) (node (lf 4094074931) (lf 100066832859160) (lf 4094074931) (lf 4094074931)) (node (lf 7852433429) (lf 1135039055815114804) (lf 7852433429) (lf 7852433429)) (node (lf 8121147479) (lf 107759119401023) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 864780748316999696) (lf 8117504239017405317170) (lf 12550643867)) (node (lf 103916399648923) (lf 954848888547016732) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788973043740) (lf 9298122896727891165262) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245805) (lf 801715503818473480) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221601413) (lf 3440913) (lf 1062926485121990668) (lf 13221601413)) (node (lf 1315106070263595012) (lf 14362894422) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1459221259480481796) (lf 1080980470076670036) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361844068098150) (lf 891817739512496148) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 702640716170477700) (lf 3375425) (lf 945847186716229670) (lf 702640716170477700)) (node (lf 26941189316623) (lf 6862972500923845558288) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513271052884099088) (lf 954858784151732270) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507124990160) (lf 134148203995184) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 29139004465171) (lf 3342691) (lf 891816085010481200) (lf 29139004465171)) (node (lf 30239992635415) (lf 819750793317302296) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 9298023806540972556346) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147509) (lf 1098987173548294214) (lf 8121147509) (lf 8121147509))) (node (node (lf 85837127537679366701088780) (lf 138549404860440) (lf 9002947957855609290808) (lf 85837127537679366701088780)) (node (lf 68723839311931) (lf 7084387479601361141788) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248788689) (lf 860280996443275272) (lf 17248788689) (lf 17248788689)) (node (lf 9445872513899808129212) (lf 8707773004689676255240) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 936830091722620948) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 1135026963804553306) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 105557411659820) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 105014500917286) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 3260743) (lf 9003074048749571244070) (lf 13892706443)) (node (lf 62125695688749) (lf 9150404794865009737744) (lf 62125695688749) (lf 62125695688749)) (node (lf 102157552558725185994768402) (lf 8855392014166615818286) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 1098976173398679602) (lf 16846315731) (lf 16846315731))) (node (node (lf 954848892909928580) (lf 3457393) (lf 108858631045168) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 12214255640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254360244374) (lf 8855392024062220468288) (lf 135254360244374) (lf 135254360244374)) (node (lf 2056315) (lf 1062964968028889170) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 105564391891008) (lf 9002947960054632546364) (lf 103914386137229)) (node (lf 68723570745373) (lf 7822347314543632957468) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 105012488110088) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 8707610877302113878028) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204357) (lf 17249018049) (lf 1098955282677366796) (lf 1204357)) (node (lf 1564833) (lf 138551552344108) (lf 8707800060372300988486) (lf 1564833)) (node (lf 1564855) (lf 963865989043896366) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 891817738975625228) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3375405) (lf 7674692292762348781588) (lf 1006739467)) (node (lf 837765199679471754) (lf 7822122127965194256400) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129207314768011) (lf 954868679756480556) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211023) (lf 936842187357421610) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3342673) (lf 9002857878166480322602) (lf 79724190736521)) (node (lf 11289920813158069854226) (lf 9150666003643397701648) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 5704933397) (lf 1135012667535654964) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028069) (lf 1062954528037240892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3825410057) (lf 3506557) (lf 828760194950823986) (lf 3825410057)) (node (lf 136351858475176) (lf 1117024657037197336) (lf 136351858475176) (lf 136351858475176)) (node (lf 1126020867820241098) (lf 136354072559706) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 70926889558125) (lf 9002641686692668473352) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 73733) (lf 3227913) (lf 8707709956493916209164) (lf 73733)) (node (lf 12953329821) (lf 1135009371618508858) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231119008) (lf 954868685393788992) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911047) (lf 747678908379611156) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 1062930883168501780) (lf 7453250302387237781643)) (node (lf 3288702989) (lf 819734300642869264) (lf 3288702989) (lf 3288702989)) (node (lf 131405532717255) (lf 1080977167783411756) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 114354578513968) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 3490139) (lf 1098976173398310960) (lf 10134659219)) (node (lf 4094107701) (lf 131952670539800) (lf 4094107701) (lf 4094107701)) (node (lf 64327135043605) (lf 8855301946572114755638) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 1062957271447494724) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 1080953530431176720) (lf 9003074055346641010738) (lf 12550627467)) (node (lf 138001394393243) (lf 95667980976156) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853149) (lf 9298276019115222040654) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180221) (lf 936823494652854280) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1543577607) (lf 3195157) (lf 6936723450620822208532) (lf 1543577607)) (node (lf 1324114369164197927) (lf 16107724912) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 14295801989) (lf 95661001654316) (lf 14295801989) (lf 14295801989)) (node (lf 7315742795) (lf 936830092729516052) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771370446980) (lf 3506497) (lf 6936777503711955402790) (lf 85771370446980)) (node (lf 91277957943850287122169870) (lf 7895990169053459496976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 7822239238048180518958) (lf 14027448465) (lf 14027448465)) (node (lf 1990771) (lf 882810542271004722) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 3260777) (lf 103361072824368) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 1080959575597105176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 136351925076026) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131065) (lf 111057654505546) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663781805736230924) (lf 837759151358033948) (lf 9003002001051137835064) (lf 85837127663781805736230924)) (node (lf 33539064438813) (lf 105563585773596) (lf 33539064438813) (lf 33539064438813)) (node (lf 17181671584) (lf 801715506838388744) (lf 17181671584) (lf 17181671584)) (node (lf 1056879) (lf 9003074032256896827400) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1122313) (lf 3473695) (lf 1062930883168043028) (lf 1122313)) (node (lf 12349415590) (lf 92368640606224) (lf 12349415590) (lf 12349415590)) (node (lf 13356277897) (lf 131948911951916) (lf 13356277897) (lf 13356277897)) (node (lf 13429788193594314408036) (lf 882810541465698342) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7600842263877932630150) (lf 3195211) (lf 891806189405732906) (lf 7600842263877932630150)) (node (lf 35737416605713) (lf 7896071233846752313360) (lf 35737416605713) (lf 35737416605713)) (node (lf 120410953392339) (lf 837769590141796404) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 105015709335608) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 3178869) (lf 1062960569982206000) (lf 5838675991)) (node (lf 31339772813337) (lf 1080966172666970136) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120885273) (lf 116562057658446) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 1062970465587028060) (lf 8389615675) (lf 8389615675))) (node (node (lf 6936696433977169445004) (lf 136350717468792) (lf 1062952873401057340) (lf 6936696433977169445004)) (node (lf 139101174472891) (lf 9150666010240467468316) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990887) (lf 1062924286098661384) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 7231889365801174908940) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 9002812825677532119052) (lf 1204359)) (node (lf 1237135) (lf 102265520603188) (lf 1062960569982451786) (lf 1237135)) (node (lf 70922862534705) (lf 100066832859188) (lf 70922862534705) (lf 70922862534705)) (node (lf 827461) (lf 936825694683004940) (lf 827461) (lf 827461))) (node (node (lf 2885902347) (lf 3457327) (lf 7748515297854340235284) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 783718703803252752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173196812426) (lf 1116998268757737516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 1062942977796333610) (lf 16175194343) (lf 16175194343))) (node (node (lf 114909770817677) (lf 3277139) (lf 8707800044979138199594) (lf 114909770817677)) (node (lf 837769598262853778) (lf 85765396856856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135158341) (lf 14630469684) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 891820484734795844) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3959660571) (lf 3441023) (lf 8707709977384637136946) (lf 3959660571)) (node (lf 33539064487979) (lf 11275567132) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126020317460381850) (lf 138555109113976) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727329235005) (lf 8707529810309797806088) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 9002893890470824935436) (lf 4630618117)) (node (lf 1581217) (lf 1080969474624847936) (lf 1581217) (lf 1581217)) (node (lf 680003) (lf 1135012670488936512) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 81370236190740) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 3522871) (lf 6936741474914936373286) (lf 15944059559941)) (node (lf 59926672416781) (lf 954842291477250064) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071971074416656526) (lf 1135023662652096556) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129454063665) (lf 120959097602096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 3277149) (lf 909828284765110320) (lf 12013723795)) (node (lf 4094074901) (lf 100059182366744) (lf 4094074901) (lf 4094074901)) (node (lf 121510330785941) (lf 131953610063926) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 936857580520210502) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 10939105304) (lf 7674728341350577111096) (lf 1286173)) (node (lf 9224227824150620029098) (lf 864776894657495068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353237) (lf 9298276037806919712880) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653501) (lf 7231925392399170682888) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 6936741465019331723284) (lf 4764917767)) (node (lf 96218610196615) (lf 963883580894396494) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736550504854511682) (lf 11677319212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 990873288258060308) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 3195205) (lf 7231970444888118886438) (lf 3154255887)) (node (lf 131403384971407) (lf 819734300642934800) (lf 131403384971407) (lf 131403384971407)) (node (lf 1974481) (lf 105564793733166) (lf 1974481) (lf 1974481)) (node (lf 8255332403) (lf 909832140035276850) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980840614172431630340) (lf 3195245) (lf 909834881834975280) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 102258474123288) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667603) (lf 113262583201856) (lf 7986667603) (lf 7986667603)) (node (lf 136905775554745) (lf 1098989367538212938) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386186381) (lf 13087506460) (lf 882808888037507132) (lf 103914386186381)) (node (lf 35738221977629) (lf 9298023790048298139676) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 882810539452432392) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 6789068428839538032652) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1188959098322862084) (lf 3195173) (lf 7674647256766074994708) (lf 1188959098322862084)) (node (lf 1400875) (lf 819734300642705424) (lf 1400875) (lf 1400875)) (node (lf 114362498449544) (lf 927841584031383596) (lf 114362498449544) (lf 114362498449544)) (node (lf 13429788191944845590572) (lf 945860936248999974) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 26939175854089) (lf 3342667) (lf 6936777505910978658346) (lf 26939175854089)) (node (lf 11215908654132681342992) (lf 113259361976336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410819158163) (lf 963870381587218484) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 882810542942093372) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838921751) (lf 3342709) (lf 114356189265968) (lf 5838921751)) (node (lf 66524279136281) (lf 1116998268757737496) (lf 66524279136281) (lf 66524279136281)) (node (lf 1549304248285167640) (lf 136353267253326) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599027) (lf 134153237332072) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615890572) (lf 10939170860) (lf 8707755023276515573828) (lf 8117414157133615890572)) (node (lf 138551351550138) (lf 100066832859180) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925315) (lf 666609717040283660) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 9002776796880513089548) (lf 8658067577) (lf 8658067577)))))))
set_option maxRecDepth 524288 in
private def p37832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111c284537b883203a4948486f8a4648123bec8db10dd06a60d4877d09d21622976c785077d073e97681ce98531a7c34e8608930b261c4c24b2f98522cc41be8b2e98530e1c1bf8c28a6f3019c0248092a6ef429428b9208a6eb42d4906852124594dce3f487ef0f9114263798508a6d34da459c53718e8a11bc2b7536f8e8a15ba284c1470a114db62408485095e11ca9b5c5f9004609ba1e0c41507814da661e837b18614d9e09e850aa6cb4d7c9b05363803e024a9b0c06704dd4d7e31e86390ff54d7617a8ce6a6b7111c09e8508a6b31e141e05357888e14229aac62f00b61934040935392b220ee4a2883aa6a3037c16c43c3882a0f0a9a7c4150f0a0f0a9a6c66d016a0a729a5c7ff0e021e9a174c41905d14d262098237085d0ac615893471fea0a9c81b5347857a0a8c7fe42b19fe240141589014a68b1844326534381360a1a9a0c2e5267f1aac35386088aff15742bf444d8872113299ec09b05194cee26f88190bb534562428481096a11ca448c2b3112110de40e84369a0718442284cf9a0ca06447d84b5d96da2d745b48cf9070e340a5b4c37b06fe34525aecb6d16d22d741be8b60a6731fbc3f3876aa66f105437286e9078923f621e865b11fa4cd6051828ca6671c8c373855088a7185c22948918c2e196421c809b007e0a34448845291cb2514472485b928a216a998c6210f861c82997c8e710bb233442e47918bea17dc3c8532d8bda17bc3c84d398c7e34e2995c15903a14ca6209881d047e10ca993c8110f9d4c9640e823f08694c8e34c841105ea037c16b53219322264c4b5531f81d2049a98ec3fb2637204421a53198d3219d4361531790061092966c615006e4b3298ad27910f94c4e3c0880b0ff54bd611e92f4a623207498848ab81460a2a095c98b11550496095821502494c4611f85da824703ac091530f8c3a1864909530d8c121c44343530b828e14321abc40f06ad4c2641a88dea60f00e42275305888601b407a8472a6070d6c69c53018156126a97fc1b1035a126a97ec691005e06ac11252fb919e226e4ce889a90cf264c43352f98d8a4a0e94189008f031e043bf8608a5ef08ec97ac0e90251036633286ae81ab035400a80d884db090413652f38156127269cc2411a714bc62098817071610da977c413086d4bb61048110a50b03d494252eb8156127a974c78709fa166a973c04d251200ba972c77d03520ea2971c4150f1a1a743fd52e18b82175a96fc4150f1e1fea96ec7190f994b6e3798147064507fe074823b024107f60fe821103fd4b6619a8537025e058296bc61304994b5631a806108c94b4e12592d180fe4b3e43f8835931a20d2966c3410586093a965c04d02cd4b2609d92c4a58f08f440e84e10bb54b1602681ef02cd1db63c287fa8ed31db43f48768a58703e406952c192c2220295fc79b0cfd4af641088dca57707d406c52b98f8e1a3295bc2a104954ad63cd85350e194ace01e82c5049d4ac632b867aa55f033c0ec81e504494ab61d98224a55723844b0c98112c14aa60f5811b019d4a960ef822491234a9444852a78e9206241b648f591ea4a964c588dca54723d44c5887ca54307c40b4529f8c36010c29b8452a53b1bc43c78324a53718741a1824ea5331d240c4856ca52f058494ac88310b3259c42c483f91ea262c41f5293842a084c17487f506dd4a4635182e882e31e0c2cd416b82e2005c0b5528f85720adc7ca482d8152033a340c445105919f634085df0cf91b5694481668d9f1b3c3f586d4905b19b405a849c904b183c41a883b104a20b44bc89590e161794326528d8f1a0efa945c5e30c954a2609c813704494a1e3e1868ca4f71934444d27b11114a1635684bea4a3106417347d38d5a130a3e8c7d10fce1f4a456c071005d223e1229250800f001c00188ac906320c444748f1928a23c2935d26b11214a0e4ce896891d3262c47a4821904223a2940c00124ff18c412c527d91d249ee4c58950a4cf110493352799316224293bc8eb11ed49d6001891f8cb20a2a414c829123d49ce003800124e318bc2314953904a254a937c64d0bca1c1a475c82511d549b63a99016915b195c246488b9116263445648fd891a225647e8894a4d7262c4ae5269931a222a933c6250a9a116a171c41905c523f641688fc9127222c4c68892a4cb262c44452638c621932428c97110a11a460c18187005d1a3634885ed0d1949860c28181005d10d62098434a4bf06c42cd4d3980e609ba5bfc3f5046e10d2213c40b084d2dce09d83228e53030408747238e5217bc3914b6d96e62dfc1c2837916d92dfe5b98d3906ee2dfa5b9c38306ea0e045b9525da4b63fc416290fca4b70ae415b82a11ff9496612082db052d495e16282b9202d352e1e88d4aa4ab144429291c0a4a71afc35d91d8a4a304ec3748322a49f06b40d8849ea49b0d6c1ca5247848217dc18e8270a487491c9269242a03340641999038a49b0cec19491a0a48f0cdc9235245866e4912925c7ed0fce06bc1e052498666449a921d243248f0d041979198a48b0d048a55243a32a0ccc8de5241a4821aec35b9156a483456435f91f6a367490489a86bf2365490635d86b7226548fe035806f044948f617982fd15b548ee027845aa47301340b752378a2614948585235887214b422642c7806e010401e8f86857b0b1c15e82b11fe1) (ReplayFast.packedGroup 6 0x503617182e90d4e0a72a05c88711cd502640793bca80f49841b7540581c612aaa01c4c50ba51cd63c7859e833b06740e846958256252418b87350d2a252a9e4c697279150067fc82a120194ffe02680d0a7fb109c9e98110a7f7137c9884933926621929fcc1bb0b394fde433887293331df44cc53f5898a1b3a9f9c2c51ff121ae0e9886b02214fc62358608a7df019c13650bd855a42f29f6c4df10324eea9f5d3d3084d4fa611c85c30bb14f9e11c85daa7cb06c42ce53e38d2e12a29f0c1a10b4e162e3ba858aa76b4b0433f4b698eee2da434c828112d2226c46093b505ad4f7e0dd878f0b394f7623484bca7b705540e853d988d213049ebc7f50add4f564048426a7a7214c46b53d181d249429e7c5c3276d4f360e39074a79703a49d853c981c212a29e3c96f0d894f1602393c38156035a9e0c7830b3925d646c8974a77f08f42eb53bd89c24eee11e85daa773218c46b53b78472175a9dac20907554ece3479398a7631a8c92853af8d5a494216cc69b05b121ae428886aa75b20a447153a592324e929c3c7750b114dde2098436a6db113c472887891234524878913b1122400a9b4c06300ca08929b2c20f129d4d4608886c310aa25d29a3c6a109814d0600e8092a633186c9ca531788d215ba986c0e102254c1e33a80c120294b7627186cea5b31a8c17252d3828e1bcc19252bf92f61eb295bc7a70c2a1ea295ac419270d4abe02692aea55311149b6529b8c424c32937c60f24dd0b9e12082e6a52710649a0527184824d9291ac03725a5340e9be937685770aec9a34b6990024c62597c6152569269630a92be8e5308ac39441a98b9206a24d1c0391a0523f605188fc88b7111422d49a188224d424cfc37716d1267659793689327102c98b44538872114a4c8c439260d22ae32d88aa931b085c949498b887649c24c3c0412535260602392a892e3010c96c49478e761d8a4a2c80b25b924de30992b68853102c21442d788220b5a248c43d0921117e21d845e88cb10ec2324359881e0d6216cc41105b1123621e848c86ab103c1aa4353881e0d4a1d3c40d074d109620584248847102c211442188161082227c439089d236e0219234889710e422544f1887e13c2230c43b08c1118e21d846288cf10ec23344ed887e13b227ac43f09e913be21f84ee8b1717242c544a98b9a12a243ac8db10e9236646d88d89193236c46448bf91b622fa451c8db1145215646d8854841f251c107486d928e21b2484c947121123364a3893690a7251c4294863928e218a008c8cd002122a646688a8910f23344434849919a212241ec8cd107922be46688ae905725144154941928a2502497c945125d24564a28914908f25144234921928a24824b7c97112dd241e4b88906913f25c444f489992e2226245ac987116925ee4c98990926b264c49a492593262492461c993118522ce4c988b2929726744a5482f933a20ba499c99d126524064ce89009183267446048b7933a22da4b3c96712f524fe4b3893e925b259c49648cb92ce232a49ec981127924464c0891091f3260447c48a79302229a421c981108524a64c68928921f263448748a5931a22924a4c98b1291207e4c5881e9233262c48c47e593421f924cdc9a50fc9253e4d187e4929b267c3f2494b93361f922f4c94b0bd125264a485e890f7253c2f44879929a17a2107c879041d21de43b820e90eb21ec107487190ea083a417c871041d00464178010905720ac0084827904e0042411c8230021207e40f8010a75701442a49384874b10341d243a9881a0ea21d5c40d075516262e48588895b173425644ab8b9a12aa245c43d0915123e21e848e891310f424444f3887e13ca91bc52d246d4e3e220938ea5db10549764437847e10da9b0c24126c148ee220923aa6b310549ac5367888e4d9a981c63f26054cd632d9334a63f08ec98f52ff888a4bfa980c44526014c2e379930aa5d71114975529f88724a7a959c61925654b8611c92e0a53b091494e52e5881a4b92979c44525e54b5621d92d4a5231064948528d882a4a32172c41905c90a5e12182968537090c14d429984860a629c2c44108b5128622284a08937111424d4499888a12625b9c24516e50dae20b836a86df105c1b74371882e0dc2282c4470a090f1620a83c4877f10541df43bd882a0ef2137c24104dd09ae120826a84e30904138429d84860a7292cc0ad24b10c7e122831e86470914191450d888e1432283c4470a0d09a6120826886d3105c1b4436d882e0db25bfc41516fd0c9e1228326864309141904325848a0c9214fc243053d11ce2218472893b111424e449f888a127a285c4470a1510c620984308867104c219442f882610ba927c445249d4dae2219384a69b090c9a646078c0e4daa98ec23726394b6e12292daa54f105c953526780a2499a9d4c12900d609b29d3c04701254e964bb870a90c3261c43042e784d209bc31c82e6a74734e424053a1827a05ba9cfc2e301e203a4049487390e6083a9cec04308a14e6e2fb87209177261c45d53998d461b329cbc1af03ed4e56385939388a223944be5391846e10d29c7c62308b54e3634186850c114e2e0dc8170a713019c0398480a70f1fec1708224a70b01cc31f8472a70703c4076802e88a310e422853818b7e175a9bfd07322aa0714808537d8a2a14bc295909e8a13)) (q (ReplayFast.packedGroup 6 0x342e1e68d0a9ce3026c0634e6d8a9638d60f8816a9c0300940b64bc99ce639c45e48331065e0ccc71a8e751d0e3a1473f8e810c2639ec0f78e01007a092c73695019086220273dc415082654140b54e6d882a10640df81ef1c02031c04a809b013a39b473d866d053d3a167398e7117920ccc743832f1cea0cc471a841508260ff41ff81ef0f86548273fce7f1cef105c209839497933a043098bc91cee011496b8e7d910a23942274e7983e248e2737c7c10e45373637387c10e4d2f267408e7f2a021fe420b841908262f247428e791b9a02441ca8e6f29de1ae46898cd105e22b9a73ccbc91d0a3a043098e7f082e104c01b92d710fe254ca9a864d0ca218bc35b8e7d1cf12f265e4950104f25446311951897933a043098e7f082e104c287953d1c6a544402092d7110a21fc42d895302be0e543a6864d0c5e064473c84771b992ef65df8bbd079e2f22a9ece810fda1fdc2a68e870ec61d4c691553b81520a5aa9cc313129154ce43f89531102258430982b90d7254caa9bc15f252a4b5aa9ac74d072954ce33d85e30c9154c6317952f80b61192a96c04102be54ae94a824caa5318bc9a255278dc204d427855138092541e2a29503827a05b273fc2772a0139ce20a841708260c8496d948d0dd239fc71a8e870a460d0c020861d049a220c4b395130e9a0e545ae8e72aa03540c73895012a0d5496127870b2a47259c4415503882e104ca819506aa433a141628e00aa0f105ca838c1eaa3f1e4c0df8400aa3b54241c95507882e104c1c89506aa371894a8cc04b2709545e36d870aaa2b1f0c1ff5513882a105c19086d70dd21c2c7435511882a105c096812f063e39c2a87c6e726cd541ea8384131ce65436596837b1841542e20b8413072154263f687f70ec5541ea808e71082e104ca81c3292a05541638c84009cfb11d473e5503872239caa80c415082e0c84a4686e91c6a0d0c74354ff882e1064a7ec06704d1524e34c9492a68f13749a354fb87c2264aa7cc8b7119d53de404823305fa4ff2a7ac8d9133553ce022844b2816092aa78c24304820b92a77c8130d991bb637886eca9db010412354eb8e2a1c7499f54e98fd215baa73c7eb0bb553962ed94e3842a12faa70c6630d0d50ce0719432915b08940a088aca9bf06ec3c7859aa9bb202c38c8766a9b720543b354d981ca039c01754d78b82535640a93b6a7a74f4c2145475847e51d2a69c23b299f0e3ca6754d185d250343f58b7ea99f205c97752e78152090c97354cd8152035aa65c73106fe1d72a64c37f02ea1cc41ac54c7858a0ae480954c5858a0ae480154c3856e409aa60d18f056e413aa5fc53d0b3d4766a5f91d90eae48caa5fc7530eb6476aa5ec8bb06a552ee33a87ac8ae306242b84141828a050411254b989ee15a2a5bc013003a035aa59c231296552d611c85c10ba952ce1f0880307021092a58c415035e0892a57c1af078550f63f386d2a48f491ca1e54ad8d5a03d426054aba00a0aac879547f82fe51faa33c0a9112d2266a33844e912f198c14d47d7853602b4054812685930a041e582c9112e226444d88d505ae1f5c21354a9835e4d62a53c54d0e4952963748724a65706842d2932aa873252ca1c426581e2099417454a3a8760442a50c047019d523e27b856c90e3067c206822b291e073407e810310e221840cc548f90d22194430882f01fe0662983d48f036a0c7a0d5d3071b3606ac6b4549f86b609e2a4ec05904b552063569480a9370b8c10f8370a91f4b6ca478320835706aca4cc3f52649355e40e85d6886f19ac14e41ab88261e4c6918d572932168421b868d195a0bec33a949b1a820c2c89a831f002e00940d5813b01a607e2a4dc389189552663c98d230d1a32b417d8675231617043918d890e0a464a983d3071611525e0a9822903a14c1e6cd879301aa1a3498382fb195952563ba87a8a60f2fac9838caca9270bd4361549186663ef2a47c6f10b35523609d831ea91706242b7548985f63032a43c2e904be09941cb5485a7060ba2a41c447088a1662a40c0f505d151fe39b8356a8fb4a149a6819c837306e42ce547b803e059aa3cc801045619d40609350a8ef21d44855475903a1762a39c7e70fd6167410d84bea8e326640e9546f90da231aa36c04d105951ae4cc87a6a8d306842c453af92a617a20cec0f5275d053e0a7819ca8cf1934a32c95311bd518e11c933aa8c3013c9c75431882a50c2a2fc04926d200baa2ed3690125516e10d8128a8b304ec0b6545781224bd2a2ac23d101e176aa29c5ed0bfa1c929fcc29b052e19b49fc545188d211f2a27c5ed25d5513621381d3289721b446b54498d46511e40686d2a88b502c2285443858646029f4c80f27d1510610a85daa79f203c9e752fd819a4bf2a0fc19f283d06b60d581ad005d50fe0d98224a83f0f6ca0f531b84764c6aa1ec365064550ee4288876a87325a436154298356058c0fd48a38d32037c485890110aa228c4b4932328520442a1bc84912c950d63a087faa8671a6c25454318f120f04376c6ed0ff550be11b942d903610d2a15c69b05ad50a615986c2a84f1934a12c95310fd508e3c683c2a8430f9c4018426a83f1ddc1d5541d8cc60a627fcc2b71ff1506e4019416a833206c3695417884e1ea4a0ac97b11a1504e484894ea823207411c85d903ea4c7aa07c9531081) (q (ReplayFast.packedGroup 6 0x21fc4a9864b0d723a9274dc2ad049537560228415082e1064138801d00ce375474d824b055a55ba768c415082e106475ac321063e17dc00f82709c2f105420b8e169c9f105420b8f391ce63b5a70bcedb1ce63d3a6e8c415082e3dfc7398ee6861f0c3c6e88f309bc702a414f4dd1808a3dec76182b91a61267e04d80c2861f267c6f1830f1bbe3cd4a7f82731d5e3bcc15c86b906523724124430faac201141878df51e9653fc1398efb06524b5c43f89531b9f1d6ca94430f861e373c0228de31c9e37426e7cde9008a385c6e782ad1a61385e02284170832019c13885f51c2e34c673e824a861f011421c8de3090e195c7278d31061e4db26f1d561082e1064314862f04e2019c6f14e4f8fe610543fc84170832385c2fa866f04e2007414b4d31808a0c4673e824e861f105420b8311061e34c270bc41508320ae415682991d11267eab084150826267c78e8f4b008a113c473888725ae092c198832f058a393c7818e7b1c2d3a6e44288e51321267e317805b006e3a6c79a899f082a104c96b824b06620cbc7258eff07fa0b140f78e129d372644722c0370c5e016c20b841311ce237c41e888712a601fc96b824b0c96193419482fb0e9a0e547544def85f64d426f4c415083219b405a829e9ba3092c43f8eb512a61ae43254d419322105c20988e711be20f4443895301024b5c32683850e9a0e5477e499f90fa221443f88211076254c23280810aee19320cacbc92ac2105420b8419032a17ac30585ed0bde1894311827100a6007400f8067053e0c9c6e88455133e3d3c7bf8eed1f063a8421d862f006e1964156824b10fa20844a484650dc2156c9ab8f70933f105420b832708320a7c4cf8edb1dce3a2c775843b0c5e00dc32c82ad049621f4410894908ca1b64ab1499f882a105c19382210fda1fdc2b7876326ae37a46a0899f0a2a3d026a0c7531a8137a636d8f471ed600dc199855d0a2a04d4126956509e1376601b833325ad37466fc8df51bc637bc6e78dd50cb210ec31787530db64ebc3264dc9a84a192a6a0c62f0c9a256c4438417082600dc9aa92d7032e0ccc768499f9e8e3b6c7a780370db60ccc3a9870b2a464b5a0cacbc9032a267c3fb9561044215bc20b8419270a004c00b8051009609c46e48de30bee4d5c6f4855d0a2e360a4cfcbc9082e10646ec82710c5217dc0ca87ed042e35046aa899e9a831fb410b8d411aab11ec2ed4d418fee558420a87ed082e37bc2418d55000237443098d410c9a1d8c4ad92670642221c6e48dd506624b5a6ecc1951792014c033899f1aab55846f18def0c5e120c3fb87ed1ba2184c3268d4112a21d8c41085411bb211924cfc1951792267c1b98def2ac2378c3fb82210ade1d4c6fc8d550a822e146ecc55d1bd135563fb8bc92ac208842b784130aee358c11895849a8310642098d6919da13841788b08933f37bc3f684170fee104c3b58dd90eb6267a123c613067255fa0cacbc9048e06524cfcb8b133e3502123c7ed042e091c9d585d6848f558401b82472a8235540c88e45032255043f687f71e8e3d0428b95690dd21d8c7a7875317153916aa08415082e15747b58e732af5355672c855d1c9d091e01b95611aaa016c20b84190826091c730862f0c263a6c2bb81970aea19347228959107601fc1ca957d1c7a33a41788d609d3755dc9aa85731705091e02d843b082a105c20c841303222de45ba8b5516de020441a887f2b0e3b9c198812f048e208c1408095052e3a6aac4c0172709561e20b84130c264b5c9aa838306161d34768c3951da135567278edb03220cc45b14d3d903e21f412641958fee2f24ab082210ade2e1420a8417083234f40ca81971aaa4e14009801704e217dc1934d558fee2f24ab082210ade2e1420a87ed082e56146c887630e260c8269ec4170fee2f24ab082210ade34f420a8d55170a06540c881972b124e140289586ab131fdc5e49561044215bc5c284171a7a10546aa87ed2b0a36443b192672b0f34741858e40ab0b105c3fb8bc92ac208842b78d3d0826358c3f68217100e532445b88cf27024b842128d9307ce2f92ab3c415082e39ca19ac60f066a559aabec05b0a1e10543f684170fee1d343b187130a820c84abe8e611cb23904317855d026a1b8423284f12b0720a447755818c2655fea1392d6aafb00d402d8191010220e4496857f1ed654dc771557b80b6020441988210c5e55d4232855d1ee155e6967824aaaef016c317808110662084232855d1cb2150473495758c1e1d4c9aa5535849621fc4a995350c9955ce2e680e3041d55c64758822aadf0a5c745556d85323a2aab5c191010155a620a8417032254dc1908edaaa6f04bc1989536aacf1b6caa2556592422212ab1c55b26ae3b8aab0c4170832557e31f807304e13bde77b875b0eae3dfa77bcef70ea63bf2aaec5f52ab7007413855598cc24baaaabc01d01a1555643e8885110223a44238961091a030c263867aaaa7512c0e85551813a221442380c6aa9f12bc340554da88a093aaa5c62f08bd55262c692eaaa8f027406344038f8e07d420155458ea614bc38555438c4a151c91d5541882a105ca9fc1470de60c9aa9ec6610d0d54863c98686aa0b16342e34e87882a1064a9d4e85993e0dec6424e81882a1064a0e4e7f8c1a1ae433d4e7b83de0ff273acd1305e23342739c6e90641) (ReplayFast.packedGroup 6 0x53ca279c415082607d41f9c7c508010fc637084f28387393c0e18ed31dfe3924022861f0662093444288e508a214b472442d58f8218843934285832a105420b841919fa341c66783130509070e7278217043a070c70481f7065e0a3416a4255832a105420c825504a621ec40f8653012a0a7a16ac415082631b463783cd174d0a3615482c31c063a0471641c39c9e26247258e4f1dae0cbc0ca84150832070c748839f2aee332a0e1c12f00820cbc6f4956f1bc63c8479a86530bda17f421e8619049a21f4443812b051a1e4c0e1428d832a10643938f390db61e7443d831704aa334a0e1c041065e370430c82c3049a21f4441888124f204ac465896103863a446f186531d5e19e4144c6b91e61070e097819508120e7c32c8289051a0c641f883f3062a19e416a82d3013e1b7436f880903860d3c9b24dcd8c422d7e330868e931310544c48dcd1c820cbc683839f16bd373630f8045082a104c19f8d071a1e0f2caa64989931214b47204989931214b45af4dc3879e31ba67bc6211b992d7e7438e3893130cbc30f8045032a105420c82a9073e093c665887d110621fc16688cb12a638f41cf8415082e33dc0ca841919960d3c1a482d3059a094c21c812f103e027c7548415082e33dc0ca8419199609542098d0508120e545af874d046205541f988030852235c3268dc3041d236646c8988aaff4d144ac88e5089522be18c88af10f50b3e0ca8409059e0b449b2557d900e10a2693c5851a4d55060958316a55717b42fe871e9f07095c2f283169bbf216c6ef4e59a4ca0962727c3091cb2187c30e8e4e9eff005c01280d29ee3196433d4f6b803a034a7aec0171d9b00940684e9988a24aac33d4e61808a0ce46ea4e599d9a3a6472c8e61008a5504ab38f6b1efe0d0c7b84ecd9d3255041848f271c9601047ae8ecd1ee3093436c8523026221f444288831232216c4b384f102be15dc3854f5d8686393a789c57709e13b361848e4e9d33105420b948c850b095414289489bc7105420c8de29cb3105420b948d2afa550474c8e590a26011420a841708320c7c19080250bfa0a7c71c845111ce221c49b8e3c9d43511496b4e99aafa011475092d7110a23947898415082e3a647398e309d33011496b888511ca3b3474c8415082e1064054829f0bfa0c8274cd5411d3214842284ecd808a4b5caa08415082e3b347398f709d9b06543188415082e04c429083210dae1ba47ae4ea1aafa01140ca86312a82105420b841906860c7c190812d004a1b5c2fe86e9053e38c47508f710a423d7449b8ecc9ebb10e443e8919129213cc32c865b0b063e0caac8f5caafb0c2420a84172afa523472783431c9555f6aa08f27087e384c0ca86310612105420b8419063e52341908e4f025a009472586d70bfa0104291829f25ae3a4443e8919129213cc32c865b0b063cd4aac8f20aaf73a44abbc2cd1d5d55be20a84190cc6378aab6c2c50495269632c89a4aad316142475565a58219ea9b6c05b26d9558e317955d8d6e192aa8ec62f275d543603f93530c954ebe35f864aa6db12942314ddf8326057a003c4a5000e49dc9394dc59b8a00e40198e129b8b377c01f8dc499cb0bb417b8ce49c37380c6f48e1aa59f18bc3254b5385ea0bf45a94f7ba59e53b27a7c54d02d93d2e37386089e8f07bc06b4f1d8e9a1c2a789c53708a13c3e19d824c9e1700e4228930900fd3c0e30d833b1dfb01146ea487991e221e277dc74d26893bde1bf838718f53bc62fa868e9dcf105420b84191dcb0a64aae8296861f20ec76d4195832a0c3c5e4c6130c3e3cc2187c195061e2f22771cbfb05e2300a73bc5f50d0d19264a986489bf3188438f85fd0d0d338617e82f519c1350633092f2983f18843e0871e883b543460f430f861e350420e87ed0fee37e43b18e769db7016c0404df98fda1fdc3b28ef71a4510761878d411ba255842098f1d1e623b6c3e18eff1dc6377c6fc8eaf1de60ad420e8c6e9dc718bc20b8413006e093443f89530c9a1d345ae83951de53b6e79895611e3a18847718ddf006e3b6a771c7ed082e1fdc20c80671bf209c42fb876b0e413b6e3178621049a21fc4a9864b0c9a1ac43a68e7d8d0e385e2fe87209a8310542098ed11a823b5c7a0832f1e72545477f4ddb8dce04f42a293569a8310542098edb1c2e0cbc1948d410c4239f41ff8dda9c8b004c00f816c9bb70114ab08f131e063bc46fc8ddb1c8a114428785130e4e1b9c7854e7d808a55843e187c11e263c0c7788f0f0a4a11447228ddb1bf309cca7f4d41808a55847a78f7f1dfa18bc73e82731bf2016c6a04e179da255847768e171dce3b940228ee304953b9620a84131d023a2c15495151da53b8e310888510fe23944a984512a52143c3a687250e461b9c3e08ee30a323b9276dc0451da255841998edb1dce3a9477d888510fe23944a984510e0654a277dc9371d023a2a73ec41708265472187c30f1cfa3b447a08efb06663b9a77dced12ac20ccc0228edb1dd63bec12582b91d493d061998ed69cfb0c3cab08dd11e3a3cc479a862f1cfa377c01b8f41049939f6ab08f1d0c5e53fc1398eaf1de60ae435c8755049250943244dd5a88a09326e8c0451cfa0932187c30f1baa37427a0c87f12a6192c35c8eae9bab558420a84191c2e393c7688eeb008a37542fa8efb04960ab4ab64efb8c5e)))) (q (q (ReplayFast.packedGroup 6 0x1d4c38355af90424b52457c1350dc222baad6d465268956ae3cd87069b7b1c0c6de55a9804a05baad3c02502cd569602c9234ab47372412555a18276059aacfc03d0c260adc1255427a84e092aacec4a52add566e32488deab3301249b1816cab2f18c402c8258ab2b184c12555938cc60a72ac8c6e90a960b52ac7d43b022556363e28726a8ef51dc254558ba6d61202ac4c051271d561e2c283f0ab0b1ba4abdc13b064955de1ad888e859f187c167488b8dd2222aab7c0610c6a118a413c82711f21232ab4c5ef2b113bc62f58ef0aaab188c9d549a585662692aa2c7930e4154ae05a866d094154863748324a6db0bf49b6551fa82a1e92a8ac3ad07fd53b61d683fca89b10d41ca542b81c650aaa22d32f02b9505e2be93c79252237a9b6c8090d2e08cc263936d0851210e4218826a6db4f1c46a530b8152198c34683f7053949a6a0a87a69f2300cc08182b71f0755e40424f59868e0e5a795c96712ad3c76223930a9e270d0c1264ef38cc21262775c78f03760f0a76fc5dd08a13b4e4018775282d3a6632b86171d313a6e12082769d17204c3b5476d901a1db2732d4650c9539763088e538eb61932724c60f2a89248642d89211e26057a720c06104b138f635895209c730274ab44e25858a261a710c8c30751378e04e86572aa921663318de2908b21644224e1b875a0d6c18f4e1190261d8c701c7f50d9537f6ac184ec9bd30d6c1e0424f86820b041274de3875a0a726efc7c71a65375699d868c9b9b1d4c2bd4dc18b0a3612699c6630d1d349e331868a99fb198424e4cd3853617d41364ccf8cda127a640c60d2ac62f26a12824a965f0274061481f8132207a50cc1b10b3d222e1d6832490cb4a64191448d813a195c24647978c5e016c23146df8c5e4db236ec65905664cf234ac35b04dd15c63c287ca881318c4a4e44038c5e19321f9c31104950e8e1ad832286a31d242b8431988e601a424242cf808a093a146c03d006e3e42142c02501ad0a0e30f80450fe608747048283065e38441468e250a4a0a1471085452a1e16742438e1b288a187c02288cb04960ab471642858a4a187c0228285059e0fc4189d3ad08a10b3e1978e11119638b430f80450b0a3a6c70d42858a4a5112141c283050a38441468e25059e386c2928c80862349a443f42cf9c4a1fcc10e84870b3a543c71085191a4d0a3620a841303e60fca142c61f008a0a3418842578b1a4d9a12ac0450899070e72781c304aa095c1428283065e0cc472442858c3e01142878e411da60cfc6ea425784aa070c7278257050a0c6414142858c3e0114287841508260a1474382832a2a0b3a142c50f1c1237f4706812f066209346ef888484af095430f80450386143c72783131c1237f40978331050a38c4a958256850b1b6c198812f05090c4e12a81c31c9e0c4c4658559082a104c20143198dba39041a18eec86273a1c2878283059f0b3c73283311dd50b3e30f804508a2239c44382cf1c720ab443d42cf86621b7c74542838c3e01142878dd484af143c20a8417082605840df831884ab070c2878e4f032a105420b84131dae384c7258041066204bc12a8349069e0d4477982571d0e3a4414183131e6a0ab4127888510b605840df82cf1e720c66200871907290b3e0208e4f1dae04bc1988e131d0e3a44156824f110a216c0b0815f04522204453888312ce21f40958659078e37040ca84090832104c36d83190e1a2cbc1d083a30f2e334c0e98eaf059e2864432869506010c4e097833111963ce436d828485071054209861d0c323ce4a8a8f3484af3b5c0ca8e4b04aa0d24779833100823bfc12b824d0c323cd4ab78e91055253b212bceff1dae392c09783310082143c20b841310fa2214441887f1232216c4b3895302c2057c0e48f2b04ae3ce41ca861d0db63c7212bc12f0a1e065429e8f270dc213c42bb8bc924c63cc212ac041066204bc0ca831304ad070e0e18255050513ce30e86db049a0c5c095887c84af13cc43e824d0bc2177418b888b04ad13ce932812b1f050c4e743957a8507384c7278ed71c960cc420c8283199e3a1c748957703290a16020861d1a660932141ce4b0a5e14a479c84f31e5509560e18e4f050a37f42968e4f1c120a0c701812f0662187c0228439082a105c20c8cfd1a0e333c189824d10fa221c12a4283825e0cc429682829a7b508441788ce8507065420a8417083233f46838283199d0a161428525050a14b472e84f30a5639a266bc22d28990a1674382851c723a1c745833119ad34ce20a8413110a220c42d896702c2547c3864cd78832104c6878ccf18e60bac744428599ae0a147208eed06863a940ca8419059a333a66bc2850dba332a669c31706320d241d081d32896264a665c61f1df90a0e1418cca8dbb0ccc1988e68850b187c022841508260a1436e845111ce221c43d82ad07fe1f0c7324c81882a10646838ccf050231ca36ec0a3032a106436f86dd066204bc6408ccf1997187c022843904a634f2640c415082e10646998cd70502320236ec415082654547754285850a187c02284391dbe394c19888cb1eb20ab436e48cb882a104ca8a42858dbe232c7328eeb0c3e01141988285049e0a84764428588720a124c4c04701ad232e3e18dcc87e304d41f8487b8c3e011412546df855a19e236ec24f050b0a1443e46798c3e) (q (ReplayFast.packedGroup 6 0x5b8c17b837515d95b8e6b983791a6d5b865478a7b02a62b2ab6fcce51a4634041bf8b6699cb33941c2837916e133966a38377172d2aa617d8aa895a3339417c82fb05de2b428e6d253239a1ae48e556cbad963122b6ec06f04dd30be59b8c3b06f630bab37c5ed0bd64c7cb378126adb7359c1758ceaadb3018493f4cf58b66355a58cccf505da2c620d5c1ab162d5a8605396a0adaf02ac06956d5962e0bdc6b956d3966e314c2bb8c50ad7f5afc17d82ef153d5946b2882f905f62a92b68cd870cea362ab67d6cf05f20bbc60856cf98760bac60c56cd80e609b2b65c2f918655a6e037969aad93013c06b4c4d8cea3132b63d65d2d8b4edc06a56c380b2592ab41c0ed2d05222631895971112192aa7cc807046253e2b35c7f10fd659aa6dec7011b79503610d940d05c506ae0d58dbead8306ec0d88404ad7f2ab41768c18ad7b2a1c1768b5699a32b9c1768cd0875f0ebc19256bb9a265ae617b8ae699cb339457c82eb15b15946b288aaca44b489435c9226a16f1ae490150aba16e42aab5bc30b2c0d42de35f86bb216d42ae85686b921555ad685c86b921755ace3f587f50ed55ac623c856ead5f1cc40ba9364aaaf004caab567189c259c2b56cab3156a59fc12e8377070231eab55c3ad2bc15aa60868abaad4f134c35756a581aa5a8e0fa8d56ad43077c0674ecd809a3b32b4fc4db2621224e4498258ad3b223447892d4ad370d841374bfb953a0bd45fd5699814e077c06b569783e64edab4aca7905ea2ceab49c57725a95a461798c5ea9f35324a7c8424ad1f0df459f568d90421192b38c23d0bda17ac97a9670a81b0ecc058940cad170ecc14e56898ff20c8c19083af027e0892b43c09509395a160f9816aad0702a417156818ec6595ab3fcb4105fa29e2a44d489158d59f660182f317f559ee2bb8cc0acf318c432547798ef2123ab3bd279115559d60f7816a9767321469186ad17652ad655a82fd18dd59ce55f82fd192d59c6094966f81d61abab36d35300fd59ae2df87c8a43b4bcc90e566984764bbab33c6311131595e64f8c8f85fa2b1a642cac705ea319a5d9c41b078e2b1c5a58c85197233240ba85cd07f60fdc5d99657191d599663482f51591598e62b82f51569332666481ab158d32f66398cbf0e0232f2766c1ef1d9a059ab30c2fd1575597e0818fe495672acc17a82f315712ace62e82fd156559760fa80d4acb7328417e8ac8acb31fac3fa8762acaf054c4385655870e2d0ab29c157175d593e08e80c9ac9e2aea062c0c900060312b25c0392c95594617b8c3aac9f0bf4649564d953a0bf4601564b80fe4c269848990ac9319d46b5563781d20b8a632c2f118c9324616e86ae990f58dc64383e107923242643cc8707aa3282b23c0e9046a04a2b22c57708c9590e05480d2ac8332bc64483cf192558fe3828703199158f626b86ae8243084410d8120ac7704fc1915639878652bc0db80d6ac6f31e463683cf07b631bc9c88ba6ab7f00e402c95972b7e01fab1ac11d2c67011c06956318ea61942b17c6310c9625444ac926511ca4a042274e659cca113ab13c5ed0bd6589ab16c00d018d58ae11a8120ac530bd4325562785ba09b400e829a915f0b7414c443f887e22ba44cc61111310b2617582c8a87b1fc4a1e548781e2521a451c2fb11454ff611993fcabf308ccafc42839c9e0a0a997c03d265d56ae30a95aa9d431844750555d8c1a5572a9bc03f089d13ce19984f2a98f0104a9b524780de491aa60d4c7298152ee40094ba96d30f645b45271a9fe49c2b12c52b2c19553630f954caadb00f4ab6539d8c224e723b6c4150ed9588e3188e5cac3b00fc22855638c1a558aab9c4112ae55046a089324923f187cb0e42b38566247a67bc53d19ed588601b9594851b01141465421845a5082b0fc80f2701268e21c89a2aa1f1514a87534781d64d1ab0ec045089d586e108821b024d443e15a82a1221d58664f782eb13d1585e1ff9615880e06bc1e256138c222642b08c04f2785247e04d891eac1f14b4228560d8c361142b05c58d093d5826944816ea9171d24a4556038b76580ab03c73106ad581605480a524a1580e27b925eac03009400b811f03da0342affc2390ba957f610c821303f157ee0368224895b038c34d84acabf30bc421092fb134157de11a80e7044941fe83f8331068646c283fd0af066641fa141c2831c2557d6075822493970904221863f0f0127264e489cb0c1157ce1168233046229d2af8c93d12392deeaf895f31a1e054c5bd55f382b205545b055f196462efc0ab8bd8abdf0c2c1a255ed8cda02d42de849eabd71a9430455e98fe212faaf3c67510021b0aaf2c0e1098e578e34b84aa9aaf08fc6ab554d808a5532af0c0a90539577e4058762886708dc2194507aad2141aa36c1ef28d95776373850cabb71ba41d155d98dd21c8294bc041252e0932997c2c5190105869978160abaf0eb41b655d580021142ae9c8f11109574609d816eab9f143cae6c6252475572e0f793feab93148c38555c78c264ebca12824caa47548c12655c58e32101a42bc83510ad570e47089610ced3a860228ea0a72b01149ca52c3a58601faae0c27326c156fe9328832ab7b17f42f7868eab771e4c34655b981520a6a91cc1ef247156de41e88f29b8314646e055b586b60c829d7c613275d56ce4a88646ab63) (ReplayFast.packedGroup 6 0x556a159c95124ca3902143cbff001e03f4655410b83120dba07ec5ed0bd603f415c925b056e0bbc07f810b05ba5a9a085d4c10c1609e47f7847908f618c4821903d2db20184022888d24ca23c447289511802119207ecfa501fa041e269931081ff413c35f904a81fb3e942f685eb0d5e0b2c07e80ff0d761ae4083827326ed041e3058107007a55b443e888524ca2394085847908f625948728e4123f9042e30590eb1c82485423b844f2401041e30590491fda11e423d90411f920c4472040ff81fa17b42f586af1f4a4ddc165841b0c1609cc07f803d049621f44409265114e0bfc084810708f211ec4b291ff1f56483a083c60b04962214472887d24ca0b2c91190ed2db2485c23b882a81ff182c8278fef0d7e412c23c847b208640f41f996d881fb17b42f586af05963e9420d860b04fa09e41b98389071e0b7407e86b91f2621f44409279114e0acc7fd86591a6103f62f685eb0d5e0b2c1708251083617bc30587f10fd61a4c3fa8c951faa092c43e888124f2229c17f9325047e2eccb4480ff01fa040c0838df31bee321c7e0934311560e847e7849d016631fc95a40ff85ba094416587f10fd61a4c3fa8e2f1f2a38ac7fe901d01fe042c4559047093a02540598287256a0e8463fc17328ee083c5a28c7f117a53227d5d6d921cd20ae305844f10550ace16582dd05fe0acc0818faa9f4b182c7d280c90572496c15b8ad105de0bec17c82dd1fde530454086bf209611e423d9043207a5b64022888d11e22394228857525a93f26125956d008a40ea72cce5910f93e96064925b15a20b7413c4f93849655b401b8f929a630acc455828b2d0e411264ac037007a3e5255ecc9505fa2af2007c00f0fd60354b529390990f3eb416e8fa4801f1fac00782b505720a84698804701aa034c0548c87222934c60078ad105420ae415a8bff0fd609e416e96c72229321eb2e93b6940f0be4579400f97fe003c5038caa813f196404f867a940f593c559804701a65a0c13996ad239925960228d309057480c35f920e801f2ffc0078caa813f25744b29279110e49d4125400f84f2182c55982dd140e1ae40078fab006e092c44288e501aa264488c862508aa59648919673279e595c37f965a801f281c35c8ab305961ab413c82dd1fa20974128827d0bda196497984c5156e2acc35682cb06e6182c349967f001e3f34455927910fa092c02283951fa63f22007c175081e2acc1658037049621f44429279107622ac1458f57001e027c4154a07956609e416e87f10fd6281c06a93b72cba07842e191150786321a503cab305961ab413c82dd1fa20974128827d0bda4bcc2628ab715661ab416583730c161a4cb3f8fcb006e281c125921f2cee21f27e5c60b1f9e22ac93c887d049601141ca8fcb1fa71894b2c4a0782ea103c55982cb006e588443e888524f220ec4558f5b10560bf4503809e905722ac0ba840f15722af403f823100120154143947709520e84a5e8904813f22ac17e822f00f203fc64a9477013e20ac0d182869fa33f447ea8fd3223d3f5635f96a91fa93f462f6860b0d761ae47e8911d006e092c43e927911564bcc90d4fd38bda3f4c9118037126e21f493c88ab24390fce02283f29c8318d4720566f921212aab1ec2130bb52ade63d82fd156d2ffe5ff963d2d2e08ec270966e875f050c1d748a5914a21fc12556b5845a0f9c4c9569f926a2342b3ed6cf2cfa302aa80c03d2a02267a062c03d018a5406a80824aac7b5a5c5ff85ed0bd658f27cfcf9f06623f02951c7eb047610d406581df254521a62708868a8e30684a389494ad2f5b2c602563dac7a5a7c35794e72ce158f63f5823b086a17b42f580cb03be07d4951963d28e9539e3f5823b086a59a402380d72d3202a4b74939ea54708ec3f5966901d25ba4a6849978aea3302434c23d29cd075e951848e83ab075410081d68fb71c04400886910da26144cb934b0f5a1f6cb734bffadc62ffab13c579197533262d08d5697ff31245ff862517f60b2c3058c050572496c15b82fb298240f4b1386bf008a3fbc82595bf0c624a3c23c904300c249fc446926511e223944a892d5180311442b9934497ff59343f58bff08622a846008c0497ff5bbc5508c0117fe302a600c2b924b60adc60083ad1813414c199901c97ff2ffc5458aa12c9a1fd459481532cb20e5c6068c090e021c0c607966b180d30266068b290aee30240c496b502d6355c29f856c97ff5bbcb2683f515423004605964d2dde0fd45508bff180317bc2f682b924b60adc14e9053004a0ccc192901c97ff5bbc3f596972c9a5bbc1fd8c0f16522a841fa842b083617bc3f58bff19921c04b5a8b2902ae4b846034bff98020e2ca6b8bff0642301c185870502ae420a550caa1184d5bbe992964caddb0ad415c82b7206d2e6e1a18b9aadd71f146ab56e98fe21fac3fa969b25695b8e06a96e303ea355cb2656e78d721d72550cbfd05f62a82b71d64d0fd64e4406a4b9b8a6e5532545ca8b05f62e6a5fdd6bf17f6302ab26d6512c9a302aaebc5ed0bd61fd403382dd115e575c13856df8002113a53fca7f05f65b7ab5dd6e72dc65aeab73c2f905f62b7c575837915c12bbe17c82fb15e92b7e17c82fb15f52a2667982ed162d29fe5448adf14fa0de453f4adf86fe0e1456f4a8995de348c1bb8a88adcb2abc17d8c52adc7))) (q (ReplayFast.packedGroup 6 0x1a2265bc09104f5318e01b92d12c412e9663782f318ad2b0e32e868a951b0e24b3446f58d6203245598bfb23fe032437a8c84932f11a4b4346f58dea03243f586b115664ddc8249325078e0dcc11f969525c2265c2eb822902a616842df85b32cca1f6c0e881a118c60bd456149ad8d5257aa37ac0c90d622fec5598bb30de9265e5d282f515191bd606486f52d2a15e464246f598c20bd455f40c9980a241435180c9001e301437a8b490d462844509933f0fd61fd44d686a3158a1ab465b80e11422284c99f967b0d5a1a8c65b85cd0fd61a4c3fa96d909f215b464185690426103c398845d0bae176cb0f85b3098a331c66184ab0ffe1dd4a0946f58d4603245628cbb16920324351899701921a8c60286f5176632743fa800f1422284c99f8c770702055c11986ad196e03843f586932daa320c0ba94eb033204343b187110dce331c2b494b308ba59bc46b54eb8fea31dc3f5886111a653ec66387110ec51bd635180c916921a8c0648579198903266028905180a1bd45d980c8a997006c01480d6a8af1fe4b044bab87da2eaa5d9c23f299d1bd660289050de92616a75966a920b1384a2b46f581922d0c3519325047e3014822937706e62ecc2bb8ca715761a8c992823f180a41149bb837317661ab465187eb264a1fd477b88051aae16841e38c0526ee0dcc11f9045001e1fc4b71961f25c2101463e81752dca4cfcb4384f908ba57944828903117626144bd960706121bd465786f70f5a1ae4a6556e584860904122940d07895b8e2bc8ca4adb309740c492990de60dc2b6ac25d071a042ab63ca051412182277bc447088615a2742cef71d095ade0c4837125325ab612284470de618229ebc21327ad26b64d68cc4ad530c741e056a787221d9a5a3c47309012c7612182412c6d12a62548b3d168e056458e56978dce1c92b44c7c50e4526b63898762935726b44d58608ad0f13e42b45681801e1a2ab3fc4f92531319e56382f118cd59de07b8224955f306c1768aae9f930e046914c3f8ade3f242b44c1d815a0a6a607cc0f183a0bac61f56579b3e1c0c69252158572595a007d21527da003ab39c775034259c63d3966393320742b2dc7051a45595e150911eaca708d406b564f8eee0e9aaebc6210ec5556e59582eb166152f660d82eb187952261c28387184151de3ba81a126c920ae3ff94b307c21c0441553a9a7de4ea27d6c2a11f5949d62bc8af4a42b49d490a800f15761a8c9a1caf305d62b4a93ad215001e1a8c93a92bf85ee0bb466f5275a42a003c351922399260bc462f4b3b96760bc45a048439086031a90fc4df0d9d48761d68298a4371a8c5aa521783ea51d28ffc7eb0fea47fa90ad3fb001d47fe1c7876a9dc73b8c54e8a9f05d62a92771cee305ee0bb460851fd83120dc2891c3f70d19447659482ef165543ae3e39474a0a343ac8288bc6a1d7054c0aa8d289a631c0c0ab8d30a0a3055c5f94d31856e3f9a254c4a92ca62e9a254c15302aa31ca007c00f0d1a12a49928d31001d413e15b9050a09b2a246625049acc6411e17782fb159541161c4904384ba09da820c38b0ec94076b7294889ffb016ca988ff3ab6e01fa7f6cff305da33647f68cdc9fe72bb45788fed82ea5ada5dcc2b705423fca54cca9905da2ee2642cc851fab0bbc17d8ada9fa70bbc17d8acc9f971a34698c7c71aad2b06b4e8e40957b4c7434644a9958212a46988fcb01223f3400786210fd61fd43b18fcb1a620244254800f0fd61fd4b6a8abd05ee15e4586868d2c3e16fc10985d308f215dc2b78b12957b12a47e58d3101225b5400787eb0fea15dc2bc8d71157a35ba7e8c2110b353f365be82f7150d3f2e2548d31001e18843f587f516921d8c66285770af2330455e8cba9f5716fc2ac44a989522b06434964c8953003c31087eb0fea3eac25482f92d0212a417e82f91f5634c400787eb0fea59fc2bb8579158259cc55ecfcd0d192ade9e7868c8953003c31087eb0fea1d8c7d58d3109520bec5408adf001e1fac3fa868d0aee15e457b8fcd15dd12a67d59657100a34c4b3f8ab915661ab455e84c7001e1a347e58ab7095209447e7c39504ed3f36b0f85bf04265ac42e94fcb8fd615dc2bc8c992ce6522c2df84790ba52ace5688ab29f93060c2854fab812234c669896712c993e9610c8370904705d4b034587906a208a0dac59d0b2e06d49ab44a981c21cc420785cd0fe21a4c1178175299222f445d8909041e2534254819b0b0e121c64d8f958b6a16727c9c27904ba38aa698cd31001e09e412e86210fd61fd43b18e2a9f0722ec1ac4e2b872a09f2698cd311be72b445598ac518cb319464e4d318bda17ac357800f0c46325626b8484990f50341124c7f8c5e5602635c05b180359b49674bffa512062a478c3b90449003e0078bff012259c2455c0371f0522360a1822490574afc46843f387020dec63543a18c6a119a143c1bb0366142a07ec0372c42016c968400f97fe1fac007828724b65bb41d080fd04ee575c16e821325de2b4207ec2b9056e03f4b7694c124b60e8404785ed0c1617ac3fc87eb04e63fbc318864b12a2256493288e507e60b2c17686af15a20a6414d96bd08562dfc0778cd10daa2a640a98fe487e75bb415b82b91c824a048218477207a114428785250a5a4134b428fe4874317b42f5827904fa0b74568829b0712) (q (ReplayFast.packedGroup 6 0x5d41a94d4d8c6e11ca6a3d1ed0d7247aa6a1c6e9064523f61cf88fc97bb0ccc8404bc7978e2f7214fc4fb0ad9098e333829e80eb008400e801304c6498403a4bdd9aea2f741ed8d4c916722cc4684bd587920f7c1f08bd49a2b084cb3849998dd22662684cd150c6e12025e9c6172c952f1e5e98bc7079a34225e9c3df07922f4a5fcc3df07c22fe269fc7f90fe21fac5594ce78cca1272643c7f9190b029c0528224986f534406a4bf78ff20b7416f8c86973b4c7406a48718ff221c460e92ac9677199c14d4adb81d259f256cc0b104492ace9af8270951f076406b49fd96aa0bbc5c449b98c0a142a4dbc21128b506ae3f593bd035526c622384410a9d26bea5b827093335ab42aa49858d3a1a3a0e6c213167506ae0e680c903560bb454141ab8356073453d80c905f6486c5ab41cd930a06ac06481cd133226bc17b8cde935f26640d58ad2933303240d581cd0fb62b4400782ed05d626bc4d88c290fd649d438a85bf2cd51f6e3ed8adb05ee339a3edc2ed05d62bea0e6c1ab0fb607344cc904c839b261498e932503560fdc06487db26ee0f1c0e68999a64a137c875921e839b0dcc5fd8cd115320e2411481531fda22f445c886d118607341768af115da0a040cf830b0749073666e8ad9033e03040e64985801e27f4064898505da1f6c58349858fb606ac00789fd19d521a63ba85a7034226623edc1ab10d21f6a438c66705311f6e06482fb05de1ac45598c850fb615e46ab85bf15a91f6e06482ef05f61ac4559937720920dcc99283c715ba15e46ab8ad50b4217042d987db151d06ae06486a3035621c44c28b7d05ee2a1c4828b36930b21c40d580c905f20bec5988905150121c643486a310e203244c289a985ee2c1a4c2c6a30356359c438c7eb10e2261411e9381001e1a8c4c288711586032417c81ab047a03a4270890525ea4fa45ce8c37011a515c0aa8d3e930b21c406481ab0d46003c4dc89b713522b0c4c24aab801e2b0a438c871019206ac17c8aaa95fb15e46b04aab920a30ca438c8710fd64b844d4c1ab01920be417d927515bd21c63f593bd10e1269e2d38d6490e3003c351941301920bec17c81ab0fea2b7cb2689b9136e2bf4549933f0cea0fbc5708407070a46ec2bb83952db22bda0d5c7eb277a1a8c43881ab171121c60d580c905f62a0a0d5c41b0d46269c555823f10e24c744d481aa90e31a8c4d38aab26ee4c9411f86ad1b6a17345fb886906e6106c58b89fb208a351c69181ab02ea054c1fb88711ab92aae3f593bd155534fe27090aa9557032417d89a7161126a62709410934f269c4d487eb0d464b842bc8d8693531aac555890513512aae55586a3134e3482555c9a70d461ab4830904515564c9411f961f07ee414469f81751a8615e45f94d43870a15e46a14d5b85720adc7f24d43961a356c6d285cd10e134fe2bc8d429557418482289a70d461ab43498aab1aae16cc69f840f0e6205d46ce87ff17d208a46be8b071b2a173407094769557003ca0980c920a236f45555061934e1a8c6244aab82d61c8c15c90ba951b19d46924a418b7e355a4d3c7eb134e59a45208aab0d561fac54692a3203b138498f4a418fd6269cb348a41155724141cb4a418fd6269c3558a8d1353138452092f4934f032417d87eb134e4b842bc8b00934f4c941e386a30192269c8228a7f05f615e46ab8fcb155626a454a4aab847e587c58049a985f62b8c2d082fb02a626a42d98b0b0fb7054c11482fb0fb607440d08b0493532c440b587230cea1c0485d49a781920bec351800f1352269c99f9377072e032417d85790aee1bd4b3f8aaa931b0b744c64ba9a98a530a520d4e7263d28fe15c82a120c126de52089b705ee28fa520c2f905f626ba4dccba914820bdc4dc4ba985f20bec4d84ab1872e4bba554c24304820914a4d4a8b95162e824fdd01d18a526ae62a82fb15611bd65548c4e8193003c4fd86f5019226ac34e84e32cb2589c36740c98dea03245d489aaa3ff0f7c99549ab801e27ec37a80c923fe26ac34e84df2cb2488c3674ba989c602445d486ce93571bd434f869d001e26acb6340c990d20322b13c7190d1d488e388868e98cf1f0c39340c98dea03249fd8ee298cb013406b4bb19212235a37ac6f5195529e69118aba94131f0434749fb93f61bd45a480c914124fb453c4a0993f61bd49fd8b4893f703244fd86f5198a28249f68c66941327ec37a93fb198927ee3f589fb25c227eca31962693f72ec4b7189fb27da27ec00787eb18ca16fc5049695135528262df87eb140a282461496958e2a59aeb3586c70ba5319600789fd8d3a137cb4a49fb8dea03243f58c65277a2b124d5c69f0d3a032400789ab13fa0bc44fd49fd8d3e1a74064800f135630a417889fcadc72ec406488690af2325c63082f1157d2ec63f5823f2dc64e04b719325078e08fc37a87eb27f62ec46638c770452054c2eb85a10b66330c0d08775133307444cc934aadc708fc99d96278dea589ab6ac2130ad92ea6092946109092e9e5d48ba7079a31b25d4c3df07922ea20c2c36d06d6061413656958d1e1b3a0dbc1b7053559c610f81289677087c0934a79967629e2633cc67193d21c61e98870acdf01dc0cc44f989f215b2b32c5a92ce1598e2b485410901582638c95deabd711a42b454eb8342598ca4a46f58fd64ef437a54138cba) (ReplayFast.packedGroup 6 0x289c5348a730e0628aa513c6ef14ce1c04513565b85ca4944078826e8ddf1bfcb2d46eb8dde1bac3fd57479b16346c3808d88ae8b137c369574381da0a72452c91f11c21322180c8a506015d061858e20ae7f08a41158a8291c32444470573d8dca1b8c3fd573b84560fbc06081d2ae731e141e25737a5d61e3433683c2ae6b1dd42d187a2ae6708ccb98c3e5084d5cbe0b1816527050b6607182d8ae5b1cec39c86088d871a5c26386c2a7a708cc9e9572b8b7e174ab94c73d0ec55c9e23493172e4b087c260483f965e20fc24653d3a7a6044ab91c2fd2af15c8626c86a12e3f2064369571d88d2120ab80c8172cd1577640587c89d7f3abc75f8ead0a4a322a9f5c7112bbd33562a09384810b1cf42b74083810a00040414ccd902a306626985d2953f2a7c60c8aad05e230ea608d18d0a4a45aa56accd515a92b2e31d87fa954b33345654a9f954a0bf41798a9e954b304417a8aa4a52b20542eb51f5a9e200bc9c1806705d135ce19890909adf1564aee85509a9708cc2134b0d8e0a168c8fa424da7a604420adc041049a4a540ad4ab5956a31da57ac6e70a092bbe57a8aef05fa0bdc65d4af5961a2bd2683cb1705ee3312645cd4b1a0e31cc1e48c8a9a0f0f741e58d069a97325c6a58d0e961b2c3417c8abe95df325c5778d6e993f327c56f8d72822b4fac08a56b9ad72344c17d8ae0ad730be4b5c54f7ae0245948c6853720e539de2f58e769b87131ca7b4c6d98da370c63c547184560fbc0609470ae370f8440192692965232633484988407080c10088c8a7cb234c46788bb11824f941ab57198fe21f9c36654338fce1fbc3b1542ba4824542450d42b286624244505717902a176ab8ac8130da5300602d86b90c1a30020e5c1c70396419a9e6d3cd2025306e60d82f31879583e01a960eae271844a9b57118c2e54da923c13f248d2da61778b68a23f496c88f4c2b8cce30aa836c6c72df93e560f8906c952708bc54944f98e8213e2411c7831f290dfe1bf8822ad0f1d04b4354058d365012457c667115d589601c9624ae1f00dc96b570d8c3255b2b66c8152779042e3a4810aa95318fcb66547787f252a2456c4431159248609889209a1351dc68456f3847a1762b35c11d08f9530e3ab875b2321497608e86ce857b0af4b35511fa98649741559014981b303488f82ab20954df6b79852b0a5a41e215ec2bd26f95c2e5d38c92a6fb0b141568ff49a07340c9be852d0a2642ca9dcd3b9084109b6033826cae1308642cd57078b565c1649e88e09ba3187c6e857039ac20f8c5f153938c36010c29b93930e1d5c06b8090790a6241a2b80c5350a6645aab7fc4e302494fce487895f0cf9447e606911e992308b44ba4123847a136c0914b2b966e2cc41798b2a92eb25d4abc4c2b8c723242606c2ad27e5300e5998c3306f630aa594cc0316520e1c60654c3855a4972357c637096a1aba9ead3d512eb25d4a614baf992e2ebc1e68c8aa7174e2c67e56fd8c462b0aa05cb332912312a167c2cf2816247ab7dc61d23255be63099232adef184c30c861f241d09b631c826cadeb18c4ac0470d8db61c32b79d16b0a5e41a2836c04d0a7e4e826e0d06d20e641a46e09070850b005c14256f18db21c3260ac2eb18293e9e7dd82ad1f4d5bbe8c082ad21f15bb63fa95deadd3029c06b56e780b24b42b72c2dd16754b4601b92d10499036625b80d8a40f5b949098515240d5b96289852b245d5b8e021853726315b6616293b499e31bcc67856c780823e72b56cfc723ee478401c961328164b5ab4ac2b9056e412a87ec2c520193a1687e8e84a1f743ec156918ead1f496c0645671855a43d287bc2ad21ed43f616182a921f90abe15782bd21f93a1687982ad22b12d067428b4096973a14b478b4aacd740dc1559114ac4f0f5c6a456078032009c06b50b1a162147c8505579901210a2a80c61f12c9539e09784f2a9872024361549b855654020dbd2ed036e4d62a3bc44308821202a37c1470aa9516e3ba81a10b4e1622a2bc44700361104016932b82ce1542972c6212bb138861e992e528de4caa258c66509621262464ce212c0d22fe206873106f20c2c4cd88bf11925046b0393e5840e0ea29edc5b7276d4e063908554a6bb018412d531f8b524f6a710ce2111714ab610985d695cf16fc3e64acd95ce2b32951c3d307aa2f7a93ac5b727c921a61f68868934f269c6b5523d84fa0d8413c522389be174a90dc6bf0d7648ca677c33f215d33862df87ce99ab338466a8d6e952708c41148a9299ab0bc46774ad595ea2c341798ad495cf335417e8ae6a3d73d749654e7588d2522a679c57715ad33c60a3850a99c716d43e44cd599aa34da1d0c06107412b365758acd15d9335617a8cd496231c043818b1095cf0bc466c4acd85e62b32565cae71595333673a82fd05ea3332573cae705e62b8257bcceb05e2359a56bcce315ee2b5a671cce305ea0bc46b84ce399c60bf46784af795ee0bcc5894afb95f647ac6b982f119e547ae91e935c95f72bec58b4b57aaf202025a9cb5716a62a041798a7a96af2df454382f116ad2bee91e8afa932f1fd44cb89aca1d704f42a75081a5a656142a850618032009c068504d8b2e06f2824d42504913fb631086869fcb1fe4446c13f111936d611e80eb09b6049a212c809084936961b6827306e135d640384249abb))))) (q (q (q (ReplayFast.packedGroup 6 0x5dec32986610cc63c8c74980a3092223dc48784cf04724fa46ea44cf8b9a131406a80f9099e1ac4bbed4550d195dee345868f10324fa49de80d4aed717d43455765901e174a71ecdfb1c7a02f248bc6b70b9a132448b890f122a221c4af89592e1e194432587010bc619dabb1c5cd1bf6132448788f6aa0b204cb944459902a5ca204ac45910b2541404a5631925a255aad9cf951ccd37362e58dccaa0b188ca8286b70d7e3b2aa82c60b0b9a132448a89592c614fce2e589271b993e16317954b0ea62084ad949878a1e14ecbbc8f6e8cf7173435b82c50992245c4878915110e257c4ac92b30cf619f42f187010c8d116604a8859130e38a422a93f31eea188c7c28f7d08b257c47b6879b0b92541444289410a4e16aaa82ce252742398a9f9c6231f0a3df49f992b31c4a0ccc7318ee900a21524ae853f3807a188c7be82c50c16173443e88851102378c4108919122a25847ab84cb020a37c43118f7d0c1617342e485cb08aa11dc7a4845f08c2178c2f2800b0cfe13d43c995051ed9261e04a8623130e3e167be85c9098a3b1436786bb1b2a3dce2db95fe930f025402786231efa17cc2f88859098a3b1436786bb1ee6034476282b90b9a1aec07c84cf122e221c4c38e631ee6172c9f98d8f1afa1e6c34884691eea3e542b54f738b9a172c26280ab014a363c9ee8d7c921b4b3478042578b9a1afcacf81092ec90256bbe809510b2095c4868f010682182c7b982b51d613dce79985cd1d621afc2649763049124363e38f330b9a3dcc791868d0d62132448689171232221c7c28e152b3e3ac27c2c5ed1f093dcebbd8f3284af5df404a88590b9a3cdc12b976b121a3dcc264576b8bda23a448c8dfb1e463e16aa48f851e51095e04a8e15012a3cdc42c85cd2ed6132c48688e91bf63c8c489892d2efa17bc79985cb0ea615ec287852f0a2a393412b8f28aed70254bb5577d812a5df479953f38b9a1aec15c93f309915df604a88591e5a17342e587530a4e15ec495891109921afc758577b9d6212262e685c90d7e1324486891511d2256424485e3275d5da648c9778a6cf06fc06a4f7986865c3a245c8e30895000e476882111f223742458003089d025642c80950c1625c62e5852b0ea6112c9e3857a91c317342e48f78812b216404a860b1be225c47ba853111c2043476249718c1600e49d68f6d0bde172c4b8853f1cc614dc2288f5191c624b46c249718b9a17242c68f571322237446f88e9121e37ec24584cb09923df404e80f90d6238a406a85bd0d19025642c860b012a14ac2e6844b11be243c26486bb1d8914fe29f9366821f14fc12b40bd8b923d4204ad769114a247c46e882111ce221c42e88e900ee17342e580bd1cc6025402980692ef502563058045275a3db448f88dd11d202547ba891f11c624fc49685c90b9614ac2bd85ab0e02374205ec7e30b9a1724102820d0fb2261c17d86c112e6214c0878729055602f416089711d3a122c78a8ee9075a4d347ab40958be617c42f785cd0b92012429f813d26ce00bc2c6809509163d5a9d6c51f27595dee2308f48a75b11449d697798b92172c36c84ec91c3173426588e108955dc608d95f49f0b1b642e485cb1f095dae0848eb0abe317242e586d90a365dacaf884ecaed717243cd851b0b555d9e055802e9f0b14542764f81815200ba7b9c6bb1d613cee2e485cb0a3e1b6479d84529ea31e6c2d54f3ba75a13b278dc5cb0322145c2be8f5f1ddf24644934ea3ab063d7a735c92d11dd38ce05280ab097d216642c8f729bf717342e48657091136160c8857c90b33e046c28e6b1e7637ec01a8917110e3b3cacf89372c425c3c7198ea305720ad419880a91f0a3c6c42c8eee9e773e047b9890d10425d9c79d954b08ee3d42aa5c5cd0b96552a7b9cf731f015d86496857c9ef302742454f5f8b92172c09884ee9c7b23a449d4d859f025d9c79d8d851ebe38f44868f738b9a132435f8ece9c7b17342e485cb11d22464244848b0bce195c006809d1f0a13d47198f730a8651826c2d7671e7601446c295551f0a5dc47c0887f1c7a5d847194e3dab3e3b3a6c2d7671e7601442e484c51ef238f49c285ef2ed636149b385111ee55dde09e802eaedf2084a98576b8ba657fc2ea87e727423f4271ed76b1f0a5dbc71e57758b9a17242e58d7b1b1a175423482130ad538f6bb38f3b0a8638f4a6f85c9098a3654bb9c8190ba538f6bb597671e76150c7c29771123638f2bb8c5cd121e1324bb7c6b71f015db602d8460aed73de4bb38f3b00a211042e485cb0c4619849c2850f0a863dcc49e84ed07e21b5c77782450c125daca6f8e3caed717242e584991b1a11c43a285689c7b143cbb58f72927b17342e4891b123a243c49e84c91c7a16aabb5c5c90b9613bc27683f1025a1b5c1928eeeaed3173448f88e109955d9e767861f0b9a247c45288df121e132c17d8964aecb133cbb1c911110122962e688a4aec307c49e1575f8dc20c5abaec81108615d6e32b848eaeb300cc03f5757882e1cfc3fd57558e561fd41ac825105d15cce17b9732aea71a8cb8a44e5903213943695751816a333aa71d4e30ba95d3e10a84c0ae9b003c369574b856e0a847ff57498032009c0695743a47e09c283ec343066641f2a92c44709f64e0a21bc3b5086d29ce35192912e860b92534c6ed064128ae30e9524944f) (ReplayFast.packedGroup 6 0x17346bb84c51362116c2e985b5024621642e69729099d26c6262845b02461fa473589b10b9a35dc4d8880f102a21642e684ce9cd716cca4782130ba926c60918957898a1bfe3f587e92e4d11c62fb85fb08e2255a091c5cb0dfe048c40a8d90824717342e58d7908b613142e985b30b96360c26285db042a116c2e993e727764c44091809510b2172c4d88e6b132e4a1425f86a115ae082c10285cb1ac62f945c283e72842512c98f4e6ba75637524d8c4c508b6174c2da88f78b96364a37fc45b012a21642e685cb098a23dc4d886ff1cd6174c2ed85b5042a36bc6d884be9cd721644d886ff0b96203c6c94db19b62265a4d8c5cd0b9635e447b845b012a172c2628e330b6626c42e985d528e6084410a849325d2130452693f09c67172c6c148f78e9a116c42c85cb098a1fac2e985b50b6623da6eac52f1cc536ce3f584ba9b63143c9c280510a4e5e0c2c6852f0a2a396a6d6c051270929ae2939782932f14ac29385151e5a1634794495f802a569a24bc4f72d0e52e42b587ef0e8a08643488609092e167a4abc9ad09761304249821f26de182249ec219043e57a42cf492b8ad615a410f87f50981116e22d8912922f5c5c39e96d488b717342e48d7b122e116caf5491788b613143f485db042615ac234890f8b9a243a22dc45b122717242e58d8c9223203cb95445b8b9a131442c845b08d2243e2e48d7a88b7116c48785d50a7611f2487c5cd0b92084c10a856f0fea13046bd445b8b9a172422d8213042a15bc04287f50982368c6d885791725116eb8b85db0fd21fac407856f2e4a17342e4845b1b451cd60dd873491ef36446c986ff1b05116e2e685c908b51e1e3c3878b0c11209630d93ac8cf70064015816889fb0054ad444cf9b021bfc6bf445b9b621bfc6d9412390b2048c26786b70c1e025426284fd2ec619ec47b88251f0a3c7c79e853b08b6012c24148f78d6e17342648913127e149c05e48258c1e3e147a2467b89fa2164267890f11ee209433d48f78a4e4fca27ec8590246133c35b85cd0b9613f448788f70cf61d4c29384c9122215ea487c5cb1e521d4c28a89870af523de27e882481a3013c05580d0904b025442c88250a5e14549d58e5a904b21643a981230d6e183c04a8dcd124e24b4494891912ae25e4bbc86470bca4eac38583431cb519ee7b485151ba913f642c8123099e1adc30785cd0ea61324489890f122a24b44af89591b9a191c29385e30cee1e7427e84770cf6245c6f6467b90b2183c09186b70b9a1324487895f0ea624544ac86470bc6133cbb18913125a19dc3ce84fd1b9a149c28780952476209433d8e1c904b17242e5858d1b1a4eacbc244fd9b9a14bc293850f1e5a3934b428f00800717342e48002866b149c7964257aa963792091c8590c1e025412b88f702460cd49c294612b1200c40258dff1b8e0d0c3a9852f03222094040800b2a590cd642c80950a1e0cd42d093ab0a764fcc6e684772f0e5da219ac8590a1e13f404a8477009611042e685c9098a1d4c6e689271252208473589792a96150c70c8e51066a3b7412281470de624acbbd8a60925726b425d84c1015603cc01744fd8a1e110404a8859098a1d4c6e6892712325de427e85531c4639ac02889972e3a24f4236846908d624ac304878725d2165c09c80b3005d24f653092f30b2e16643f782190ad913f642c850f1b9a249c410954b0ea6110404a84c50a8613f4bbf8e1889fb11040278483127a265c27f84fd09ee298423689ad1c6600ba530c5cd0b9636b452fc8150ba5265e2e685c92ab2174c3f5881529c636c249ec5cd0b9224ac23484f714c124ae2e685cb14be3334535412384ae23dc0918441012a2164025938508ee143c495893d132e14ec9f9d3f31cd7208448c954b2ef23d0a4cbc4cb1e8924f604a85cd0b92172c26285a10aa624f45288d7b1b1a265cba785d4927b17342e584fd09ee29346bc85d5135a5d3a495c09500964e14287847710b213149d585431baa5dd4b8e893d2ef23d0c265d54b1cd63732091c25711ee025442c85cd098a048c9d595890a1e150c6ea97752e3a24f4bbc8deb020a37342658911922224aab8ec65f0cc2165a6eacdd51ed1261e77797788247095c47b898710b25c74091850f2ed23734bc3c50f124e24c448c88872ef25e1c29d8f791cbd5e1e7bc8e5aaed3143c6f68dcd0a76249cbb48dea8247095c47b89872e3a048aa0dc52f1b95048e05c88590fbe17342e482050b961314bc28d831af2363409193112f062c0c6b185b70b6a04245f28d9307ce506abc2c5cd0b9211a46bb8d7b2f0616d46c086ff08b235fabc1c52f1cbd5c76220809510b217342e584c50b425dfc2938d832e3a35dabbfc5cd0b92172c2a9977f149a35e46c685d308d613f4a3997818cc21822bbfc5cd0b9211a4bbdc4f71af5261e262848291ef261c7bb825710b2172c3a985270af6249c410954b1e9a23dc23b8df691ef21642e589871eee149c3a9857b04ae249c48c97791ede0254498888711ee150c7bc8e6691ef4e14018805111ee399a4c3c257012a21642e593ab1cce1d4c297857b124e24c448c8887130e4e1401888f786864b5a12bc8f704ad3756bbc891b125237324b8c03f11c223d422748f790b2133e307897084af3cdc2678e1504ae3ac2051c5cd0b92028c32d8490899f02542e685c9098a)) (q (ReplayFast.packedGroup 6 0x11ca127c61d049d36ae02497769b43103c0ba88749b2714a429390789b23200c0d085a719ad36360708dc29aeb0e6c1b74d6d903610c26acc785264d327640d9668991b03a4b1b9251044a1aacb6e4c838bd617dc39343d58e9a3d62101c3d5040531a614b8c61815a2b6262dc38b0e7e1daa62bd7470dde595a5ffca3d147200ba4e2c9c5138200ba5edcbdb1f922e2a5edc383070e2d8a5a0c1352ebd27b6330849e93732de469a83771a1923165ff82248a7f18042f9868e828b57fc0a281f104723dcc2ed87e90fda023429f8bc48913122465783cf191112261f283cb1ab105167b995ff0b8208e42ed87e9011a2f1477b87ed26224fb4b8b93e9028a06240e681f513720914244839524863a6c4f647d7918a2d020a2c68d17b63bdc2b6856f00d20514112811701d23164a6c85030fae324c6558c5f194a0bcc391937c8faf1a3488f87d70bda1c7c048839b18ad3166121911f1415315e62b937d012259f262bc68d174247646c449b9822e032c0f0936925f905160a289b9035914fe0ee81cd0ada315c302853e98af3bdc2b68225027a5362600d07d234e0cc48524bdba70a11dc2f78c3e978b08e4aff85c12e2e1cd25d0d6d119491cd65c887351b2215d45c547358ae61cd25c8cb831b0615dc6c44b4b8c0217cc3434b318bfe17c4343498f992659546564983a53234e24aed48b2952042a465c41910321a8c3fd47f387060f843808344873f204c1c6876a864f1cfc1b642a598521b32151c6192aca5c32144c39f1d5e0a24179841508320a9414c85fd082e0a5c01283271dae0a8c79a8e871c260afc9a68f21087a194c0ca87f90fda3cc436686311cfe18346418c8d2a722572144ceaf05463cd414484131d5e0a8c79a82a51d0e384c15f87f90fda1b3464e439f9d5e0a8c79a82a51d0e384c15f841918bd0a961518f351d5e105420b84191d22260c1538c5b18b20a9462b948d06163b5a152c2a51dfe105c20c8c59082a316c725839f1dae0c2c62b439f8fe610543f684170832104ca9f95671e4e3ce41ff83fd0a461f242e28c60854b106420a8c5b082631743f987ed078e0f3c1cf8c691dae559c3e542a39d5e105420c8413054a3a0474889830546317462d83c918ad0a9677f898f1d5e3bfc740898308323a4415288cb1e722cc4725834318ad2cc620a84170832315ca468f40931f10542098e131cf6070a4c1c195059a3a42462c41b169522fe944867f809205b20e5c6590cfd07260e58fdb03924012422c84502bd22de0818c0091631574a984893815258d23d2c61d2a465bc23bbc0a90ebb01347a346b38c4654f204dc09b0d66177c2ee889305151ace12583a710fa178c93c828a8753184cb10942508050e9e72c824a86ab2cdc5d08153184d080e1bc830b0e621ddc3ff8701116e22c44c1898f2bde1d743d2860d040623141d483a704160ab445f86b30c560104ad142038e021ddc3ff830b06f222dc4c787a70b421cc49f2820313260d1c3a688bb06aa0dfc59882511aae3f3a598cd571661298640d86cc84070de41858202916f22dc4609410936306c411c85b703f524f62d294688e371cf42b447138e361c4c304492b88321aac3fd45019f1a0ccc7cb44cf98521b4a091c9570c4a17542e98211102a24ac37385410e3d025604a8123121d025626293110246025437b87df0b9a082c10287d912ae14045308211136224ac26784f7127926c609180950dee1f7c2e6820b040a1f644d84a618a02025426289572622048c37b87df0b9a082c10287d90baa26c62d9893c8a03131409185cd1ee62f82267c4c512ae4c4409180950dee1f7c2e6820b040a1f642e58d6d1b5e2e441f385011b4216cc2e98a6110320e1c2678daa92af203c2da85d2927b357c6c08b810a0235da495c59b0fce174a0b8c5b502e1244e023976691b317f439347e198525c52091c7e10246207440788190b9623644898d8f1ac6364c49585b30e6a360a495c0950dee1f7c10287d90b961314aff8b8517ca0e1c1f384cf899e547c6ba491391b2048c40a85cb1b2123de11d842e8fc3236448944cf812a1bdc3f082050fb21adc35d84ce91b3255c09148a5847a1752213d415084d124e3c3860909261672091d403114a048c2d98912824722940918e32914b13142ed8213042a4f6242cc2170bb51cd62bc8b8488b706ec39a850908b51aa60dd845b8f1e0f02091c1230b92172c26293110ba64f9c6c685a10246172c2da88f7170a048c04a86f70fbe082c10287d90b96116c5ed971b1789116e37b845b07da0f9c688450187ce116a091c4c52882048a267c42911b21d72244c5f30c0a1c7a22dc5a928d64c7a091c095098a048c22d84890dce11a449544898fea143c2348c3e88b7131422d4471888a1884bc04123898a048c22dc4690981048e04a84c50246189423884b708f9048e04a84c508b61b9c3fa8ef70d4a1aa4091860888e30254312847109123c8c79986b72ec512262448dfb1eae1adc452448991d2237448f4471812a18847ad8f7d09123b2a22dc7f5125615b425b893c8247143c00c9385098a514204ac4c510b2025422d81231362176c10a84cf08e236c49ee4471899e13144d885db042e0854109845b0ba616cc0918095149629242388e6b0fea26b4280856c9cd71e1c3fd84bf0e82124c30444cf88b613144d885d30b66) (q (ReplayFast.packedGroup 6 0x46bc3b184e715aa41442e986f70b4214e423b8afbadee259257bc091095a11e43678afb071e2bda57dc09108f21b3c57d8b53a6222d4a57dc57726222bea57cc231045e4c4457c4181895a2a1c04b84790d9e34040c0809107120e346794181895a2a1c04b84790d9e01a40c04d0185a22cb60a392988303060400b8b2d028e4a647c696d2965b0dc4168873f2da52a1e13994a8895b11e436790b71a0212b40488a8716a62bec5528385239a2bda543c4ad04ee11e412e8a87095a09dc12e8d01216e2d7459684ad012211e43678f7f1a252cb6256827704ba023c68090b7240211e43678069088600bc0d5960516ba2ea48e68caa950f483c8e644ad88f22a1c23484ad130634e495381472952340485b86cf25a65934900806908860234017828f03564f42256ca871a0242dc23c8069012e042c00b809303061b3c4ce91cd18a612b42bc90c0950f340485b920108f21b3c0348443150e025c13b8017004a2cb4a03863b08e65204b3e4bf98d020b92596c6cf133a4734b694a8788f24dac5439285240652a2543d36b150e52a40ce80b51a7201a4680920108f21b3c23b84432da6473459686bb005e498495090ab02760db404987e927792a1e1288d01216e11e436780912406097490791cd15be2a1c2bb8bf91a592a1e5438b7d05ee341a5fcc5770af235146b88db929f252d44888bf8a41f340485b8b5ca407024468090b708f21b3c6794ed78aee36e2680cd0108ee11e4907808f01223b5cb5990b70d9e4c7c57b51af902a4f9a680c47708f2483c04780911dae1b3c6808d13975232aa680d20f011e11dc23c80911dae480c85b86cf191e097457b4c8f9a02323c1bd83771a253b5eb7b91cd0d764a8485593e50a1e14942898dd1066e0ca40b5816d187207cc09e813b1dae46ba9f2d4f3056a03fc7668c38a5430ce4910c52d1995483e90196b3267234e440a9756a40709dc04b801700d23e32900c2410056025a8e0c183069944863b5880b0e4d4466373850a853f1cf414f50ed8e221c5c30450b788f24c4235dc6bb0d7e42da35dd2010d76483a07fc2b9056e03fa873d6052941316e40b8c5a965b012423c91cd21560ce40c98b2ca183313c9de84fb215b1fa42b6503b847a049a679cafb19e62d4a683cadf193f59ec5a44c8f96ce0dd45be4adf993e341c56f8c8e9a9f353c849852b2139353e296852f23c5351e1f68d4e987349046a34c1798a2305c1798c389fdf1cf43a483968ae320442b84d37a38214548e34d019a022dc41c08d369f03429429390a09e5f14b429590ba95ef2bdc583493785360a5c268c66b078112b60488b36813f18c43258959122a134204bc097013e18449f28097095a1afc04f8611008a247c47388df110e254cacf89370c9618c47f78307218112b604b809f0c2211e479790ed008a18c481d864b095a239c443959f04963e0407f44ad8c2212b422880470a1e14b429290ad2542488281dc479008a18444ac895b11ca221c256824b1f030c1c90a4f2f8c224f926f1c63b0e7a11ca062c2a701892ec6308844a895b1844a9b904a813f025c23c86cf08ee027c90186bf095a446c183903d021231240488b06899b4ebca12959e895b025c23b809f21ce18c423c9203059a5bdc9d782a112a2256c93288872502092a183c24300d2110c0238f80818b0b3432c927f00120a2a04fc479012e0ae435c93dc812f11e423b845d2dee027ca608965240243947978f33241e40ec08486bb012e00f4b8680c5110a22046f18915114e25842668303060e19f42568bb12d69027e23b847900d2110c0239119005e090c04f8243224144660549121013f4804872920f013e4462890d6f727ca44841508964a7cb0ae44b253dd8d9e32aa33fc13d0cfd4eb639f8370a6df1d4c8745365902659643695333801e504a993c54b2d0941ee331907aa63f581406952fd8086113a915c0eb01ca1272281c44308de060c28152298c2258ba281c56d0a0618228fec03f23b318443188e64a3431b3c0d594470d1d41f63f487f50da5248628b8920a0f7564c14c80ad05d13f3eb0291f49f931f047f64f97a5b644b27c6d6cd01253e163508d4c9eb320547a3c73d0ed51f2e40587cb0f471fbcaef46c1a30614ac8b0465581d20ba226ec16b20e5107e07586a109ba12fa1a6c73d0ad90aee33195e085631e8c99086c0855f0f1c15882bb055d0d2e15a82c305824052168c74923f90afe89b833120f1025eb868881114e2214423887d24ca186401e82bf02121aec06280c306060c1c1518009012e0264168822d083e178c32a825b06960d349b24e538c62394a4c1c98326d537f66fe95309e4314f479048b7806622da7a0d751033a126a79cd76111dd12ce05784b309353cd62db816a919356dc76d45918b222322798c47b1f853c9e3128726861f0c3c4424f218dce3bfe2c6850a927b0ccc1a0834320f51f763ee8331067e46823eed09d065e420a274c4e90fba24f208ac23307c6030408a4ed7a4561adc91448d98bda2362765d3330e41027e1568619059a1aec04f4eaf8a8e5a225e7c54d02d507de0fd954303ed2ef65de8bd525462f3a748c5312c393a1e2c6950e9cff0164081964a9cf7143c0b594f69cd717bc3434e5985fa131c9ea4e4b8c421a2a719c1890e924a9c1b88e1384ba0e6a6e1c5471b6318949c24daf8ace) (ReplayFast.packedGroup 6 0x205c9c84a678d2a29962ba8a4a947b15dc34a494faaa6352a2abc5c9041e21cc4a789350aad28be34a8a2f0b82277a517c57914950d46221844706a228ba513cc550af229620e8c22d03420742512c77510061e9a495c73f125528762bb8a66942f0bdc0608cd69427011430f83132b0d0dae39f836a941f1da469149e5835e0ef24f0c0450a3e1e9227ac5cb0b9213d24ddcb531655026e01e809a927b00dc30c956504950e7e39f839e909b185c4c841e383c6287234ac02d004600a400d89c481eb1a6434b8a1d01ea291a31ad2bd08a1181e98480808abf18d49ae411585ee04522abc55f0b111396220844308f910be35184e483c721340f18cf3299640720f1c84d147a08d40748603005a17c401485ff0882111c98e81e31876534421783230c0e2744a67829d0e424f2c9e887eb03564e446838556885f078c61d931d0c0617c401485ff0882111c82289f50e4210bc1fa829d27964f4468381ab0aaf155c5138a64885f03a401494d1046a008c2ff85f9086a10bc3f5869527a2274414e41e3927a411411a80e9004600a42ff85f929a2078c9e8829d07ea274434a842e83c708d43fa87eb0fe259a49c8836103c64ad249ec0e90c0600b401485ff0bf20c8ca6889d1053a4f443f59669272257040fa81fe909b28f46a2884d27f624f44dd49d187ea306a49ec6030be217042e18727149624f45988a57144a11042239206927b2cc42208447142e284c5078d13240d1f7649e87dc93772744301802d0be2110400d844726ee0e3c4f289bb02ce15e44f085bf270135c61b1826e941b08dca67484d947a21345064d4d82ea103c9fb9496941b28346a6881b0be217fc9d94d4d936a03040df80290036033c2f885ff0d12295c17d9015144b19d452e484d947a35144da80f527f6283452b80c10b6a08ac2d082fb14a6291c0d080e1098e0444426886703a60fa45124d459aae28f2683c5f1005217fc1fa81ef053a341a689c6751419342e30185f10882111c390854e9a0f1a2488f8a0c94cb1104222844729ee45e48c691870b0a2992679c02d004600a400d8bfe81eb1ab4221844501ea130a643c219042607ea62ac73d1ded314640c9222987706c4a4147d381ea1f4a60dd24b2721305e1c5873f06da084c9784bd59a7252025a9c3e717792cae5de8bd51a152bee8e38339214927ae84d834323f516563fd859513d52b563108ad493eb08ec97849ef895e33f24f5c6eb0a15257640c93b6925720543b544a185a20e42183c0b309410bce11e971681ff27d44f582f313dd025e04b80ff060e204c23c86d30fea1d8c310865d08861a3c34f865d13e243b2183c3072cfa0c1c57d80ff012e11e4034931d17f6023411d931b0f86577c3fa8de301d612fc9e18126860f03fc57d880b060e025c03484432902378caef93eb0c421ebc3e1895d263610d40498215003224ac56a495d812e03fc03483072902593407482e90fea1fac32e96b31a9a1d8c3108b53072120ae221846f1e960d32256c65d0cbe1fea07fd0b712ba2cac61d8b2b12ba314c23c84ad166e03fc62a80970ce2309c415823d0b42175207fc479060e12b44ae8b2b011a03fc60b8bf997f259f260bcb3718a627d4221823b102259a4093839729b215dc6808c5096574fb4256c479095a06acb8f40ff81fe0c1c08b8b2b216e4fb4b3e4b2b83560ba24aec47926220c1c3588bf91836321c1cd86b1165625742bb8c16990f1ac45958c1b2d9e025c23c8477133a0e642bc8c870d7e19e48e24c87a37e472c30994f30a4a1d4c28791c91cde473a281c5031a992fe6b2681ab0ca92d4e23787492d6d0c1e23c830729522d4ca2490b72c992d4ea54847915f62c9e351971e95f71a3404b4af98dce1c9a57bc2db287e564a56bcc0505ee30ca56ad33f0c12198c92848f186ca23c2566d051164e05645b34307888601a423c82412ac202340488d39295203a41838aa5835a08d4112812701964982183c091295203a423c96cd047a06ac09393d1050a0c1a543c73f29b926a6b04868c9307197433193d0853f5b341cd4097812e11e423b829f08f21b3c04b8caa924b07c4aff46bba902339c5fc44ada62259320cec5ed1c2d060621b842d0ff503fe03493a6812f11e40ce92152d2a0c1c7bf8479033a4854b4a830701fe060420c84ad01d2046c04b863f2d3608940a081b328fa260a0cec0ff03021064256920108f201a422186bb011a03a404b863f2d362494356947d097e067405a802f03665dc46da492583021aec07480970c7e12b407f969b011a480423c86cf00d2110c492802f13520c1ca6086bf189126a69e8925b0236321a492c0ff03021aec07480971306106411e8140812f06049008069012e520417487f51a9a1a9c00785028d7711e436780ff2622594207fd0b708f212b40488273012e03fc36789a91acd03fe7bf80fe830311e436781810d7602449888ad08d771b3c98896ce830311e40c08477053f2bec35d4181895a2a1c04b801708f201a40c0829f01264c44b66839890bf1d341cb429f88f21b3c0488b53216e0a7a29cc183028242b42ed429f895a2a1c04b809108f21b3c57b8ad703060604566817515f20dcc03b853903322a941ca8157053e2b5229cc4ad012211e43678af715ae060442f8925072a12b45438097030611e4367809115a21cf48e0829f102a)))) (q (q (ReplayFast.packedGroup 6 0x1fbc1e24a63873226740114a4f807e1132521c24504824eb21e8c5ef07a128e61f38a628d2b149c34a4a138a32284a4ddc41b137528de1f38d9094670654b9e4a318c263c3a1e4cbf7079128a60d98a4e8c7718ec6d7424f807a093a510c61b1d21287e1199722942b1ce49f54a05ac3206a2501c0a9086d280604a8e5693ff025475d49f9812a3c924f4c0951bcd279e04a8f6493b302547b149d7812a3b824eac0951d2d274e04a8e1e939f02547b34999812a3d4a438c0951ec117fe04a8f3e8b87006c16581a927050fbe20796ae87a317dc4cc43cf8b4e59ca1e4c66710e10d3e1e492a285d708b48ff42d386f653e20cdc1a904860d3c1e78a0b050243cc0d48a0b05a6066c175931d14710f3e122824303364bb451a436b85523fc21a7c2d303364c741a782450486066c976836b143e0f74501436b869e0f2c554434f848a090c0cd92ed146628841e88a0485a70b4c12289d50486066c97689d706d60f341a781a90502274a1a7c24504860d3c87f43cd805600640b342d39416066cb039325048a090c97682d314660f34536436b848a090c0cd92ed16950d3e198905e85a70f5c536419b83520f3c16982810336090c29f834f22290b4e16983cf264a06a41218a3305d614fc742434f84860f3c15c86711d090b4e169824504860ef40d7960685a7066c53683ce8337066c1e79325048a090c1f283ef0b8627944ec419b879e4c9412282431486066c1e583e3146e27944f3419b93f20f3c0d48605048a17cc1218a29033628dc14090ff06160ccc518911706d61c820cdc3cf03524c9452182eb048643cc1a78373264a290c1e781a905d6091412183bd035e279c116842111ae17fc53785c9177228c40cd93251486279c1168a290352104401582410032273c0b3817502a6083c1699056869f0f3c0d4932514860bac122824313d20a0451b85ff077a2ee40d78a6f033628c44f385c9045a28a41ba834f11ae10824f4d325148609141208243217e43fc881834914620dac5388387139d26fe2d39496869f06a420882450482090c1ba919521ba440c1a782d3041d0f3e99282450486335c50a89bf079e0f9c1de81af13a526fe4f48cd7142a342c4df86050be627fc3908d0718a926fe1b98241071a28044ff89bf02ea0f84a5982311876234c19888612cde09e2685ce9b13d131560d4824104863152683c333187533ce40c92e099af4c94502436b848a09041c6836a98ab456c87182cd222d30ee0d482450482090c87f9127059a435a60dc0951e110f3e1e78a048e5f172c397894a977309141208243077e0ef43f78fa496972d2c5dc8a0307d2275a5dcc3d107a6274a5a5c9ff143e0f5c4ea4aa9879227fa526d73907f928b64019732943703849e949f18d2e25d21e7c3cf14050f364f889d3079a280a4f8c3cb07c6275a35dc0e114b1170e5028a4307b228ca206d4d707350b8e3f393b6805b08cc01641a9943609041218b1d29e24b643f581a9276e170c5a5974918b106a650d8241004e1aec50d94f10482090c17182150fd6175c50d8b1d29e20904a40824325b20b8c06d82150fea2aa45dc821b0fe2087c3f585a1048a090c1e282410bb629144ed8a35136628b42e6819f045606a4526856f08f209e44f841a9848a090c1e28a35081a2924302802b0ab605fc9ab88750b3e24e40d48a5097731fac2eb90610b7e2d2c62c46018c0217cc34582432e92447a5b5c191298d29b61218a6d16a70a8415b8ff494db090ca554a6790ce23442104a658f061f32531c5a71449297629f911e8bff06ec2ff4a59900e4f4a3eac2390b8207e23d6c73f07211eae3d687d50f55295e0aa81571781294e1fa8eea949f0c6c1e247a38e321e8a525c3c1077a19acadc4a4796ce19d45b54a3d81564ffa517c64b089628ae2f195c2944f151c9c74a1d8d8e1b24b9e49e38c62184c32649c78086271a4efcd9320e5273639d86409393010c09889c7a88a11424dac80324d2108a47ec2a911f91dce924915a8ee30ccc51546958a56145490246078a4e14942889208839307249bf460387b6345a2ffc24504861e3c1e245f9abe610822f8c8130ec5161e3f887cc85b30bc416c45578816068469e44e58e7e0dba261c0c11fb510ce1fa8432888f00e430344458ee61dc42f444438b0e0202220d27d0805008e5dc802286a343c41569148804743c415590028037110c223801b0ad6084c0118ef702ef1fa42eb4169a46e428428b9204805b1a5c72c401b8046180c2f885ff0bf205dc4e4801b279e53546858a6d0af2298a00dc023005a110400d8447265605dc4f185ff0bf217c430189c9004600b4220801b088e298c0b48155246e42840f1c511213d05de011817728ae299a0bbc02302ee4f3c68581e3138e15cc4e641e38aea28720bbc02329a903d669b852b0a264752014ceef09e1008e0118029147a29642d096cd09ca134c34a817714ca17042df85b314ba277c52b89b52e7e294c52388010eea068407a80e10aae102c20881e28053110422184df08f9008e5278c55004628bc52c4023944e00b40118029003627141a8822908863bdc3fa8445088e15ac10f84c304321fbc2cf840f04261fa462a8a5914a6291c52e85c903421ffc3ba933b277a295c4da80f501c25aba513c02d004600a400d85bf138a289c5254b3187ce525ca2594b29657) (q (ReplayFast.packedGroup 6 0x48069a480d4a3ff4d7c3044e8b83363a2c3b486211a7947d60cd87f1001e30a4b548d3ea3ab066c017827103660c6c52551cf9dc635b4b5f4a9195222a1615a8a84952323dc5484af9827600ba548d4bd2912556a542c2a105720adc88191bb28ce40823d0c79b0f42456a53ec6250a822be253aca85152229f40ac8a74952305540ab8a90950b2a145728153152d472e3c087c8974b2e9463b51c9a4ae464a87ed69521fa46028e3d00d058245428e2c2170446049a15fc343057d43de87b91709a232ea468851bfa28a071c8014f138c3a01047894d11a98a452267fd3a509e12d966888b6506f633fa8cac6910ad5461e331921ca2f324b42bd41d78cae075a876d2152ddd2ee6a0080b917720aac87c50e38686425a78ec6ed064510fe32b843e965f4b4c9ef8f1c908b00ec4228b2ea1bb0cfc1a09078a1af1db420350c1a18244e419f9064a1830cdc1949126a16f254c32750b38baa174c10994e8a16357dca5b50adac2a0efa78bc3ad25a52d06292857c95eb12bc9b546a584364bfc92786a509811bce0a386f30745245629e8af48993183c93140b5a3ca47dc8ac8f17056e0a8481b91152a8602a45a0895910762454850847b23da02d492091e9094a1322850c04f23ca3f1c01b805b25852d0615b9037009e18bc31293af259e47b417d847b1f8e4e1401b8ffd0a8215748f8463996820cc48cf835b0c712d06021845111ba04ac31c834706b62d048cf4cd58c4a3352226d4650899427e8fd89eb0a6e332a31cc14b2b8218e42fb806704e609a478b909f13d60cc41cb8761233e29a49af83a30776005c9e88092a13f01048fb95c10c5248848f0847b23da571c8ac4e798a9639e228dc0490da914668508519216614c484f45198a32146c85250a1a16242d2820d4a92abe0e349534ad988260d8c1b08ad903013cae39f904094cf127424d86690b3522b608f8d1685d708b41ef8a6705d51d9e69e87668e17076436a41bb8c1e1c2c795864c816b4d3475d866d016a090c02792eb2c22590c340922b29be06ec11a88ad295905860b0844ca0ff4b049585061a4fa567282bc87f20a7254c967503d806e560280ec83d15953ffe2a496849ff30b14a804f4b8c423d2a7fac5130cf13fc601b805901013f66012829c9fab004ca3d4fcf85220f0a7d2c0492b413e363ad88989ecf217447f432b825e0cac0af47078f261c1a7b2c2ad03953d8e2ae8f532b06549a730c61f1cc13bf630f83291df93d86024816690af020442b815c9ea7157496a4f4b8cc61f0c344470d8c3a0ccc3864def81c21a5c33a8dee9e7f0104ac04f258c364e525edcbdb1ad22de41c28d0c9e1f3bc41374f098c421c9274dc5fd0bde1a2a606c75308052ffe311868a97bb004c7b54a5d8b6a5bca52dcd131b5d29561a18bdc94a300549a04a498a42148c8f0954323f52916023945c946b104c40d86ea944707ac4164a0b8a8656223a0c741030615aa225c753089617ce47188df12ce254c937402180425c842f949bf8eea169c4da49b3834226fa435d12d0666460a350d0010666405a302c4752255180611580c110d517ee35084d50da517ce3008a0a8a7f151c24242f18b4e3a6a0b7c7c5080d038e40a94e48043038c0b78020804f52447d74021804e1314015802100324c445ff416f8be629540b780e3098a5d249f4853e82df26cc4ed8a2301c605bc1788a488bb3054c7ed42f1903213140158021004e00644e289110ba6296c2d085b316620684528416f804e06a4178819b0c0a00ac01080190a1e05bc9fa8c670bb227122f9c0e31366131c52240e381c6282c35886008bb309140a983cda0f20ccc83142c98aee3b6a071ca5514ba0f3412184df004e006406780e3181a282a071c4df004e006440c819b035209140158021048619c43db87c70bb251d41138211078a282c52289b313b62ffc51a80e301820b221e6ca5d1446206430280210be617ec1e687210e4e137c2e9853d0a8e245c239847c879b09141e684df20fd316619d8d2294bb090cba48a0b279e297229fc53f18b1319e3108c669def13fc0b1855080e301c4afd4eef8b4e51c2770c0c105ee4ff275dc0b50cda0a6a079c0f3005d0a1e3e286e7050e4d6274dc1a1270e5a7cb5a4e978c2600dc02d810d2cda54723a0c56929161d041914e918002002c0af487990f2118a547c0a7151d39663fa87eb0ec9395e2d985d70426523a70fc051027a150c0b64e17ad3a157a6f3c0392a62016c4798821107a254404085792a51194635f810d010620f44ad864f8ca217743274acb806a55aa3f0c6371595006e00d87e0954b006c5524ad580362b526dcc01b21d936be00d94849b57006c6d5471380361c4a489c01b1225124e00d84928f0f006c3c344978036125a152c01b0549133e00d84ce9b23006c8fa4d4580365cba0d6c01b035934f600d972c80eb006c03a49ad803626b269bc01b29b1345e00d92e69a27006c99f4d0b8036517a683c01b271930a600d8c2899af006c9494c5580364c4a61dc01b25351e0600d878097ef006c930469180361a42017c01b005d182600d86088f570f9cb5a94150f552a267ea8a8897730a847fc4b4b9fb20d0c7ff4aa9803602347e7812694e30b74b474a6f856e0ae481e4a6d856e0ae4829477180821b6c3b8418583520b2c12282410bf6090c1b481850432) (ReplayFast.packedGroup 6 0x198c948821b042a07ec55e8a098c42282255ed291056a1b24351821b2862198c0cd90ff157a1f74191868f0c121d1c3b64abd8d921a8c10d9431083217ac55e83bb0ff60c8c3a4930509012b5e271910a885f066c1cf84191392198c1aa87a5089a2bdc15a842f23be478c35884e32c86013456b909295ef188450e868e95af3c4c43f89530ddb1d4c327442f939211343d283550d920aec1cf86a30cc610640cd8ad70d1e1db431e86090dda51dc21780d495af2bdc56b49e18a6e278257bc7a509c60d5256bc62106aa17bc4e4839f056a11343d286c90d4610647bf9643009a0aec55e83bb0ff60d9c1914abd8fba43fa4f0c343199523c68de83432109148e56b8aa6889b0ad415b844d1fd60e7c1aa82cb206a184c29186310d62192c44489511f1e499472084792059148e15a82b7206a11347f58355073e272433186b1059651243478623245240aa226c2b5056e40d41cf83550d4627243318419033611343c9880d0d0a512450e903911e2098468387810dda1bac3e690192066148c4f0902a8a4711ec9d582c70a463f82478c2b5056e2af47c7819b073e10644e4866306aa28744068037056a0adc81c839f06aa1a8c358841911e240ac23a902d2aea1d4c3178197032256048108fe120320d6c09d8f1c943b1a144068a1d0f5e47fa55ec3550d620adc15a809708f640b4815862f008a37a247bc6230d1d113615a82b7206a1e941aa86b11392198c15b82b50d1e18843119039205611347c788f1ac4a1d4c85b88de8f4b0e7c59383548a47148c3d24355873e2af407489c90cc60d54b4082e886ab0e7c55e890513923ea415d839f157a03a433182b508320d5447b868d023e1a2c2f5862115ee0864b6e88f126b12bde054839f083252c411280d7077201343ee8c2105f2309a1aac0a901d2198c57b8129046a35b434580d70c4601348ef91dd21261afc1aa50e3a1c647ba57bc0a905760b7407484190336011c08d8aa903662bdc5fb813f2dba4d6473b4fa9957a0adc15a839f206a440c4e48663056e0ad4346868b0f26188431190391f5240aa881c0e9207538ae69e8c5499cb1ee4b9e4abd99ca272405482bb1c562af434696352c9a3a6c06a8f7f28ee09f41d18278a1ff353c6654e2b99ca2724054910b090a339454289c899cb272433182b7056a38ac67282b5056e40d44e486630d1a1a2c3c9862120723ea62268f8f0be71d4c29585f32c49113602282b7056a11e481687530a561134a944ce5856a0adc4e48663073e40c46728e2b97fe40aa672d0350d7e0b2c67292291fd5339681a8e2b0836011435f82cb1bd2247c6e8862f11ce237c81688a912a60c14327810d0e9a3e3c04b904519c938aeb26825d206a1afc48f8dd111be254c327874d1c5633961398ce520412db64c1868a96a7442c561960493930ad45a9839f0542444c88b86a327964b64b02910b22122db406a80d32c6a06fc0268fa920be4a848818613032214b44e494c722221bcc87f4b6d85420ad45b6839ea217013c0694b6d8d461b4c40986b1222611240228dd11bd218bc885848527620854a1692d9012e09cc12e8b6d2205445e1cf911713065a049e85117856a2d4c887c68d221b4f3c06a50bfadb60be41778cdea05f013cb2149d1ab7217f42fa80a9052e5afc13c838904e2004c00f882d0746274274bc27918913a3e56880912d9d39962f585f50bee006c8d04de98c22399260ac0590c6200e43088c14973b2e7434648f791ee2af606a942f15790e7e992839e982b222432582ed2cd923de27187dba6361a321cfc39f09c2137c6f9441f9dc6138cb67439f85720a8415a839f083e23dc60a82790fb603e44db8de9222a3f1c8f691f701523a5c14b91e514963a2e1ad955e9bd309e415082b5073e519c88791131f52184c01b8e972216557c1a3835b21fe37a496b95c725a221f42f2800b2a8137a61998331222e417c93384848fb723dc20f8c1504f20a8415a839f1be61b3ca33910f22263ea474b910b2abe0e340d587db0da620346b691090c4646840ce8753222d35b62248484982b0a8415a8ee32d9e03e435886cf28ce443c8898fa90c2600dc74b910b295242fc548c0590c62543247bc41f05420ad41cf804711ee02441398df30d621b3ca3396d7221e444c85f910d0c2618c4325895112b22084472959d221611dc48f910891ef0a8415a8ee32d9e025c92e934728ce3504887910b11ee443220fc2b705720ad41cf8b53206e40c481a88970cc600740588299083e04947c78ee31be63a5c13c91f5205a1b4caaf87e71bd1107e15a82b716a63aec81786130d7e107c77182731fd618c4325895112b22084472959d205a11dc48f902a950b011cb2148f7894a30521cfca8511ee0e7c15a841f04fa2a4220fc2b705723aec04896cf012e138c20f8c151ada519c8f491e5094a47b26b6d02f205a12948184c15982a30d2542d1cf04fa473c045808f056e0ae41cf82b5150a09dc7479035206e3a2c3318d6d08625d7440b8689151218843aa90389d1f56e405485f523aa0a5a745cdf3073e0adc15c82b5150a40d481b86631d16483a1cfc2b516a62a4413e809124022a4413e80911be60a8415a827700ce444c7478a85073e483e3ad87da9523473c47b96cf09c62a44902c8132d661b4a548ca91239d0e7e4099339073e2aca901cc8501a5))) (q (ReplayFast.packedGroup 6 0x6f617b838f016a10b4482825f141206f498e92e10e0506f613c825f1412496c16d928f29820bdc1c780b50856241420c8a49037a115c36a8d5b05f229b47578d56837b097c48282f714122924287827924b60b6c94794c104c209441c781ab290e0dcc8228419016a5bdc5378485090200e45198451098a239c46f883d12a606f46ad819115962e2c041805700aa1d4417d864b16e218ac1ac88bd121212ac2698b94837b10ac1c786d5251200540c081bd0e9623142fe968a837b10dc2348561062208941d98405037a4d342dc859694130bdc50496a301691c0e391870314d9292653a816b1ab528ce02d89a31e16237c17d90529413241406a42f7920a0bda344c2cb03521aac35386698e2659621fccf7f01a6062c642439f8cd21fea182c29108090be63a9819117150aee3af87610ff50ad629b85352415097e16581a9073e097c1c794cf102e09dc1828769042a09441308a3315a9097e1cf825f056a11dc31182bb16a602d417c868d07f21f0cb7642f984c20974ae0868905f2008a1fcc2cb03521064172868d139a198c715439f84be0ad431182bb16a602d40d5868d07f241141fb8a7f11520984ae0839e915341ec17243f9835602d415a862305762d4c34687b708321efc3fd87c304be2b7c57282cb035209cc1ca82e50e8e1d0c3318608873f349c01142bb873e0ad612f82b5057602d434687c30ed10aee05a868d0f8602d40488273071e1a343e3808f059606a41fc82bb0ab259642a7813d1b5d0fe655582e4857722a405a868d0f8e5964504907b07f205aa15ac2bb04be024404782cb035202d40d58a4904ee098412e8aeb14fe008c33182db056a2bdc587868d0f8e0fdc98e9593004a059c2ac4b0f8e064c7453a816b056e3f7a57bc2b720512b96572875b0eae413a575c1ab059606a456f96bb0046198c16d82b515cb0adc8128753205129260d5825f016a09cc172907b224606ac12f827305ca02d483d83ad05d203b410f82cb0352023c6d782bb0116024456f88a9072a5ae41b88743266229246988aef25721562524c0b51b5629242a781630f8e101a524c0b502d60fe434642bb84be024404782cb03522b9415d8305263d0aee0478091016a4aec16581a904e60e3c4e388a91d9a0aec52482e4857702d415d83f929c218845044ae584be023c04881ab263d2b86150910684bf097c311827904c202d4570868d0f7e1f1c3e186892cb22b92574c2a1056e2d2a572d251042a175a344c2cb0352106433182dd0d112b8613c825d04fa02d434687c7157b355c1ca425f816a3f2c12f47038e062af458782fb1b752af655e82fb1b7a34a255ecb1115c91c0e377870316360bec6df47038e061bbc69782fb15d1097e12f82f69493003c6898a1528252826b5c80b50ab22bbc0ab8d031e2e300429585252169097e52480b5024a07fc4c1827904be097413e841909ae1a2c346800f0f6e1efc3fd8a09090129265248623073e2d4a524c27d016a29241c781ab157a2e7253aca7505f62b368288acd17052af698593d0949302d45248b6d15792b5e3db87bf0ff5292613c825f04ba09f405a800f14922af6b2e868d0f7e5b12524c48127a2280c20c868d0f7e1fec64a8a099bc60e52503cac305d118ee31d875b0eae47e23bfc68f0efe182231dd1bd0ea646e2188c63b09010bde18882f705f6359a4e4c0a914960a5a090d6e902410c163558304938f5a0ca5048ad8c7a35c2344ce2b0d110be664788a905f20bec575837715c122a645482f91f9922a654082fb16f9224e95f9342911309440ca822517ee5d0a3d2c58509dd18e613781ad17ee0892281c01f1b2107ee10d821503f5113602786a32c0a2b5c22641e183da0784112444d81a6591c06b442fa2160e7e4c18bfe86ab14b40c8960f138e239c005901c8623281c58343058fea1fac00781ab0cba504c6dc8764856b10643108ad519ca1a220fbc3392a5902d615c82b505420c4488a82b7206e02a41cf82cb23ee02d4a4090e103ee03a4174800f0356199c3a6830524ca25444f143058fea066cacb927f1c823f1c02991e5008e140c01741f786220ae415a80b521c20e7c8fb82a1222a0adc81b82cb205e47840fb8fc7182a0becadf41f785720ad418882b7206e0a8488a839f059602d48708893056a0ae48fb86130542445415b903723da1afc4448a851f8d02d621782b9056a0a841889115073e0b6c15b9037015207dc18291e106aa47dc309847523ca428405a883d23f6256c6064355809e594c094430585b61064182811f01520d54066844d115a2a3c91f444da13611349108339066246ec8cf835b0dd20c84191813f29610d5606b8285009a0d52182c1f701f247dc8f692f70d7e11247e391f705965ab4b0988e711be22a44a983050c9e0e0c3a691bb1c260e520fbc2dd05b647dc30980a90832066c02380671b22046c0968d170282426c8f8863923c2035c0df81ad03ee07ec4f58a49252d18e62908ccb0c720ce48dd442f85720ad418882b7206e0a8488a902f23c20e7c16d841901aa3dfc2178355a13611341aa9220889b427c84d442f81524abc0f2806f1a2d0d5619c83312376576c8cf43119392113405482bb06aa198c15a839f05961e94b1a8ad7085e4dec94880d51efe590c10d8215009a07ec5048abd21be477c7e291e32126565c1888f12957b) (q (ReplayFast.packedGroup 6 0x6ac6898a1507fe0c7485640f1816a097c40887b704c901be04681bd016a01bc090881701e2496c26b86a325b24ec4132806b0f6e3c3a26bc08d037a496c40b80b504be1edc3e1965904cb1064172925100d62d4a12fce772666596a078c0b5037a023403780f12d4904860de808d00de06ac1729251042a01ac558826f04be39dc090925a84bf3c3c5304121824206f404681ab05ca4944035826f0bd617dc05a806f042a2ac407889fb13561c841908aa10e022bda090c1bd011a02d403780f107ea0352078c41901d258dc11d81ff05ce323400981df024101be0de806f15365942037c08d037a0b2c0d48419016a03a49e8963705ce1fd43f5800f0356004c0378d1301e20ff4afb81df2c5503c607881af024103c699b96a6811b06f40788c2114e602d404684d70356140c12f81ab14c202d44fd8093002a011c0248d5b04ca0fd498e8aa1053a26ac0ce870114d909965be8c951515097e0d580b501d20992046c0b5037a03c412f8c21046e0fd431c8a73011a1b5440b93990d4e140c04992e10096012437a8a6f0a5a356a353c6a714a20a72281c01d0a05023605a81bd184203c4539825f046e0fd431c94c1263a025c16581a9083203a4044808d035a089438188172e0222b4a6882e9004a1fd400796590316344c3738568915b4d845a988ad0bd617dc3c884370ec60094393849703151c0e1cb8ba90eb6312a31cc2cb0352106405481df2bc229149b485f50cce03a431c82e884bf1c0c0de80f1012e308453980b5131a27d440b939914921a2412f8a410809097e16581a908320a4414783b50a0649c43fd8093139a34f4025825e93eb26343818a73184206f436a498d8e0629cc0788c21037a1064074823b0a36356c4c4cb33173e054c611470381e202a44c440f1984229cc05a898d09ae06ac53080b51842263407884d7902e305c79592f109ae0eb411b87b3080903c60de8c2101e207fc4fd8a73016a2df44fa931d15421c0c1c28ba9085a4b824facb7d13f602d44fa8aa114920e145d4842b2c3d27d65be8a8b045227ec05a83c713561ffc55087030e02054c6ab85b3079e311a4c6ca73184206f407881ff0daa205c9cc80b5251e2df44c681911ab607cc6ab498d837a29cc6108817273253045be8a8b131a1e4c5508a4902a61e8c38c8d5b14da1f242a485f314dd26360de8a731842205c9cc8b7d016a4ddc6ab840514920644148828f076a356c2a48689059606a420c81810576189c69e46d58356298453f83971751135e40b92f107162634bab40f181e202d4b528c2084cb0994174426788562b62132c23f15b24dda078c419059606a40de80a901d2308411d80f113ea06ac174826504ce18e406b804f09ad18e6066863889af308497b84d7016a08ec07880e913ea06ac1748ad92cd220441338265080a0eb49538b4681e302d45018c2114e606f420c8c272902323c61b821501e20b7c530902f19ca205c36a87fa99cb2ac406a89ab13f602d41fa8aa12bc21c042fe819d06422bda558c811156130de6138c8f015230dc6104c8f9842138497b4c27816a280c61081bd08320b6c6138c8f002620745a94c9582a62a82647c82d1446323a613c0b5083206f461082db0476323c05496c9184d323e1fa81df2bc208942fa96dc984f06f49d14523837a148a610cb9d14e620649cc4c15809e12125a5c80b2ead28263558a0894e706f420c80b50cc62d2c3df87b7182a0fdcac9801d14e6349c00787fb20f622b49bb4c1595362e760de96ca972b0a149654b7d94ee0bec59b4af7954202d453f839715ee46647668d7296972a6c3464a73859606a420c86a30d0a2d2c5394b6d812e11f25a9d35f04dd2d2e3fd935f05ee09ba58ad2891a151d0696d87409623114447388870542332c1988f1322012c3e1508ccb22350ad615a85350a660ae490942b585720ad49184aeb8a661462572c5190a6e4dd256fc109021a0a847c445038026140a56ad4350e8a1822555d1a50662428a320c5fd053911be2378640837b06f454dc6a314e91356240848509aa4daa542c6231a6529d640c9744854f0a9c82e4a33a7a21facb344a09859606a40d586a71b72396248ac78d0c111d462bd96310c9d1b566f184808d7b05049ab431183ea20b2182c52d0a5e14a490642f987fa101c3df8f1d2e710bde3a387430c11097e3898626837b06f413b826105ee241412f82cb035202d4504925b05f2283452487690e320c1438942f9837a097c5048ba905ee41144828a7e837b097c48282f7208a02d4216838f035606f4139841905ca0ba4076818105f2087ca0682cb0352023c2e1831107ea4c74534829d0e0617d42fe8d450e9654940a4431185ee02d421681bd0856355412f890505ee411405a842d071e06ac0de827308320b9417480ed03020be4524850f0596023c2e194c1043e50340d496f714de0c446ad804308a2237c4a986bd07ee29a414e81490bea17f4a92874a8d7b29241c781ab04e60ba404785c3016a106417280ed0302087ca06842d208a0b2c0d48405075a0524375952509fe1d2c6ab8629122a4d143a98a6c8623097c48282f7016a0e3c0de827305f22924215961f05ee0e3c0de82730296097c48280b505f22924a608d570b424c9c2d98a6d0ea62e2c6cd80b5078e0bec35c86bd15362c6c58a822929d50be60d58a8505c9) (ReplayFast.packedGroup 6 0x2b44342868305df34f42f842b781da022c05a841f0f6e1f0c3df84e30042003c0d582b70dea104c98e83f70ff6507413b935f04e21d0c06a8d0709ae2a2215bc1ab01da02d420f87c30f7e1e4c271800f06e61bd498e83f70712507410086d301aa11ec17782b72e960e96308852b089508060768077001e02d41e3850315120fe40c5826502ea0bb4185837f117a22e443188c3033208041d246f58356138c0078a7515a1107e34686f51026137c20f46f58bf61a32353c0472d42291231cc6211cf9138e27192dd0d4d138e05a86390dea1f0c35384e326c91a9e07680910d4d1bd631c868d09c6204c20f4639816a18e43df87c7277d19a664280d68c7318e43348c9d0d1919a60d580ed0122003c53a96ce8c7306ac31c868d09c6506231cc0ed01220e6a18ec38f1125097e34e866881db03b490f80ed0c721a0c00780b504be0c7477183f705321a1498e80d50f6e1f0c40d841300421bd469e87fb0d8e2ee456f8aa68deb003c77180b507ee0a6424bc497155d18f6551837714ed18e618e800f04be3b8c07684df0c7917ee0d58a7489af5d2c17787550045125e17787532e950ede0a98868863b09f407684d71036097c01083b70d061a1405a87c3092e06ac1fb87b7001e4c743e385fb085609e434186851036104c3fd82f726be0c746838271146a007400f8cfd20990ede13e80ed09ae18f43638ef11036104c12f800f016a10ac1c4838f076e1fec37a8a8511ee11d413c85fd033a5d0c138874b043218e42b582ef2e96282c3a98ae91a451bd626b83891de2003c13c938904e10ede778865f0d1e09e4ba183b72d824cb215bc2a1056e3fda36ac6eb26ad135e007825f11250bbe15082b71ff5097e07692dd01da5bfc07684e305de03b412f931d0c79097e07682ef046a02d40ef812904be03340079467140a34dc26b880d0f861a1434186d32cb2468226bd43d001e02d420f83ff181e204c1e28a29297a0e4c972899d15c21c04611425f816a0bbc0ef80cd001e519c065823501da09e413e824104a2065491f802f04be04640788889247a135c778425f84a20654120800f016a50f473297430712097c51483fe883f107c36942ef81da4b7407696ff01da0bbcb03828509c608ec0948c151a6d18f640d9419083f5d344c242ef816a0bbc0768407140a20343428683083e133c50a91a0883f003c20f42ef81da5bfc05a80ed296e0bbc36a81ab29a618f41fe46d58d9a298440684068c7b03b400780b504f209f431e838906c60e3420381ab0ed918f61388d3f0c7a298486b42efa96e03b400780b504f209f4128819505de20343db825f15650bbe13c84071de206f413842ed85de2bc41768cdc85df0bec1778ace874b0a841d242659fa60992076c00f01da1b5417d82ef15a51b5658382ed19d51aae58c82fb05de2b72353cc49001e0bbc60940ed81da148e27081248a075af417d82ef14f50fe68238cd08317062c1fc4497871e1d9a1fcccd12d7a054c54c426595da0bb466c418b85f60bbcb7040ed81da003c0c58265037a5afa15ac8171e55099627080ed016a485c076823b082634546428c1501ad06f61c4827c831703b4209800f016a0ad4027818b00425afcb50827904fa557c215842d2e8618e418e85eb01aa0fe49c283f5263a125c3c8418b816a03b4007818b07ea4c7406581ef052e1a340de8a3f04ca534c2814265816a062c0f7800f019603b41fa8297263a1a3451f81bd032209941778b99172e2ddc5b3820316e109962918b4c831703b411d82b5009e104cb0394b7050a035c69b8c850252062c23a8265102e1cf43b196631b610996a5b828501da08ec20982b5009e035c642818b0ab602a45ca80b52d3203e400786a710222ac4b34827904ca5d0c0de8a3f0bd606449c280830a1e5d8441c46a78d1a06f451f819113f9148e5ac8b4f16b6080c5a842b581da104c00780b50a465afc13c827d13a210ac2168ecd0c7209c49af86a70f6e1ecc15a46a781da148c00796bf04f209f44e8838f016a3b34209842b0c7209c473b85eb0bee1c8415ac1bd147e00d4b7b80b501aa3dfcb2e83f5063e0ad415c8b1118022c3a31cc0132d4248fa291c4e10909140e0c8911d166d135e12881950f6e1efcb4c831c84bf097c05a438b86ce0d7c13d425f8f6e1efc12f431da6be5d0a132c251032a090400780b50f6e1efc9af825f04e226bc009801d01ce08d40ef888884bf09440ca8363071a06ac3fd41bd85723eb2046cee7042a0232078c11f02320892076c00f217d023660e85f52e85003e54d800e80df184c0ad400f801e02340de8b9d00de03b498e80f103561aac504838b26c2271c26b40f1801e06f498e808d00de439c92d826501e103b6046800f173a01bc0de80ed2666496c023809300ce4e7a076c08d001e2e74346925101da01bcb19925a80df4f44b1b823b146606ac35592f12b81003e00793fb001e01bc12f831d03560e2c504431d80de003c12f8265263a02340de93d124a22a8454580ed16fa054c05a925b2b9628fa132c811011a106405a87b70f863cac0d582e524a21fec10a836325dd097e007806f18b606f404681ab27a22df40d5808d001e49440de93d1154203b434680b524b6572c51f81532d462a2a090c2f70ff5003e046800f2796148a007c06f011a06f416581a9016a59349e887f1001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d6e01e80411fc52d6635b8bc696334df458c83b70db74df45308a6d14de5b8c2f286da8d6b1ad450d4ad394c214bc5364ab195a62fa236dca6114de010c5308a6d14de2ac498c93930db619d489a4b518ade15a40c18f20969f3aec88f4b4d993e3312167d4c1059d2cd659a8c2d06f630d2290d13b20ca14848a140ff94fe03fa5a3cc110a56149c8b249df9b26277c297918c965b43348b6912d1ec645ea58ec4e315ae0daa58cd167232244cc36d8f249623530c8a3875322952c3e4d684c09607401c01d906895ef404c160915695e337448a642018c421ee41004aed842635d2167c2cf22cd2bae2f5976a85cf53fc03394fd01d20b9a574d64d1892312c5998aa7228215dc2638c4527b23102572c2cf22752b866cf8d6907ce2faa56fc5fd1cd52b765418b090aee2c0a56cc01726c52b562ac85550b661432569cd9d1ace0bc46ca43b7aa9a0eda1dfc50f077d2b4683a833122652b3e0078c0495631844acd8450955f1d7c25687128037137c00d4a6d94da4722546c00f21ed155e1f18ee0855708b42ab409b8556026a4e3c00f21f51d565468c708d3f0f2c5d342db8eaa271a12fc69f04bd023616d808c954718647b242878a7a0a1a2ddc5bb1ded2a86a788dae9533003c74243d18bfa0f42545c00f2bcd280e53f8cd68e53003c39442ff801e0bfa181c00f06051bc63788a0294bb203c52e4a89898e4f22543c00f10f529fe58e802094f7163429d85ed093e00942f7850a94c7023c0458091004200ba50bc6850d064fb40108608931b09444c6494f8456253a415c2291a99021641580848563200415845578b92155a17dc2fb28f1060620981808603003c1804a0987c6285a151c2c5054523de832913b1736452a136d05b05563f6a00dd3ed14a258cc00d40c9801e032200dd31127da09b401086cf14124fb4136802100361b3a136c39b20fa1b3c9f68a5104da012c902809300ca018c033836f2522225c9bb8a63180909b69bb93ed0d6229d4351826d1dc623dc6198b330702308a53bc6311e7d29ce19f8341212129be8b482c5200d29860079077058a3f6a526c0471ed6024a132c52504c90c161828f80949341a4198912884cb14ac1324a45a276452489f9065008a14b474c4a3f8aaa15642dd850c8ee345ac1a19068876f45ac894877120d10da611483b685ef0bdc12083688a3b147457592088a07140c5c541d5a8960752301c6031a090d3e1a78d46946b557c13c4a338d2215b2437d37515ca21bc28c4a298aa205046b744cfab7a133a505cad50ff50afe0a582be938f271c5d58ca0824f105c0938aa50cd1282650a86a6940b3f9418f4a0387620c82059c0b3093527f606580cd005d27ee92291390672419a4fac407227127461168428938f0f841ef8bb4936b1a4c3694423900e108a4d7ca4d080d26ae0098472931b06549af49858eea26d2365c7e70fe21b2a4c0cb43194e15dc656426984d20c6c01743d787ae2efa1e5c3cb07c62f421dfc5091a0506ce1e181b31e3a0efa141c2830385204e0128cfc803756f400d47ad8f5a1d8a00dc81300351d161919616803741f4aeb801a856f060c15b446f8e8a11ba136c6a304d9245689d913f228a4494509914291ef400c8a3913b23fa4312461d16b066644a245ec415044922e63f48e02915b4a240a085549127003c85e48898c2600dc6354863a0960b048f64839858640c2416c61f2d851aae00786aa853319ac14c48118582409a3c8c2c3058a40823c4d1390586452215ec00f1c0e0b1476442af855e0af2355c6ab22d112260078fa687b312246a483d91ad51d9e833834322b51d9600782a921e11d561ee83e907d62f7a3a1c00f238d0dae3a182c1001e0daa271ce8109c51d0e00794aa8e07003c89c82c120051bd6007834b200a0b148ac46ab801e59c21a8c00f06a11a9e4068685099d140e5c68b7504062dba271c00f1d120aac70344978c2218348b4444b901a0a9220fcb791ad215dc6b143f98c325bea18ec193032e3e6217bc2f706d90bb6023934105d90bbe058968a85db260435342b985ee0dc215bc4fb0ad50a9e0f78b9485430f143c4891484cb0c1485a4201895a1a2a0d5c04d151d062e59692a681db34f43b140b587ee0e52007c00f09c60adc05a921f17f502d60c582b709c6003c05a94ef063a5aca05ac1ab016a03b40078e8f04020fdc0c5838f141a0adc271827724b629245438ee48403062c076800f1d1e0e3c50684e30a060adc05a81ab07f2101405a925b17520eb41bb8c1704c906ae076818b001e3a3c50682ee83170adc271800f0356062c5fd8a611dc5062e0d582b70542062c40686cc83170a84076808f056e138c00780b51d1e140c544931d07ee0fe40c5838504020e2468880b51d9a107c153908e854306ac53a80ed011e0adc271800f1d1e140c54482ed07f20e1468880b5083e0ae41509104883f20b405483f5052d0bbe27180d485db03b40078e8f0826138c54486ab011e0adc05a8389085609941fc82030e020bb41fa818b05de447c5368d5b033a307428d42ef816a3b344168a3e856f138c010800f016a107c3e182b717f61a1434182ef001e02d420f84e3056e3b8c1fb941d263a03543e18496856f02d420f87c30f7e03b4007808b056e112c1c782b50eca09dc26bc73b04e1112e15b80b5083e1f0c2718021001e) (ReplayFast.packedGroup 6 0x5d411784d31aae535c2d98d191782347c2e680e1261a0684a1d42bf872e2b9415f8ad10eb62ce41bb8c30857f348c3ad82ce80bf01a423d801b076e017456c82bf26fa104c02f85b90e9a205cb2c8f1d0db631ca2dcc41300be205c33242bf80360edc034847b15b2155496d805f0e9a0afa1e8c33f0c79017e1cb8b111a460dbc1e689fb11ee0c7c1d6802280370edc02e806908f6006c02f83d10b721ce47e48d568e73104c32f865d11b20aec4cf45b98826008458c85f5155e4dda1e8c621072e2fec4cf8eca80bf0edc02e841300d211e423d8ad900364df402f88170ec6199439c873d1a3615642aa85b90a19017e1cb805f1622348c3a083cc876f0f4402e8c5b076e1c8cb759324876f0edc03484792916017462d8d570b82217c4c049899712363c2bb8d9a90bf262453043d180d211e4a45805d18b61cd40348479291611ec56c8ad507a20f3461143b780ba316c00d83b717f6355a232ce9b0e490ede0348479291611ec56c801b00bf4df462185590b7e2b7c56a405d876e017402f959915b2535c7b0405f80d20edc02e84650ed25acc99c847b102a5d5c42f94d700bd217e6018c2f1a223292359d11f075a1bd231ec331224d11960348373098a006c03b8c3318922a9c4048a1b09a631020e0cb011b0e35846bb88091435031e5498c0e80bf571437a8c0480bb01a423c847b098a01dc1cd940b1d563a9c89d9003227a45242329711007e0024029805d00be239c04988490092419468880c7018608ac0e0958e8abf19e48a643b78ce201a4262801b09a60eda20ec7c10d190ede6198c49154e2ccc6118c4104660e044f841cd8a4a14b483941458a5a144c8384069959e01a40e6900d076e460420e81451b6a03e48bf86130d02526c87c441d88ee45fc309916d0c5e012c0498067219a5c3443e887f24ca254c2af8e530c9a0d1c42f9140876f07340a2801b09c9081e0079500839b4c445b681cd2816107407c806922c24034103806922c2187c806949b21f20dcc00d91610ed23d2c3a19500839b01a48a0900d22c2081c034917f083a07341cd839114861d3475c9161028a247c47188df12ce254c4f190cd06b644b431e87610c42198423e8085076d18f68b0861f23061b041999516883b30b40349161201a081e7fc918080d3081c31e8a9f083a2ba4034463d883a081c00d863d26ee2b6a31ec41d00d2081c0a2801b14a21acc9298c48883b10746da8069028a006c5be84e58cc22ffa20ec06908ee081c0a2801b14a21acc5cc937700d2081c23b804b0126019c03180650036502c5cd96b309ca130459a841d098e18f2359c6b312ae27b254fd3772d9a502a4cfc7c32eb912de374872680d34c440348db516da01a4b66806901f2081c0a2940b2276400c01f891f11ce212434090f10046267a034cc2d00362ed454f8ad9040e051423e8069096e11a40498049169a4ce4b8b91af102a333410b97571e3a2dc2572cd1115c92dc65b88c0315c92d36a0591471a22452435b8b4c985f44ec296906495cb2f245724c2d94a205144f6801b12ae1a325dac145176a2df25e4d065066244925daca5119fa05125bec681223e30122dcc5b90d192a7e04b94ad153d2c6638c8fec8ccb596478e83cc873f19941cf429f8f860daa103d3110036081c14f964c840f0e6c1b9801b00ee30ccb668b3304623124404842911a621846118aa7235e20542e98989173e16840cc83df040e253a581c04b1b8529165818043007e3f6a1dbc63f26d611c425b973c857f4df458c82bf14c20eda1b7c339067641e21b6c9e30633184c5e442f3867241ba134c8d91fd9051618c903b262203a40a2801b2cf90516616831905e64c441cd93bb101e1fa481d80e901ca586c8e2823d26d205140e6801b148a11dc0258b7d04d20dbc4ce8b9884d30904a7e826906d92df61cd8401176a2d62522cc2d06320bcc98893bb101e229400d8b7d0e46152c5224c2d80365df418c4c27901e1a325a9d75716a5308638c8768982f04f47b04c158e2e31525bec39b16f92f563118bd50d15245e09d946e8633245c18c8ae98096006c56c8a511315245e5b6831980360c64025809300ca018c9888917102a174c6e194332cb230543b44917a6220e6ca058ae886330c649888917148a20548d785d3180a2dc6988911f0dea29845cb840707fa24443e283ad057e346a522c39b28164504688914916e22912609c66b0cce0aea48bcad92b3252d47b0431988fa006c03480930092304c3108c17102a174c67b87c1122e39dca0980e30631305e5fd97650c71304e988937d1826596440a876928663056bab839098274c441cd8b110d1a24446c44c11a0aa0cc48614c0f82a60f3a600d075068646425fdc7c10c712abe3b08aae876f0edc1e6c2bf07992f7e346880b04021d8a5eac5f513064fba5adc04516b52f1e3ad81931671048620b8120976b1bd45944bababa64b525d4cce7093a126c3c582ba8db71b6ca604ba797aa52b25cec0c927a12e6e032806709ca30ba56dcadb20752d668a49141228e2d6489c4b99a292400c8a0914714b34cbc89e498b819236445fd4465898a4524801913b228e44f401f8617089e18bc46e88df1042254c4c584650ab62b740708b990aee29645bc4b998c8e1ad46b44b9794de14b45304b7d9622502c6cd8b77a29245045b8c6b7228d)) (q (ReplayFast.packedGroup 6 0x1fa452146958d2a4834289922c94871fbc3fa8a0a8fef1fbc3fa87f714150efe1df87dc94571f8430443c38786438a4fbd6591e3a1f723c3c7dd25b6340a2cfc7870b3d0f2e1e5962717ad20fe081883e93e7452489d8ff9200527c62bc8cac8dab005c36a49ed9f0a29d24dec00f14f11b4661486d0933f456c8ac879b22a9267610a8d4503f1262e3c283fc87b30f64b2046eb82c60764038802e889f113c5158de884f709ec01146a38e2a1c74304429f8dd61412067c6a31541008e6028023102a1dacb59876913160a7c31196cd019e008469e866314ea4a1c1b5429f9316008c3b48621090a033c26f868d1a4e0a7a067d6cd0622033a4c5c0230ed24ddc495899d13165b34aa194d501a9267601188150ed64ddc49596cd090a12042698de300260074069898b980634422f9cb891506131c5c0431d863a33e228dcbe301822c02067d1af01a9008e007851b019e262c9bb85f3133a502c011499d8cc6267c26f8bfe8be74ddc24284df0d1a1e4c3e1940b228e3ec489d85f32295262e3b2965d062257fc06a431189be443a067c0cf26ee502c68840cf819e271c244898b06a1033e00793770a36090c0548311090a120c02789bd133a2fdc06793bb25ea1fa4a548d74819f02a406749bd8d9e451c8a491410d6e314c59b8b110af233e42a68c4e8623003c28d80a909c2137cae580d5279e0c148c79149178e41da067c3112bfe033a4cfca850e07203c3e385d28a371c0c28d8765a7da309c9de4703a6521d94a0587028ecb267c994940b037e003c89c91471f621d9430980a9221644ec1aa9065009a590a28dd3292816146a4cfd32901aa1c0c0078af70eb630f459c8ba3032e0f8c7d9498b8eb6065c59c48bd89be1a3221fd245087e0cec8ad4893ae7a529a437c9530d6e193a431c6311b9120463fd87e10e951e467dd82c51f1510be3c88811085d20e6b248d668e1f238c3a991788e131c3c2f087088f131b0c94195e48cf719d44008eee8a73003cb984535846255e2299c7c514f914860748c1c8a3b2234192451b801e1e2221fd245227110be81082c523750c166268c4883c73c7496d813b0aa505a691b81690a52078a132c26506090f0e1a08cee876f3b5c6dd4399898e286a1b7caf3098e357a1b2c33323490bb643182c510710b9e6bf8d790aee2e020abc15902ae2c92167c2db1a1a2f041f38d24838308c49dc8198824f0d0419791a6823707046bb8b01098e361a07fc19b03de19ea06bc89321a5006e00d96cd0a69024e35b9076811307ac952401b812611ec988853527da035c5fc94ff01ae003c00d8535022e046c04493ed012611ec023967d01922ca4b028aa9085e03fc8e68b49198a15dc29c8cc081ff4fb407f886f0731035e00d8535022e0224049847b08ee011c1cd812727da035c4ce9147228244f486282e7059e4522173c6b72ac65b4c4a8855b2b5d035e1b793ed059e035c05380a901964fb49de87e7101e101c1e1940b16b1035e28e80d6859f51840b0c9110d19049e120839b06de006c29a8117023602249f6809308f6011c093899d29fa0b9c9b09147174e0edc05485f50c52184c017842f053a4bcc0a0888d22920e7489f9143224a2f2421f4127812614d40b0801b0482022423d8047022e0e6c1b78aa501ae02a408d812706ca08649f693bd101e1f9c1e28407153e2d620b0d3ed17a9024e04982cf02c106b62f5939a82c314d400d811d16da502c00d853501260e5c75481170236022402382ed2272058428d89bd20c905860cd913b008a3aa40df81ad13fa0894096813702822234832852121820582176c01b01260e5ca058ea90a6a045c08d804705da146c20380d70152262c1a88c0485db006ca058535023a024c1cb913b03ea07bc8a290650a6652d462141858cf241a2049c01b030a025cb35841705da024a0c2c99f0a6a02249bb801b022e047420b8047117a09040cd81850a3a0ff245ec01b023a502c08b811b082e011c552851b20ca22f489c89bd867e374489d48bd882e006c08b811b023a011c552851b28164fb420388bd131744ec3e387c31cf60afc66542ed8036011c5288ad905da5284a17898a933f0e6c9638534876f045c08d84191a2e0eda47bd3ed0d190806100868c917b0dbc00d80470cd206244c4940b16ed21be1b081268a3b042c55289f7137a15dc4f940938036011c049806700c6147229aca4d00351476b2692911dc5146643785190a6a147242fc815101e1c8a40bc73f0ec51c4e60987128e734234198919680372b3c00d46db8c26509a332c00f0cf101a686491291ec6458a00dc01b00d2294231ec5fd093116e6b0585fd1dfd0ede173963680d31384034413f9a861ba40a1813f117a0c821b7d40b1d510afe1b790650686452a02ed3cd2311006e03484e100d2008456c847b00ba104c00d804926f256647b08093046e01940318d0b2962076c0ee9349086a1fa440b839706e25484969854e80bf31cc63a85751679006e02e83b70036017c15f82cf0e9a01a423d96f715b2350c52284790b722924568844f11be254c6218a490a5a54a483545b99a362e5c63842cf872e4dda15fc06915b20edc02f8d43059e2b4423d8a4900360afc3a696f7148a113c46f895313c630449b0862926890b3e00d805f00d211ec1db8ad91a860afc02e84c500ee2b8c67d8b63081e) (q (ReplayFast.packedGroup 6 0x2b0c3458d27042e1fec0d98749083f0f2c20f46af819237cc20c87fa8c0701b434286af2bbe1cf430182788d5f13543428cd700da0c943df87b70d5e11b42eb8395042e1d2459a89ba8d5f1a1426a83250f6e1efc1e386af19ae19c4269846d276e3a6c0da816b0c0e204c2cb8aef1a362a146e0815319811abe26a868519ae01b44e584d32c3e203c19283951d36084410b82390ab21edc4af8cfd10462ed4a458749166a1aba4e5ca410d0b1354346468387a2419a26ac06d004227343418685090a1b1c13c8481101a272c24084d52ac2282a4fbcbf71e39273645e8484902f032453a473b94ce1662036c01b00d90e4636389cd142d01b6668806d072228543d787c30ebe1d84310874d0042120435e8413083206541449567008a3b8c7618ead1d4a0cbcb7a46bd895a28aa12fc25f2e290e46ade806d0c421c9c668806d0042542c7788aae80db337466888bd1016205c1c88d570036137c95c8ce719a222f4aef873b1016205c1c8873d142a542c24093cf192a08fc0b5801f00da1af44fb8d031849339e66888bd1016205c520839099cb335c2ac4cdd80361212668c01b19a133663808cae99a333442424cd78f8e0c92668c39b264a11b626f8fca8027004c00f846c99832e045c48b79005a2a0a650d5f31645327e8b0852d20dd325e9e7816a991701340b6421984324d62639c27d04ee022c637c98d04e131368a8833f20dd291652291570c62431a522ca4522ae22648a64c3d88f609f2608c22f16f127ee4fd8d2297fb2aa4a818a32961f06447f840af815e2c3a553caa70ad52f7641d800b01012f6630990490c9909b6007826c94df003c5374a1d8d0628725e1d0b117b91c2e10e870a963b200458e4bafaaae2f62573c80f15cd14e640185388ae3152cb4444e387ee15c215ec4e30579023610d808c85bf199c16f4af9848a2be2508c02127da2842517c611145d21e621d8878943b090450e470b84221c2a58ec4c71bdd1a9e35386ce95b75ac413e447f88fe09e2236c46d18212a9e10c821f154d22a617488a904364d620b2c16502c600ba1e5c3cb2e152afe6499661195506de33181b72839159e2b38224956b2bbc65d8cb1192e1a5c56d4a9f957e32c464b8cbb175e00b221fc0c905ca37ca192c68d064a10fc55b87cd948205aa21fc7cd156e0354b26843e8f9b0c9455b816b0f9a0354575868d0042203c2df8ae7153e2e5c3c28167002a564c1b58c708f9b0c9455b80d515d63a6c346802102d6203c2df8ae714ca290454f854f172e1e143e681670a1a55ec1ca80151c6626f4ac9877306d65c2a54fc62327562a7a3e6d2431f4a09f234fc7cd1a06353c96d935907ad161e62690d4864b4c94192414386460c840a1934e864b0c942c3869f1a46346c2bc8b628d3f188c2c39385002e1a2c74d868d0fba23c4191880f18e9161e3118aeb0d1a008461e4325956e0c945fe858726fa1f321ebc69f1a0a0f5c6374a65901e16d453247cd81aa2f0c6398d0f0a360f8c665902a8b0f003c55a4519818231c2192cbfd11e20e543ee868d101e0d7c55b80d51d36327c2c387cd0f061e1467883250a3200945778c8b2b262c742af4c9f8fba16d467892990e692ff67d5868c85bf0b7c60e443f8736502c89c9003087e0b045fe4a739d1609e2085c25d0215170e2e18d1324a123c664f8a7311e1327e19c83370676427264ec7e925593256240848509a611ca647cd9d098e36021b7c36f1acd269e4d38bd6991b2c2c54a85a716092e665cc84ac8367197c20a928d036631d620b835f0959038e26980e296c315d45b04c6b9afe2c242638d9a98ab03bc4d684be98a70ebc0fc4a4d9602361c5268d60989f145c29791f2931306447c5441f95ba262420f802d05cd31361a19054988f311429d90b2988b15a42b587e92c79310601a94e6987b203c3c08ae6986f11d4a454c35a4da404a618c333226530be8ab875322b530b66918d1d0aee2d8a611c6310c2255fa609cc170a9d0ec61af83b10ff5304607784c0981f424c1a191e2980719e48b34bf98cf245925fbc415063d2fce5508d0116f92fbe077891309792f660108f5d12250246048801a97ab09cc00d4bc7901e5bca5dec77116e6230a5dac54f172e14325d3cdbf098e36da5d1c05b246a5d642ee968d10652e6e2ba8d629733085c2eb46eb83ca1baa5cbd0eb0ab128168a8834123050b8675a8a6905c2281251fc41307125d0c13c4a35871228d2456c8ad147d2df698282e896ef4b6c1e646038c0612122edd3d70bb52dc613c838d2abd2db69658139a3d604dc09c80f096b30d8c1ca447faabe11fa5a6d50122b92d26a80916a967348fc1b09676966f19e48034b3584ba09e215cd2e5033a0ae41ca4b2984a2065258cc279071a5d0a57bc279073526ee4dd848495d31a24572c5c324a12b7ea809164952f2aa40b68bf702760dc24ddc6af0901180e269958a869f180c5de89bb069d180e4dd8603177903ce44792db0aa103be07780f28d5f12b435787fa824f19e40938a968b0f1fac2c341278cf2049a56dd5f312e9204e9c58ef2836b14149ab881303691fde3fb856c95ab0cfc1a090a4955300547004aa7816e1a42552d36f21c92a7e3c087cc952f466c19991e2950b2fcc5ec8a97005a2fba34acd7b1b2a131c58246078c0e1a5253cd29d24bd29360168d769487) (ReplayFast.packedGroup 6 0xf4aa8847e839710dc16f87fa836b39c4a1b81ca82e30dac0e48bac822b188c270806d111a22f440786210ed213844ac8cd70bae084c26989a90c4613140b889c90902023c17c81150a1e4e8413241158c42188c3b4880f064a175c109848105f21edc08a8c171f550456311848100ee18843b48325078e4ddc2f78671036a4e846788a8529162d7468d8739156a36246b08b010eb2045217cc54f0c0e15ac5c841719392134c45e880f0c421da4270895919ae175c108882319fa085c109832526ee26a431185ef090205c44af8faa82e3134c45e882319fa009434081710f6e06d4a4596b10fea0be24e5cb971b11272623c88b29377047c59482788f5b26ec08f87ad073526ee20b9509072926de04888b293532adc4acc6c714e9245e2e88558916709f401146ffa5b6537c98345db8bb61bfa3a8d4b10ea122b606494ef1be522a6128819504823052134c7c304d10e6640483988dff134c23486ff288213022edc4d308d21fac2ed488d8036008a409c6611c95021e043801a8fef006c09447b983e22db23d4c54b1aad00ae00c802b02d91cee88f86b31fb20c7a320c31f06420094320470b86f60e0467d469d90061ea2335c67922d518de92a91c30a2647422c9c1411e41148e2d984f71cae175c3f78fd089a31fec1af8a6888ff00f4125441f806e2d5a07bc06301ed03be10d80ee860b0c1460243d786c6107a1c8c95f07210e9603f93530805047e08f8522846b19ac14d41ab8476587a0b2c3a52981047e1de93ed023e05945ca868d03e22f1a0b2c11f0b26066c1de804d172a06ac11a80cb03e23454b238129178657d469b8af902ca04f42688a4b0e761f449f68a990c6e59041c487b907ae11fa31bc7d10c0631dc65d8cc3161a331a08fc59303360ef40268119023e2db4385928913fa48fc13c4593854e0ef6270812509c21fdc9f487f709c209e4b23869d102613843fb82350252591c68a89b704f24fb434680cd07120d6c2c987dd0c6e13441de8c6c90271fdc0fa84e111491fde27084851a2a013c11e86688f7326dc11d92f7147d1a76aaf84828c6f0d1c3ee8b350d3a449c7d990671882456a06cd3df0c6e03623d0c53b270902c61ae80b104491e2e6cf86751b35168e6528ca90b4632ba348c73d2bbd07862ac81e10d2222b23a8c51d06e11d063cf87a123251c0e8c5879d23191bbea9583bc8d5f4fb406486550d3f003c649969119551a760078ba489a330742688c688c731864b6c970c8c0730e4a154597a2421da22c9c19b153234dc4e4831b2a751356377963f18f111be52a91b7066242ea236c61f261d0ee616787dd07710f5e2f5938487734bb41eb40b181620ee4320851c883f30ac3fd4391912e26ba15ccd7b1abe0bc46c040b38b2602ca10ec21d043622346a1425f8c1e56c2110cfc106663f5a0dbd4df269a0a743c585968237332c8b440ef843e0524077408591661082036c02100da1054139811b010a097c0db82b9044209a43e08a5e84431cf4b58822117bd0ae63108639294a1c943e187b90d5d06de042811b036e1cf44d441b784be021408d806d082a023c04582730c721c0c38a87b90f861884010847929160adc1508395005e296c9c88435036e03541088213042a4dc423880b684bf046c22c8085064a135420a8085064a046c23c948b08da0e52093d5030c0d0216036841504e6137c20f825f0236008483e808f17fa049c3109773267629d473782130d3a0212093c2db0d624df415c8771024e2564472825485b7187c30991668573156c1df83910ea61d4212fc4df023601b420a827300424fec16d825f0c420e540c4967f0d4e0ae216dc06d082a09cc08d841f09be143c9fd8021011e41f42379365072a59fc3538603296a101c06a8f6105b630bc52246039a460efc3a983908b0f430ca9390ce88df009427d8a32883f01b420a84df019209cc08d846f28325c54047847d072a2fcc4de43bf9996459a1c8cccb22d50a86a458740823701b420a827302360a84301874d071a0e3c1c8847d083e5c5c52f91af09aa08440b5869f0d1a28543e08bbd077e161a34fc4d50d1a1f0434f45878b0e308c60046038542046c1c887031bf2180a381c80f0ba611963e08cd6883f03246f98aeb16f90e4620a839100da022c4f642a1823624441504391823611f2150c11b00da1054045847d13da1a32093c5872cf2300208dc06d082a09cc0108479117a0a841c6838f142a202c1c8812702361d7c16a8b9915d630ea08dc06d082a09cc45e82a1071a0e3c0938479142a0e4403b867106e650cc26993cf02d6046c1e392b9036a181c526411b94ca14146818aef0235049e23c8a150722202cb0487a30e321fd423281272572153c2ac93b7182d049e38c850f128a22a42e28df3036e0354976836b024e0f5c2af42a18542137c74d8f09117a0a8426f8e9b09a60c9466b87b7036a181c5c842a1917a1054338802109be134c9e7880f2c3e16fc5208aeb04220e5438186210542107a381cc1319c91abe2fe86e705a21fdc109944c8d0b0cbc8314603864a1356381868c8543349c3458c750541105620a848488cb245c4fb441589aa1a143018621102611943e087af0f721f0c31084d500da00841c7875f0e22120435786bd082a3afa409c6850c061ebc3dc87c30c42135433887191396134cb0f92e1072a)))) (q (q (ReplayFast.packedGroup 6 0x41e485c800f0f7a3f9c07e90bb0d7203dc086887b215d03de85c87bd1fce03f485d86b9001e092456280f709c242ba07bd0b90f7a3f9c03b80fd21761ae400782491cd203dc848811f181503f60078077049239a43119461082a03f48538475215e1afc07b9091158a07fc1de8687130652a42b344158492105207ec00f01f91ef685c800f017200cc08187bd215202740618841106a22dc23a807f00b6429a45bc00f00ee092485781250d7e2b123ded0b90f7a42ec12484e48f7b22dc85386b9020602e403b824908ea049458342498f7a429483c800f049212947d086b121721b3c43dca4508ea429a124d07901925c7c2528fa120f242e400786b1148a429c23a807727da0922266c05b006e107c12583a910fa15dcbb742a38c261adc94582a2894b41e44788951104242e43de90a508ee429c317847b215e024426683031fce49cc252887a91e342e43de90a508ee429c317847b215e4ebc83c47bd8f7a540243dd0a90fef011cb6b4567a0b21fdc3de856710f611d4852487b806e565443f89530c2618c433c93450af226a22b3c63100b200dcaca887d104201dc85385672c8a0ea23fbc037215e4164318830320f11efe19480068f7b003c83c47b5820a48d20fec05b2ae254c20b8c1fd02e11d060fe8bac8e07267c3a087028f5b2da467442178fda085c2eb81f117291dfe4f193531fe11cd60079011058a462a36ad27b0811142615085088b8b03a43fb45679f4228fc85344b9866240020e5c5471e4d02b605681ca88fb12e423e44bd89760b7c25e450d8ace1fea11dc623022a12120ffc1ff01224fb411d87bf0b8a188c22b84e515865a6474d93c1054e26dc3d6855308260fec56b811f050a3fbc28646a5823e09f22e2c1ff04760a9c2ac4435854e0afa11dc9b7263607fc11d826b812226ec1cd423ba86625120ffc9b7047609440ca87b50f7a26342e28091023e10d4b2c8b4b16a609aca5b81ff0f5910d63e3931b073508ee11d8cb704760244011423b8f7a024421a823b0f5910d63de87c7012210d43d6465f881e102c63d4651807a0db22fdc8f11a4517c63f4835f13ed118e36c95c886fb2024205837d0e6253d450f43a789a624442ed873486331e8429d86d485eb290c2b442c98cbe1dfa0adc00b00f2056a07bc1970eb61942068d59f0ea654ca062c403059254c2003c00721b603148d891b50c6203447e180370631034600380d1236e27b417c40d1874e00f480f8041210601148d3800105ea008400390db236a18c430980c523623bb435b864b12a220849329281059611dc8d5959d08c646b425180ab01a203dc35281e516290e9e00390db236a18c4062831923610bd604882f4863344dc181c00f06324eba17ac0f9000e436c8da86310c263bb47e1803700b201fc419883d24ca256ca4e864d1ca60d1c3a69199023e0e5a062d13705ea46dc30c80c510fa254454391a708ea28ac8da40c5860646b41d382f5236e001c86d927924ca39048d5954f220203148da43a7800e436c166910105960c0c75d91ac86070bd48db91b50d72001c86d86310c320c0c8d38dc9001e588479843038c32003c83f8a8685eb001c86d82f5234e2a1c43e9265060646d41d38fc3023a011c4f6964304ee440404b82cd1c8246aa1d3c631150e21fc4a9887d24ca187c00795972c52569217ac00721b6003c23d91b51f8611d43098631006e01648d595a5074e0bd45224303801e001c86d901f0be2469c23d8fc302060c0a2f8d01f000e436c30f8a8710fe254c8da86312c464d1433291990af227b47c88fc28607016463191b4800f46d489b80070d7246dc35f91b1060617ec80f81031f8611ec8d389ed0be246622fdd137236a001c35c91b706061ac420ac0f9221d001e89b91b50c26003c00385fa849310544594007800e46dc8da9137001e092423d8fc3148a11d48d54249860603e489b91b10212407ca3094b501a9001e18180f9226e46d4309800f10f625948d58a451f86285c8d881091902547480f8041000e256c84191ad110e2f54068824903de490a50bc87b236a44dc007896523562914798496590f60c0c89b84752362043423b8fc290f744dc8da8613001e17ee4b291a6860744dc00783032a02469a2f8d137001e46d443d887f12a611e46e791aa860744dc8da800f1dda17c42fd8a171f8609f4b1080fd18c6047c442888110fe46ac029883b114e254c31f8475010646c40c886bf21060c0c327857705962c4c1388e1f2531285e2fd85f1236a44dc048847b04e646c48cc87690d7e1d6c58b45fb8be244dc8da85fb1f86024423d8a17155917ee89b91b5001e588407e88812356229c23a94a923620b2c35f83028be344dc00793ed153a4fb48da9137001e17c47e182730ed246643ad8ac68be344dc8da800f01fa46ac23a907d0be217ea522c61320ae588251fc61300b6107a519c6b923b128ae35c92cf2355285e35f91b091ef59743e388f693db0244036804b08f611dc8da91b1235618bc89b801b04e6436c26689ed203e2544b6b88212b3a46b24f6c06d275e11ec8d84649ae1a0a8c43f85e30c911d9e86e8766939b1204257848484c7344c13149c995aa303a4d4c059083d256662981fc8f6f317c65582f515751d662fa85ed28a6472a03ac39500ea0e6a39cd3ed173a1a7a192d70508a10be613b801a84cb) (q (ReplayFast.packedGroup 6 0x19ec5c640eb807a18640da40e78a363292066c6310da9027e8bf862f22d901fe00780e5022e033408c80f900fe3eec7dc8fb705861adc7d980eb013e3e8a072c6190c26463a03fc061019a14842fa800f022e03a408c80e5042a086c073823500fe016c02c917121a6088c075827d13062594926893680ff046400780cd01ce08d48c0803701f201fc0a48832846b03a40728297001e045c08c80f9058608d48a883ad01d644b486696e72d860cc4435916120de07bc5e74235858600dc29085f5001e03a40728215043603e435b8a91111208d449b914f218e088c745827c846b4fb474b80eb80c214842fa80e901ca08d4075821504364fb4111808d04fa1a944c1828881cf018407280e9022e039c06685210bea08d414b800f01d6046410a93ed231e0b0c8ab83ad0486016c02c916f21a211cc111808d254e4104352828987ae1eec0ce4243a26603e49688bd315a20ccc8b381ef02d615348c8414980c224644108037019a14842fe85ed0bea194c0748ebb0486003c073811701d6046410a821b01f201fc9688837107a2584473895b0292013c69b812d051245dc36f917108e6156c15e89e321a6088c04686a51306289c94c42bd8bda1d343a991932a86289ca29918b230a143c3d24289806e14842fe85ed0ca603a4073811701ca03e435b8a910c9e19dc030874d001e1e4c38087210d4a334c86a4149923e45a435b86770c9e1e4c380874d0e4245aa066c00f022e03ac0748119042a03e48768489019a271c0a48223295217d4546805b006e222403f86b71066208436f92f322ed052608b8489138e033406b80590c6203e401b861300fe5b9c419883d24ca256c204864d068e1d341bc839706a1035e00780d6819b018454c80e50eba039c08b80eb01d2046410f821b04f209f43528241051203344fe848326d63a2c0a484fb1b621212144c0611532045c24489c7001e03a410f8215043603e433482890062013c5468ffd05b61aac02d8f0b0ae60e92144c27d04f2259474589ae85070c8c96d801f04b721946844217868628aa0cac43d013a209a04bc573298d0186030819504a20a0c04b847b04f2542a0e1c5671526328204bc7ed10b1018610b8061012e3aa40e18289007e02e410b819500c2025c75482bd2b2a21fc4a9962281371d4c3284097832a085c31882890c22105c2098045012e0af4a9a406180c2025e05c8a5a80c3025c030809104b5018620c80611d02026a04bc097012201b420c809b8ff21fb420986cd1be5025e0308217032a0a243088e81012e38b473f8df4812f0a240ca82171b8a28ca030c061082e104c1ca8195042e18c41448a8710fe254c77d406181360654128827704b63a347068097059a018204dc3730505018604d80611de90a0e0ca825105f2096e0ca825104f5085e761819504a2104c3578419082626f20e1c1c3042e0a0c12d833b1c61096e0ca86310512393c14181c3008a4b5c10b887d1c623824932834904b50a0e1418a5b842e070a4e8c80913a1295680a81052301072e37481ca944f1504b4b4857806a064442b48958a9a1c8a32dc65b266a225471c499f80b21d4cbac935309910576b16815c91ef040c086904a83db12bc97941e183da02ac2c69549049212cc2fe81e0913b0714806487983223eca3d6c22d2af90e9602d83a48f43195c43c44f39f062272136cd531b16361c3d68ca484b713cc005825a800309b483a80011f32184c3d080f72a863f6c52a906f08ea133483547a18ea600047cc83a920d61e8428794611fb611d452a906e8f433e64b10887f12a6193c358888312ce56ec93740018c46012c23b8a270f4241d483580f720e21d4c307855d0c5e100c36d895100025a32136c62304da3f6c02788f7133e419c154905a84db02e4160826d1bbe419a52ac1050066588463188850012211c0614a4d8302101a525c753149a41a429586f70c4e095446f895313c64154525823a949b188c83b85ed0c4a03dc3a98a4d20de1adc36784551b3631246c38769071a14546908b7720e1293683b847508f641ac7cc862f075240f453082ad079a1d9cb55905a9497011422486f726fa0954473888714622f548324a458dd256322dcc61508c6389229dca7b0a764e1400a80170b71290e09d805102d928d60f881391cf128ae0208f132a5a2f74442492185422cba432d1c110c9118e4418967110a01041a186d91242118a2e2c54902d5088e2e293a881fb186407e40ad844602b250bc0511e9d1ee610b87b884c7090c13149f7846a4fe23b5c80f0ed517c63fa85f093db0e3400d49a987ee356210ec2110439267eb2184a5a7da12924c1cb1904f9031e1f680c68cbb105c59c444f8c1a113a0d9c65d0365259651a827c91e3011c5f746eb809a1baa45bc02b152d224e5b8827c90f7189444945c394fe170a170ced105c1210610b8b6c87a30f1c1e848238e3257723b5c78319c5135e40a876b1256135a3f2c48710451ef620787ff0e621f92343cc61053518e60288543274102be24f80af0931159e114822b045a2a02252c0910476349a249c1151a4d10563118b5e877b0ef440488031b390ef66b388011ad503de83c800f01ee54048524249aa9216342fe84b30a1658040a041d7a5d2124a08fd4b51ee6513c9c240f781ee12947d040fd813a5c340eb8657058a09942d3863881ef) (ReplayFast.packedGroup 6 0x1d042e68f330ea61384269806d0ed235fa3d2c0e91d611e5e07489fe8f07172c3a9857b278e2ec23b7d5d508c11b1e3638ac28a3f172c28f468f8b92288429897068bf3032400785cd0b961a2c34786b10d9228443b787830bf21364659476f8b9a172426c8cb48edb1454794475dac1a1c3e95e954a8a3f1c3cb0641ff83fe1d743b695591a821a3426d8a5c83ff1db4270875d0d1a1db40ff89990a3e27e20ffc1ff28c1147e3a0876f0a62147c29b89d910e23e54500476f846a275405188e911ba23ec49f88290e821d7434687932ef221c43b789d91f2a4a7c500476f8b9216aa3b6d10f0ebb137c4ff881901921b4a11ad46715362adc11a4755801e20fa3a8c5cd0b965db23a0c0e91d9d13ce27989a08e7317a434c88eb12a654bc32692f928091c363aa8d208a0f52c428e45058f36149c3864321989e042218fc31f2ad20c82126c5070a0908ce119824c847b1fa49f34129994a502404884e1047a04949f6868d00ff01fc094472197060e0468d4595801e0afa234c79700b63fca0c1c73d0d5a4c5c23487d30306165438d47138c324ed4125417182e21c2e06492511be51bae3e8898b0f911b7e19880068cb7417484590891fbe196c84346d5975a08b41158ab8861f5c3c01b830e8d9b0d6c37846bd952a2f842638be880c3018451a424980c209220f0c06103c104e603081388a1b0184286431980c20c62357c06118c11a96030875085eb018417a44d180c21342058c0610161164e030859287af01841eb43b180c20ec234ec0610d791a1e03086ea853f018414f467780c221ea334c06110211476030851c83c701840f1408980c202221cfc061073d19560308ba88403018410045fd80c228a22fcc061141503c603080f08577018415d45f580c228722f1c061247d01c603080708bb301843f044ad80c212b22cac0610b29168e03088c48b13018445f456780c23212290c0612e79050603081408a07018468544fb80c24a22261c0610ff508960308224897b523c27b9708889b0cec07b4425a0d641d47cc80e50999050e0a192ec882f01841908d430f0a007c3fd8d1315650e9602495d086d3344c9e842d392be0a720aad40902a906ae2bc961f17c5055698e815515060e3c0d58b2501aa030452080e902d60de47ed4155871e06ac07481551612348c98e8beb01aa03040a987cd1fb505561698ae3071e06ac074823f279e587c5e080d502d6055426142d3871e06ac2bc823f279e0354b0f80e917c6146c0b585d8835706ac5a140e9801e2b3c20b8b4306d203a41c781ab995a15e45208ca481d3003c1728c7d168605d41b48817089a32ac20b837301922b3c0d58c93074a08c421280e90caa234c128826104e622ec16989bb2eaa22a46564369801e31c400784bd195a32bc1728c7d082e080c1ca8c8906d252645d6436985ca105c25e8395001e32bc1b48348897b01840078caf102e0b9463e841706e6032456781ab14fe0e3c64983a516861134638865527a208c44c9825104c209cc46989bb11761bdc3af876105761c4c6ae876f06165c6c64492df0b450b9606481ab159e0974174821f097a0dc418482e504fe085420b83890d5e0e940078b43192608c4638838d195a0dcc27d8caf07c253ec46988cf116a23043f9964f0296054c6448bad166a0c6c1d69397008e033a27dc2e5101a1db483d9398897b105c567800f071a1d244c04417959e06ac40b8905082d12969ed8d6488e708b45bc444d878e4c9456781ab120a0e9221ecb6306ea2dba20cc70b1371105e9bb83a48827140c5b143a5801e2afa1cccbe50aee2c920d5c2cd0356206c1cbc0c92e8906ae0d5800f0f6d06ae166800f03562eb4567931d141a32bc6568c71264a0fd4644820318fa0e249bb41ab959e0b34a698397001e06ac6578369968632b4638836919ea32a21cbc2cd001e2d0c5678ca529a627c21a4c1bf02d60de462b834886f306fc0aa8b8302ae2d8a0aac15302aa346a1a4c72301ed0bf657e8d68859b1a7c9f689bc83931bd40e4874085470a8c83a42bd9a1a348468c839915c50a8e52580f68513018490142438a5614b407b4235894a0352111d55f25324daa103c13b1cf1074ea568ebb0979042684c8109213608d484b81d31fc20a24b8641d3846a425c1118f9b006e074c144959483a7081c84981d30212090c84d423584463e6c15182352c410a8e111810921363e6c35b887f12a655742f1823512790a5e15194252e190a2643f8953110a20ec43e882104463e6c01b810921361864103909308ea031484a4243855a40bc82f4223840e424c23d8207212611dc84b810921364254ab1810921361adc30c895512c2090c111905e8487081c849804b03a6042484d932f2c863f8211ac00f20cd088e1568f7083a7419c00793ed0212426c65586b921310426833823503a6425c83380c9001e2aec084810d1fc23e6c0238f7f01aa590c1218ae5285e26f20e9d067001e08d455d82231f36040c7f080d5048650bc56789bd089a074c13e4243801e32ac34682fd263a324a11ad3ed094a1f6c39c422388f6424c103c20720cd07563178f8c83a701b49f684a50d1a4c6c39c9066836b01843434149837e0e040a981d50bf104662d38775034208b446b88d110da23344bd81d103a6162c2c4869d269604c433a8844822f2e1c5c48b251506))) (q (ReplayFast.packedGroup 6 0x1d0419284cb04ae1e5c05e847b1bc90c9609c8797017a398c23a8f49049e11ec6f8424f8b96064479c87508273093c05e879708f604e43a0825704bf139c28a84f684af02f40b1c4750f2d04e63cb80bd08f6058c41084750272095c6f84139817a1e5c0b1882104be150c02793850bde4d6c61b847501da1d043a88f4d1e9204f42e5954b0ea604e4442892f0af6149c7ca8f4484bf1e5c05e847b0b9637ac7b6953108ea3d0a0b1c0bd0f2e11ec076874110fa058c6f58f6f259a3b34786416392a221f43cb80bd08f6013c07687410a8604f49c284750c1617bc9ad8c3702c604e47be8c0d1e99058e6f88de50996149c7ca8dec82734b3491c8f1516e6376476a40bd8e8204e405e833504be02f605e824f0272058c01c84db0916140c192804d2dad140e09c8163017a00e426d824f091601340768f770a0a5b5c7aa43258e82186c22888e3127e237447480ed0b920c942d58f5b0f3e028c78c946d1d3d122e09c8163017a00e43a0853701da1d0472f83251ccd058e127813903fe03b43a085c91c2a3cdc796879b02c624ec9b385ae82c707fc70a874101da3cdc09c8f2d1c7a3c8c3cd824f0b92122c2d781bf147a058a245c74101da3cdc09c8f2d1c7a3c8c0ff8e15017a093c4a1888702c628f40f7890c82c71d04410879701da3cdc09c8f2d1c7a3c8c3cd80bd0b9a17243a88f1f095e15646d1876b1b4d02f6127813903fe03b43a080bd1c2a3cdc7968de102c638f43fb8f2282c702f409c85f8817b1d04295848b049e008409c80ed0e8202f47bb8ded0a3e397c02285051eaa02ac51e81ef03b207943e88f110a061e741a081631a55147e09c87970e82010c23c8f450eba3dd205ec0ed0e8202f4022851e817b1d0430d80bc89171d0430d813903fe03b47178e270a6202f605e893f091517e619a8740864b186c192451f8a3e3df226dc7410c3607fc0768e2f1c4e0c9619280bc849f13843cb41398f2e1d0412781390d1e393429785f9023a37840c885cd0b92136c5c985b3171d17e62fc80d5049d1db6791865709211d5605580a90f991a3e3478f95049d1a3e12781390d1e39343dc87968d1f1d0409c876d1e525de448c89770db21a3c7248f328d1f0d0c3a045f98e8203b409c8f37049e07d4780879d03e2393429785f90b824f3c65f45b99b9639540018750827304e412787970f7216e4323c0390086372a2dcc7410a56147cb0688e3125a1a3c6e587410a56010c28f8df083c317342e5857d124e24b441088e30edd04e63cb824f008e07840f8813902cd07860f087410a561e5c23c8e510996398a0f0c7410a561e5c127811d0042011c076814b0086209428f8f7d1eda14147ab81e1175d093e0ff824f1c2914de29b85cb1ea25892282cdfb11ea114a127c1ff0e820114295851f1c5107fe0ff874101da273c32389d90b7221c429380bd128624fc4a0888712c625f412789a50a0a306c4ea8f1713ad191e0ff874101da273c32389f90a561e0c4f346478b7221c429d89990b9a123447f8887109216e4438803d058a3894aa38647140116e63aa89f92be227643e985490b7228023e9d5f113b21454bbc8923110e38941278a012d0a306a3dbc5db1b051d5601f8f3a8e0f3c5c76c4647837e18e22fcc00f1d610e862e685cb074113de2e685cb09ee23bc2fc86471e9117e62e587532a9615ec4c38f4289ef172c414892d2ef215ec3a98f6c83ff07fc076874109ee3cdc23a8f4d1efa552c3078753088113de0ff87410b9a172c2fc863d1e6611ec7a48df100b6118447788ed105224b447c848d1eae1a3c27b850f0a2a149c6d68f6d14f63dd227bd77909ee3db2347c5cb1cc637546c2463d88ea3cca2fcc1ff0e8217e423a84791bc21a3c29785150a4e39347948f2d0c7a00cc79185cd0eaa3ac231ec4af132e18f4087468f8bf211d43a081ff0ea6172c2bd892712325de427b8f288bf31d040ff87530b9617e478f868f0af6249c48c977909ee3d0a347c7410a1e14bc28a85271ca23d0c7a2813d275617bc9ab82c508b232b22fcc7530c2a1104aa545df858a58820ffc7410a5607fc27bc4d3082b17342e485cb1af235ec27b8d7684bf14ac3a041ff8e8200fc412825f1ed903b63a081ff01da1edc20a85df09be1054270806d1c1e172c08a84930d16381429587570cc215ec70e892711d2028a2efc74101da1edc0ff84150bbe198426f81150d15177e3a080ed0f6e07fc20a84df0e8203b43db861b12e200fc34687930d1e3d543e38f070bbe58344738887049d177e3a080ed0a561eda20ac9d3007e279c12fc52b0a3d03b612f81ff13a6188c3a080ed1332027420a85df0ea6279a2efc5cd0b92172c2bd8927125223a44bc80a3092227542ef85e70e0e34ca20ac50f0a5e562450040ed84be188c33084e5082a4fb4406802101da198431184e5234227fa12fc1ff0e8241b423a825f0fa629d4272425f88ea188c2e685c90b9617e470c8f49013a1d4c3ed857b124e24a447489790146124474a85e71a661e4c12f47db8a1e14bcac48e508bf311ec2e685cb0bf2552c323c46100b637c22fcc62311de23b4410892d11f2254405186471d3a198c2fc8ec48c8f18bc30786230b961d4c2bd86470a1e14bc35895891a4e38ea3e9c5cb1eae3cf43a9954b11de24b42bd850f0a5e562472a47cd9d26028c79147b793f2) (q (ReplayFast.packedGroup 6 0x14b471f42b1805600440748797007e02f437b87e30fbe17342828d771b160ac426c8d86841707fc2d987970b9a02cc2698d7683ff1e5c2e685c909a635ea059c05b002214b472a405b8f2e134c05e805b0a9617342e5890f003235e202dc05b0f2e17342e484d31af602cc2e685c91e6a35ea059c16b05c649d202dc05b016602f40fcc85f276e05aa02dc0b30f2e02f42a2805b021f17342e480ed095e35ec00cc5230fd20062076c569193a15aa059c79709a6052c07680bd0a963a1c059805b0d0217345a8871b0dc6307c2b882af196232e42bc8b4481671e5c02d8591016617442e7810f096612c4286410f817a02cc3408591078a1bdc3ef85cd041608143ec85b70b6a35dc5f08d511b020f6cb32405b80b61e5a076c797017a223cac281b101da516400a84d30166127434085ed148a508a076c0bd0f2e223cac281b128b20054374810f26b61d2407680bd111e1ba43cb95850362043c73a935a821f537c269810e836302f42e685c90b96152c2a294df25320c4a087c5cd0b92172c94c8da881db127442f839e80fb15143738c6680331f9c25e4011805603b4008807d021e17342e485db003235ea087ce4d0b9a17242ed8be11af6071c79685b31aee05640ff407d821e016e2e685cb09a635e200cc5b7036208e40fc4011821e03b400c85a1002257f42e685c90b9608e40fc81b108ea134c9db94e91b510066076810f002202f4312805b0a8e370c23a8015003201f416084d30b6e126a160d3cf017a17342e485cb05821c7c95586e505ea286418942c18b9a17242e5871b062602f40d88c830b3d01f605e8dc3002e151c88c85bd14f9016e01585cb08f637b4760800f02062e8c23a8f44802302f423d84750022016c28785470a8201f46e58de51bd63a8c018407d80fa093c134cf1b1e8501f605e86250b92172c7288e631cbe396c3a88dfd11de1b5c496893f0af616bc3a6954480b70044015847508f61734163807d1b963944731875100b6184c31788f3104211a441e895101f21334040864d0af2146a03ec475005601f413483f11e923c140c8861305820cfc20f815b11550fc63a8832591e620f4192426988ea09a447987511e9206443098f911d6509a623a883d04d23d24192c05b159509a6443883d0bbe09a47a681911db509a605e84df04d10546294824e80fb11d423d8df11bca552c47988872b3e374a008c02b08ea02f4312847b07e2151c1638325038a00446f88de51bba552c3e28a4511e6375c44388bd06624acc6fb4011838a02f478d80111e8614cc7824011832210ec127875100b60544479883d00fa02ec00843f188ea11ec01582c7064a071c6f68f451eea06441278159061d0c962e68dcb1ca2398c309846901821332189c4d31b51043e07689f91402043c189802b13b2071c05e85cd0b920c940918bf0864b00ac4ec81c7017a17242e585db02462fd2189c0bd0a8e28046e18017009627a478d88712232255c53e410f940202f408789d9062627a478d8871279e29f2189cb030179043e2d095fe81db02f4087802b01da11d43d241ff8b9a3462076c0bd01da04e69338f1e81db02f4076810fa4ce27e2076c0ed1e66552c47688f9017a2384791810f1e6e137c409410f9e66552c47988870c1a55b2076d267017900c6aa587511be100ae05e80ed1bfe00ac9338e14805707fc0878e19006200ac7118139089203b46ff89d3017a17342e485cb04aa2374474891907e213b42778e0b0bce0034ac280f30922537c94c8e1d095e36a20ffc10f1c3204e40768dff13a602f42e584791c52371c4d188e3125a15ec3a68c970e4500c60768dff017a4c9c2a5802b1c4604e42e685c90b96187c022845111ba238c4748919125a0fc427684ef0af6382c2f3800d0e9a5614248872302d61e14a5795ed1c3900ae05e80ed1bfe151409c810f1c3217242e5802b2a0e05ac01881bf0c3e114446e88e311d224b449f81ff0af6389c3a685af0f261c8a09cc0ed1bfe02f428785250a26389c7118f352a1d043e0768dff017a0c4c47688f9064a143c29285131c4e388c373810f1c3a37ec09c43258626208446e82548627552c71441ff81da37fc4e980bd1bb61b9ca878561021e163c70e8dfb014638bc70286210f821a7436494e0826b1b8409a84f481db38a40ff850f0996238c49683131c4e03b470a89d30b96097c5a083251c31132e0768e15008607fc28784ca862703b470a804303fe143c18980bc899738a419ac61108a10c4e29e8e291c46095e30883131ebd03b60ff850f01d907fe0ff8e2713a6172c29482571c2a010c714861108a2097c4718e19125a15f4192c19108f2371a12bc1ff1c4e14a407641ff93a607fc70a847b08ea371c0208e291c32552c0c888c883ff14b40768e1503fe371c12b8e191c52097e387939c84af11e44e941ff81da385405e85cb1e360644711857d0dce24b4471960f0c2e04e616a8e2e81db274c23d84751b8e093c70c40bd817a07fc09c879701da11ec6e340ed83fe04e405e87971c521d040768e2f0c2a11d43a98e19080649f43a84139817a1e5c07687410b9a013c09c82570a1e11ec9c284750c1629aca0d8dd504be1d4c2978e671cb63944124803718fe18bc02d8e550dfa1e8212bc0bd064a04e43cb87410996095c19a848b88ea394219ac7411b9a24c44438f7884af) (ReplayFast.packedGroup 6 0x14b400881910cca374a008c005001a14b402185cb282e0cd2001c005001a14b401c847900060014006852d005500360028003002202f40068f1f0bfe013c23d8db11bca1504134400d82c627e40028011017a17342e484790c7a378478d803503223ca400685ed0c423cdc018887d110a23a441d808103da00243b6403180b65c3c749833f06621c1c780400d82c600144fc84791bc23c6c79481910c7a00442e5800d0eaa00c4791954f095e27bc9808e931e6e163479685290afa24c4443805b855a5882006c0bd000a3c6c79486e70322172c47d892d0afa1604287800c806300440518e931bf608d479b400d8e9a1c92002c003000a0034500848b1c990036002800d0022079405e9267012900360028011017a172401880ab014e02a44af81ef03e200342cc92671d263c041548ca8806300c400880bd00b60254aa180b388ea175204ac9f91082004202dc031002202f40f781f103361a1c0fc4031800604e405e400d817a1b9c2a2935b000600442b38563027100160018011017a0014373800d009a15149ad805b0062159c04a85631e0a07bc9d040318022013405e85450dce4d6c0188021027a39140174095802202f42a286e726b6013400185cd015602a4a2c85670ac63b7474a88fd1e79016e11c93a0806304f402693a101fe07640f289fd1a6e061c112400d940213845008005002202f40068dcb0622399c04a85a10a7a00c402d40959402134c00282b1082900c642688f51bf500360018e5108f22802002c003000a28047288479000a398c0028dcb0c8e396c2898031001a065c723400d817a17242e589a311ba499448c84ef026a04b47218d43068e0d6c0874005800a004402680bd0b9a17242e58f6d0a2639b412a8a8f11ba23a448c84ef09da04d4006812d0bce3ba496292cb0922561453c97371ead00fe2e5941704a900c62e585130afa17242e58927125a246447184ed0bc21142002c005006221c428980398cca27fa018c00308f23d0c289802b8cca3aca002c011017a17242e5800513d237ac289825511ba24642778135025a00c46eb4005800a00aa018cc8b2b0a06c46a1402b8c2200e422888df12a6238c49f88e7110e237448c8011017202f404a87e30b92081410687d90b961994b108ebd09de13b4005812d0bca3c2c96292cb1cf2192c0df93510b5a0b0c7884005802202f428981e08007172c002802b000600c441088dd007e37ac7b68de7134500fe0018031104223740158011017a00fc4f389e9040e268c5008525027a39e44ec403f840e02cc0ff8151000600ac7318611007d081e001802b0a5a093c12f8df082a3000c01586470062208446e81510c220ac42284151800605420ffc0030056191c018882111ba02f4287853d08a218440a8ce631be205447ba40b3817a07fc0084003800a117400880bd0b9a172c02380b300063db44f38e630dce04742a2935b027a0084a4582070742118422f8e8300a618a4017827101522b940648ec4840f004400180b31cc600147b6802b1042237412a8f950a4a3dd2001c0b3000a02f400188712a262802001c02b2a96208446e80b3000a004405e80031cb609540f0c5251cda3da2001c02b2a96208446e80030a1e0952001c0bd0dce00acaa5882111ba02cc12a85250cfe397c02d82d500060044ad98f76816700ac296825f0c3e09540f088dd0326208477c83a117aa3a0a015c02b002227e4799954b11da23e43aa80b32c6a3782059c02b00223cccaa580051e5202cc7ca83251c9902ce01580bd000a3ca40088f2d016637840a88e4d03ff0134a8340b380563cccaa5801111da23e43aa963513f1018604887f680b7004472a82491cbd00fe00882491f2a16e2001c5cd0b96185c6fd800311d2118446e96de8057004402780bd000a00ac23d8cd510e100ae05e8625000a0044933923b0a1e150472d824f1bd500160028011017a016c28785110a2e00fc0ff81350056499c0308f2c80b7001402d891b11d602cc02d891b11d6081c23d8030840f016c48d88eb2a96279a0ffc91b11d6001405e92670167552c799405b800a17342e485cb1ebe04d427784ed001604b42f286d708ce23cc4778831125a02f42e5857b00b602cc7268a011c86398c23d875b1b96391c6a183a3068e043e2048e36816702f42a689f91db2223c0d8958480b70044645803f802202f4ae68e4c800b17342e485cb0a2600fc27784ed000a043a01fc5cd0b96246c41488eb11c6117c23085dd2ba900ae00880bd13ae081c4ec401180b607fc12b802b002200fc2e685c90b96144c05984ef09da043e00585e10c6a1182059c01103fe095c02d8513005600fc2e685cb123620a447588e31dbe117a02dc1ff04ae02f43cb80b3021e1744105805b0022396c296825f1ed907fe05e87970166043c2e8820b00b61734257847903fe396c6f58191170107fe3cb80b3095e043c00885cd0a2607fc2d98d7684af02f43cb80b3021e1744105805b0056004401f8e511e8614b412b8f48841716342598592821f082c05987970b9a172c2698d77082a043c6bc420b80b60ac400840b380b6004410580b3056314b42928e5e816700ac05988e111d2237452780108167082c02d8011005617247aa8e550166071c2d6893f11c6236a105c1ff0b6a16cc2d0805b002200ac10588e101d223a446e97130562))))) (q (q (q (ReplayFast.packedGroup 6 0x97e33a8bac849f2c94610824e84af08fca678b9e849f15d45f14227848a2f9407493ed2676137c6288819152a089c11f85a10b662f5c5f3840b10060f9451687751da6233c468867112f6289437b86d31c221a4c3978bea848b09145f493ed27f6314454a8bd70b4216cc516880307ca2f9c468877512f61e9c37b950517d64d2c5e042458bb62f8433a824517ae093c59242458bb62f8434b880101d209149638cf517d62a545f386c30f121dd44b7845d0006522c5e6424f8d2e19d4074823107ca00b49ea8a95098a22942d085b31da62f9a124ca8b07d64c84a5d4245975a200433a824f049226544b782452d9a2a52127c3eb1781092633a88010492355c2d0949517ce16cc5f187051781092666494ba848b03a4361810717c108d622a91ca842f1ac40a580e906e60e341c78bcd17ae2c940ba82310a6a234c43088bb033201dc11a96cd042d08d60b58b25179a05d47ea83730e322854b0487a310165ca44a38b730e560d64128961f0b7e2b9c64a8211042a1f2422a8a070721085e592838d179a05d41c78bd70462052c1b980e90a6a234c4308199152a01ec03b88d512de235c48486b10e9a2fb416782350d7a085c5f04235999a134c2e28484842f20249b686970d862a24af28d8d0c1a2a2caa3940f0805083e09d8e1a840f183c10b40658ea601041a18f132b02220c2f289671c91018eaab806500c5070e38d86e7187d05a60e6852920d1051e0748ade827f00dcb63408991ee2952031c063011103ce19c844c81b3003c3c840d799e20a1a066c15307be042205ad24d15ed02c6058813e810b203c6704031804a1c6438e86e90f8a1eec3e187b3048a0214739832301e60eb41fb801f00620da46378395014502163e28d57016a021401180250e320e6a042c7c50f7602149df910c810b02d43e1808500620494a4f8c3c810b1f143dd93bf279e0ff41ce94ed016a009438c850f0f860f1c18486f70d661b541c580ff019a0dcc04240cd8192263c44840b58f86024488687c5004a00c484083f7279e0f1c37b80910d661b541274025819a09143e287bb0f861d6412f86f7279e009405a8091221a035c73986ff0e760fdc11a40d78192035c00d89f32086487488f8d57131d035e04880d70712006a06bc373078e0c240e183fc816b00943fa86e9019a097c2428481116612d405a827901ae0d74b758d7481af39cc1fb8392816b0d6c379936b2c7615b2012c0cd0f761ecc07f802511660d7c05a84d0804b006c07f802506be081a012c7c3012244349e783a50dd2033412287c50f761d64739832325b61bfc39d839d075a0fdc012898f09520e5412440cd84be1f143dd87c30f661ba41228717019a5d5c07f82bb111e39cc19192db0dfe34f41d680250cde098c048910d0d66083c7a08c72819b1f0c3dd8717048a1ba43d987c504be4f3c152874d135a344c12b80c901b205ac432816904d21204131936b068e051c60382db0912271c06680d684d31f0c9e796b306e60f1c18486f70122006c4f6910d071e39cc0e1c6b30385098e191801f25b658ec1a68245090217643048283255219ba12fc7c50f761f0c9df8030828f1c9439f838d0b2d03660a392d30a12036428542578dd20eb4445802504c5093e359824f19262d0c1c08c70849f0c2435980848387070c042c0e9175a2d0c6388c9302a602141a24249893e196a11ac0e90fae2eb46498ca918e20bac652420f82d2301a018c7c500624f3c6ab83fc82432f6c59291bf20c900c601886e90c4a091422540318062005c6d8812101fe1ba4018831b07ee1eec3d98719122211ec23a82b70e96263411a41218dd21f14018831b0276005c1fb83ad0c4a44343dd83c7279e09143fa8417223e2eb4090820f08f608d61ca827a841f03241244121ab8a36c2018c3f7075a0e7488693cf0f2608d4064911f0062571450b84a920ee3f6c82d8659267a49ac551403187ee1ba4312824502420c8c107872508f6587c22b8475042a00c4017423582421ba419187bb01fe0ec41b3847b04f5048637483230c4a1eec37482450da24f3c88683ad223e2eb43129267046a1ba450183f70f8a1eec3d983c7048a37cc1249757024224443ac4249935a324c55d8cab1946131c6c6917d038e41ba11ac3f7075a44343dd87b3078e1ba41228251131a0d9c30480ff25c61a4c0648d13135a447c6498abb18e2317c6558ca32bf2131c179420f875a189488686e9075e1eec3d98245002a083c4c683670c120e7c124420f802a0fdc1078747049e36c423d82350e3209e4576420f802a083c127c9111b61083e12286e90f7618941d68609002a44341d7820f049302dc10a8235ac3e36c2107c39f08f60d7c459420d871a09d2105d50122d200dc389420786ce09da0d4c2cb0352344a102d135066241da001c0030f7907fe001837c83f3000ca1c41ed800620aa0f0c0031b4106c600183ee832f000ca514187800625320b1c00310e505460018876827b000c1074139800620ba09ac00310e904b6001899a821f000c4a540ff8f761ecc26140bd801e510a053c27d04f20aec5ac40a385f209ea04ac045008241a202dc68307a21a1201fc3f3167900e62f18278806301d4459402b871e09f2008c62f219500362ab8209141100162899152800700440018df1000a00342968191007d00460018005001a) (q (ReplayFast.packedGroup 6 0x31c68641718d2e02844368909095657941048c8d292e2b8a08ac085059e028437b801917b6053408a8161880e04220a6c0e916f22e344df8b86822b0ef4074855b0a1e054c08a8d0d029a3492090cb79171a0bc45c34085a79e502406a961f04264dc40cc81610b7e314438c80850bb62904a048171279e04820d9cbdb01d20af40a98b7917162a0c35d8b808243522c1ca8bdb014203a40d98077057a054c09041b3a9160e54074831d024102160cc85bf03661544b0f821326e20584000940900421c743c0808500621a8c1088a41101e4f3c2b084c30cce26ba0d9d61f04264dc40cc8161122216fc23a854101d90666074961f042613e42df8a41279e00642ed895f093606645b981b30a8a499c38c8bdb072a24520d9d61f04264dc4a0480210b7e203c00091cb08aa189a0ccd61f04264dc4a048021122216fc4078001253230dc2a28627239505c6b0f821326e2502401085bf18a22904488880f0f2600040b087190e3a1a8c3c08653010a00c40c682e502e106365ae8395044d05c62ed800117b6089c1ca839b0e9230dc6d2837107ae416c7cc9077055a082a0b0d409004216fc4078001046a3eaa0a6c3870f5a23444bd88d7119a21b4403874d0452156c28783e702e206842d3945b147207449f08a37292a058427386f70df2052c0a684870172154c2aa84f10b9e247447c848d277a233c46088d7004211d422a84570ad60bd4553919502e609fc14a82932ae6507c66d417187ce0e1c3d688d512de235c4848853100e08a400c855b1b2a176c6bd869702e2131427089750d8a2c143218d8d261a2a24af280bb2a5e49dcbad41718032176c6bd8d95070e1eb446b890910a608a40b88b050d2a4c34af2807708ba062e623848082e300646ca83e7070e1eb4468897b114a16840b894bb195105c600c87011a3d0586287855b262224441de8019022a1be41c387ad11a225ec46b88cd10da233c205945b03a24f8451b8775292a0534278891d11f212340c6874f0556129c0874115837e35a46cf8ae12842235c468886d119a25ec6cb89b30b4e0744a2d8a390eea053436c92b719fd00662d9801881c7006c7db40c996ce15dc69640b781d20722040c0411ef60202051c33f068203da045c47b1165005e19d87be800319c43b28021011601b43118001156e0354051849309a622f43638bff15d60b2440784c304c6005c95c841d2aaa097c2df8319264a06cc1b5873f063e2a7c1dc8320802f008457586230592203c26180d51aae175c1088215002e02dc5738171128a19da05bc7c3135e31d40f1401781aa188c9c29589002e05c42f889ae814700040518c270ba5028e3b2808b00da000427286230042058495c84830d1a107412f8aeb2dfa0b24573845901c626ac9c240018eca022c036862314ea314499d84df164e0324aaa823903fa035400087c70b7e4e1400a889706d612a2045c0b70eca022c0518a7501922c4426f8b272e421da49bb81fd04760be46b48b091afe09440cc40b78116314499d8239014629d40648b110ed21f1c2df816b13f5022e05187690eca4ddc0108ab70d1a203c06a88b304be175c2e98211042a006c08a849308f61c2c047808b0d162c445a38661016e272c01740a38c42028c9e781fd0d19028e05186210eca09ec40782690f861f043d780d50bae17d424986c7042208544598813016e4944033801b18e6135c1b58a630316260213dc8bd1166019c34686210eca008483e8a752676206459384ad185234fc10986e905ed05860b09510805300a42bd4269901e1f042e942638e7a097c3a48abc84bf1194346425781d202841b78695146e323c585424fac8610fa0aec84710b6071c0ae4245833e04f446383aa8437086c4ce423f8c320b14132422781d2419210bc44111610436007810d115507fe0b580f683fb20649f6802109be133c90f41ab86ea2cfa0ccccad19da367c16c92fb145902860508399164a02840cc8bad035607f45f641ab814208fc0d5419981422c940cc84df0af22f8c4888bed048a2eb20ccc0e917ae085caf980a1100e2c941c3842911aa25bc46b8909152a176c5f080e10ab627745f486bd03321a5c36193e326da579411986570c86191422e9531013a522c47688eb179a23e42f4877903fd085e0508b2528122fb45d681fd848a15e45f140a197d602844ed84df03fa4fb454a84df2ea62edc06f8bad267608fc5eb8c51164a08bc40a80e917da14e411388cf0b8e226c10b89b505ad085e5d6827f05022f442038eea83fb28543534199952a2fa440480e917c21af450d40a197d65b345cf8be917d6095c5eb8809164a27740748a95049e0dcc1c68535179a234c46b88d502ea22ec484896f014251fc1ab835317ca18cc39985db17c21af49b68a892bca1b0c50d86571582183439c40a197d62c945f4825717ae03a412783730a6a235c48488d310c22e7c1c68bcd02ea2f0454a82170462102c4ee830906160c345e8825f04c62f8c52b857503322f9403d85db17c203849b68a892bca04f405081fc84c71e14b0f87190b7e2444108891710465ce422a8d2684bf2fac5f48257152a2fb4167825f164a095c5eb823101d200b45f085db199a2f942d085751da62f8c2d98be684bf2fa412f8bec849f2fac5f48b2504ae2f5c40a80e91e8e24ac5f28bcd06f6093c5f6868d2292) (ReplayFast.packedGroup 6 0x63405e91830c4a027c03e906f008243348bf94a5004a1d3462696f4813f02bc8bf80bd23060634312807d20de0104309809f1f6e031c0c89151189a4b5c442883b1596020c0ad923b1139027e03e906f008245fc0c6847704e6027c8a081998eb6091a063c0af22fe02f48c1818d0c4a01f48378fb70322009489694c70a52145c8be853322f5009637480250e4d02be06380af04f1031e057848300fa41bc7db8191017a460c0c6854122f604c4287917f0c4a090431f81990c26531ca96912d189a1ba4745835b075e1bc430481a90576031a0ccc27d015f01f483780bd230606342a0917b0262143c8bf809108ee008405782730c2606648a040af817a460c0c6854122f645b42ae807d20de04c42a3917d0a1e45fc31290cd165a3d4c70b86e911de20841a3882912a213c427785e10b06161420191750e9a5d44057821d033a39cc018934e8333064c0fb418d80fa327c8b0906f031a44b40cbc3311995063603e81b322c2327c837804322fe0cd446f895311ce221c24280bd23061ba45ea90cd13c64b5c33c874d189a4cc401890ed21fa0674b5540bd831a02f48bf8753003601f483783431a461874297838d1e26220c231896722f6545c7cb418d9f6e01f4837917f019f06442978206817b01f483786f722821d5c19e8a0e80fb45fc03e80bd0e9a1d4c8c1854d192e225205ec07d017a55548be867103c645fc3098eb724ce460c06794610a8645ec0cb86d9031a5c3c0dd8fb708ee027a0c6c0cf00fa0634896926702764b1450240cf80fa02f40c6912d24ce460caaa917d0ce2078c8bf86131d6e065c806803d00fa02f493391830276188c028917f14624b5caca9141140a2ee43319187041e0eb455080cf05a64f3ca094197910621fc4b3895324de193c32687990f2a076a0c6c07d03c645fc10486130666065a05ec07d03c645fc30980bd23061d4c0c6912d10d6065ea8b897f12f2221c4a9970f08063edc23b916c831b45fc05e91830ea6460403e81e30c26065c2a1854922f645f436c95ab12f2254c201916d031a11dc7db418da2fe02f48c1875303c6460403e81970a9245f42a1917b0db256ac4bc895312fe221c0c692cd2c4213248a890ed041e43320cbca4300f906368bf91830ea645043b48c58817b499c03ec1e322c219e403e80bd21da43f43bb915080fb07f48be916103c6095446f895311c6259c022917f1d6e19c403e918303921d4c315862d24de193c3cc879503f101f60fe81e322c2332c03e912d065e45443e1819680fb01f40f1916122fe095446f89530c2604ecabb85f1219a59e4358820080fb18840f191611996095446f8953008a45fc3099141116606643ad8e5d06520cdc03e8049219a193c314809f225a454412086b102761ba47a58471031907f60f19161199609544738887008a45fc0fe820b228228c419491832b2244b2105d17f22c2078c12a88df12a607f410590cd17aa1212105d161008a184c31889e32cf207243a686b117f6460a0fed16103c6332c33c80bd21fa454499392c910d5078e0fe91610d821494289917d22f6078c0fe86c122c2144c8bd852519ee45f2104d267230507f60fe91830a4e14548be917b0a7645d4aaa917f0c263e5431c900d21fa06fc13241fd8a1e01446d8407d9e06332c8c1833700fa45420f1ce8722ea460432b950f0b06247c46e88e9091e02747ca900c83b718ac31681f8836706cc83741c98dee458436081b5866a1d4cad641b3a2824a848b0415182a2227c16b41999ca6519419a419798a21a320c6cc550b86088a0c5c1a10182065a0b0c16b16f6089a08bc4a902d6089a08ac2cf13e9036e1999134818f5764739878100623f3a059c1db03ce0892011c0c700464a540b097168047031c08a84790166151401140b3818e045423c80b30a96008a059d2991aae0e5406380b3022e4a646ab80db16ba03a44478914822f021400c85db022d05c65bc8b89150636345c041158baa152c98894b5022905862a584790045045e0ce84988167151c05940c782c2021407685c10b42311426281170dee4cec00c85db018d05860b0811729165a1c15b933b010a176c2a2853d0aca355c2ea85d7252a13143f3818d2cc601dc0d980a12bfa321c02396430e8905862b5856f0a7a05da08bc4e10122062a06dc1610ba9008e37b80850032176c011881d1aae4c4496393fb25c2168426280c781425cfc06380db1a4a348468f8ae30cf631c206dc0e902a6036c1f481171b32360458581a102e1045e074811703420f3c4008b071afa05c60708600822f36545828d7b01822c7206dccab195e32a440083ed079d031e08b8b42804702142ed80c719e608e4a5a94d70b824b8426284e1033a1fa43f3817114fa1b9c240845d0ac6008c459839b17b60ef407481990d4a0b4406d81fb12b20f1c05c81c9046606d458441c99ace2bcc6b58d5f1926304458e41b581d2108c11988d7160e2bfc48495e2833303a41ad825d036a42b4b0b83d900b62bc2011c39515b6008a0b8c5c1296a058607684750aa1031e08a8c51018d045608a83731eb22f6a08ac5a1010a0b3c05086f70032053408a815302c104560748d0d1a4a261468f40c7810a0ef416780a10dee03a400c85db022a5b3452f92950e7a1314109856f0ada11742738f5906e6053455882b902e2235c4e88d6b1aca))) (q (ReplayFast.packedGroup 6 0x1894513410786ee004a07cc00f018208ac0e740dd809e047a05fc0c1160e19d4585409f8a322b8a047c78b195901fe26989108027004c1b9937700260dcc03f892b038901fe5ed8013824601fc047840716c603a40918b8d00fe02840478b79284223544b783e700265b3454180b91712200408c80bf170217cc04f8b42817f03a40918b8d00fe02840478b792842235c466886d07ce004cb66973f1506128c2ed8ccd170a16840a780f90b662e1c51b81a10b16041c05f80dd0329046609780a0820f508446b88cd146e06842c582ab017e05f40ca40f98b4201fc0508123171a023c5bc83e700265b34b9f80e90f563b4c3828b870b662e0a047c0132d9a2a0c05c81070be6048c5c68b8900fe055c050401380fe028409180130a1e0d22009cb8b00fe02840918b8d138203a45c1817126222de4a1088d7119a03e40928b810232174c2ea87e70fd6084410a8013097e1304243846b27c22e1c2cd849503ae13fc22a89c5090a023c599411980fe02845c18171262203e40928b810bb62e1454180e902462e345bc942111ae233443683e708e616842d98b870242053451b81a10b163b4c0e884eb0e0202fc2468f6702bd03e603f80a102462e345c1931116f20f9c074942101722e2407c88a5023216cc5c3412589462de40918b8d01722e244e180e9150617cc092417180fe02840918b8d01722e2426284e109a62a0c0abcb810d2e038417d8b42824b038434b88010816508450d936d192208cc46b88cf0c8a190c33980bf121212ac76d8833106a2524222872d021d01fe599802d847200b45bc881d00fe055c2708b55024a2a0a0abc123208a533c5bf8412824b048c5c680b9171201fc2698b810d2e13140168b7916862a2c4b5897b12d2226c33a881d25c22e0c4008b6926462dd413f8a5308662e1c1c78c572e6901fe016931116f100b605c8b8902462e345a1867507ca01fc541802d1702134c2ed8bc480ff048c5a180b90d1a08e404884e100fe0492091d4091686055c5bc80b9279e02841f18123150603041d38170833f02840b581fc82af2ccc0aa937682474f3cb66815716ea1e14050880b01722e24541812300021dac3e484e3170e16845bc8b4303422024504412381421c645b1816b06f2067c0918108833f0f1c3e28a83014202e45a180c11aae33340b84157901600040cf81570b7e1e8c3e441578002067c3b58b8701425b34b9f8b631706028407481571c425d040b580f716de0cb415a82eb16f1067eb668a830142067c40580b9171203a438c8b63170605ac1bc83d302121f146ab8ccd0bae2de45c082111012352c4a788d70b4a24245c387e5151104be0b5812e82470fa45a140b98002487a04fc69701c22a2c2ab80c71719022e0f488b308ee012c010800101161b3c074802503ee0be403381ff013e2c446cd8b09098e35fc4788f5d023e36cc9f3409fa62202e402586252a8636c404f85d3024624449e287eb0976095a0ffc8b308ee000404580e9004a07fc8a4914714b2400a0ffc08b262207dc5ed41e9812207dc07481e924ce2c4413e8c4a83ef07fc23d81f683ff1da40fb8b0314bd07f61bc822683ef1da493381e981d20c7413e8b3283c7355c1cd41db87fe4f3c1fe41d3812203520e4c52d044d07164dc8419087906ee8c9916b1ff2405a053c0a7073506ce17483610449063679790a30a5e484a0adc16b279e2362097c379021104ae0748fb081c701542af40c98a1e36c44ef40c7a79e028205ec4a903fd02be40184271449027ea5a9384812f135465e4081832241da02ac00100aa024423d86cf0c0652d406a86f5195501f6074915680df1864324405781d2009202ac0552b12015423d809100ae249406a405780ae546431287690c7617b402a847708f6024403782af05da074c63588b90d963144465933b053607a427e406f80ae546431287690c7611ec30186cf1989015602b804b1b62015202bc05702d6015c23d804b02124e3c30186cf1599015e02b847b235d015e23b847b0096000498883950c061b3c5ea948b00de01f40848acd279e1c8c02b87dc80fb05ac11e88b680df03246914057a8b2142419083b71705015631d87690bf5009605e9183031a189402a807d00de313401895d90e9a00942a0917b0a1e45fc309805701023edc23b916d0afe58c42014081817a460c0c6862500aa01f40378c4d006257643a682f3228245fc309906f0082015c04b935522da4c0c3bf90cc80df01f483780bd23060634012854122f604c4287917f0c2654b402bc09700fa41bc0c880e2804b025c00d8055012e02f48c1818d0c4a01f4837805722fa14a461280251899015e8bf8fb700fa41bc0c880550c2602f48c1818d0c4a291491d9151189a1d0c8068081115607140ad4055812e45fc05e9183031a189403e906f1d6e44b40978331013e433412080c703663edc05781912e1e01bc28b830f10fa22148bd916d24f204ac41d923b0dce18fca548d391596020c806860905960d1c004805700aa08ac06081c50ca60a2c18a83170ef609120d9d12d018e02f48c1951b0319031e04b850f003602be8bf807d20de2dac7db409fa25a01f4837833122fe010496b88851076027c5878fb6813f006c04bd17f031a01f4837809f219a09e4020847722da02bc896833125ae29dc43e882125aa15dc04b40af815e) (q (ReplayFast.packedGroup 6 0x71409480c707be16d40098575007f00fc3fa87c50e224f3c1e58d63010e15b4432821882531f14992403f8f8a1ec415d803f101610c201fc7190f62202c261873d0f8a5d5c0a182bb0f8207149e7816102522d945b083e3007d058606a842f022d054638c8c9682874f3c0ab87170f62202c26182450e7a0aecbab87c10f8a07143888719279e0f2c0a1827f0cda0a4422d821b02a20fa4094816082a32eb462e865f046a09ec63d8c991936037c0bf81a102c6054449a84e883eb2e9c115413f8d5204fa0f5c753099105760009718807700ec0ae40eb855a03aa06ec0dd2c21077e9e7815b0e460a748798b2b07b106e63568d3e82e33aec0dc4093a156024c83a4149a02e464cb86803d1ff221f4442887f22d6208441d895308ea11ec8b980c51f790506372878d0465032e09d81488193006c064867107f6283488f819d0e460bbc3ea40c987f628343d487228127024c0124071a79e0352031c0e9014a03549e781df03ea00e40f580c90ab2018c24080710157008ca6a80ca80c703549e780a50192018c01c81f50ab215440ef81eb1aae4b8401194d500360e543f487e7165e369410e821f0bf9018e06a803903ea15642a881eb01562734031814102e211f2055c0ab0caa067497941718b7612cc0a040c9814a03540fa803901e2041a031c06304a10296052847b01aa07ac0fa85d4814b03540f581df02e209e42f181f50072013c06493cf0002098c12f8269014a48f4145923b2b9a17ac0d6827127622e82145c17101aa07ac0278269247a07d4a6b8abc82e30a2c06a81f502e10a2e06a81f50072013c0648106851311d40124287aa0245a2141d21b2449024604896328437024445640bf812202fa036c09100d90086010821a8503024421f427b81221b52136c0910be5039e04880e681df0084077426b81220dba134c091051109960488adc84c70244885425f8122590a12bc091144509460108912849f00846a2424781223dfa122c0211a790906048973e847b00844d6423b8122597206ac09101a900be010802e846f0244564423581222ae2119c0210c1108c60488ae28457024458d422981222bca112c09115750086010809189c25154270931109c22294b6689b701221384135853f0e45088e2bc8012843b52fc2ce420ba00a1f1480b4209800a157a103c0e92299002601b810500121ed2101c0e91f6508062df86ea835f06bc3ea41ff81d244ea0fec86f11bd07de0fa81d283d3064400941b9a7be27dc14c81b883cb064408441e38c3e0d520ecc9ed25b50496312812482a310440a841d785b6568c60141cf8c0e041a071c61d01c50736200834f0211071638c8106838700e45ca41ada326067e8c7806520ed0656009815301410636061801282d31cf40e1408181023eea0afc8212d2505566818555020d052601c92ca825304a45df8b1f06f62eea094c12916460dd4590412987020ddc5e540c394c2064406c40098012030a069cf9d06623efa035c06b01a5041e68d81071b0e04a400684c5194a03a49fd80131ac20f740a48d89235e297c05080e702a905260838d8727f635840098381194a03a40948b01001a0654082814928c602820a4c3dd02921684628410782522c0400684c5194a131c6bb85db1b06041c05080e707d24c446b0815f023a36220afc0e914be004c0aac5a1029104762bb8012820f003435884c501d246bc9e78ba10d1a1c8c62b9192801b0474050815f1b0e329462181072d9a039c0068bb31ac10036b668b0107c620240068d8d0b4233346bb410782d2203c9de811d194a310c083815f02d20554b818d610026361c6c48b0101ce36342bb87b71aed05560aa819e82d305a408ec15f1b0e329462180e9031a358401693cf0462362c5d083e5023a4f520c6c1ad1b12057c6528c43279e362c5d0868d038a354c1369045031907166c583f51a361c8c62b83eb23f506b611b94cf1885041e3908d61035a362462d8d3b020e346a0d6c013070a346a0cdc4c72619065611880e92afa235c42985771b064cec2ed82391aee02840708728831b346c1018d3a82fb04a45804169869202820afc0e909be009208ec6971aee134c01240bd812e02f2078c1cd02d24592002c0052299019e078806723b503c608e80492326003c07892130cf2143ca819206823b03cc0789213031a332a078c47b244e03c48c94067812200840be811d21de09cc033411d88ee11ec90c923301c6489c0af80f7232654744a888211c3e04720afd23308ee4864317847b244e01040af417da42606540c6817c832b484c0be850f0cfe481a0bec6652325057e1819192823b3d4c91740f1801e131490d93dc81c71864b7c40d381663f52065c1ad1929027e1c6892a80db027c050406795b229440258067005d00e60f281d9124a057c01c806d04e6032c91e825d0ace134c32e40cb83e25354078839480db00e449281ef03e2079402680cb08f64f3c03680f10bae25743f3824f01a6590cb1c8a9915520f6428780e281e307c46ab40cb84f2057a01cc15f124a07bc0cd81d903ca013406580f1023a04dc01c802e82e3355c206415f83e253540f881e282af0f7c1ee8bac829f16fc0008822829b1f443818cae827f0c1c377412f8682492206bc3ed1365021e29e80d680c7021c031412580625762091c045027d04861148472823f) (ReplayFast.packedGroup 6 0x41dc7dd8035061e4b5c8b8888510b620ec0cf91931596020c74885292316550c23a8088810301040404043808241dc7dd9149031e004a020d077231e010c23b91710c5e010404f9148808341dc8c7804308ee45c45ea90d3008202ec10280af25ae31fc2b98baa8177010c23b9077231e45c40d680410c5e11ec05d874d13da1b6c6a18e73048e1aca05dc625294a2444aec40afa0ee01045ea90d3231e010c23b9171040a44d496b8c7f298e057c43e4043a0ee45a429680430359027e0208198808741dc02192a12291010e00d907700861124139918f0236434c19a8679067e081446f915912a600c44f1874d033a018c359873b0712076a04cc88511ca45a424b960e80ff083c86940338c6203ec080810500660164763849722d210e444c899123b2111c40288dd24ca102412c8175292625b44b988bb027a0dfc099881e80f7072401040118c62004203cc8dd11be24644a996790b0d008604581fe80330d0c113400d880e06bc1ff4003986600346b48003023a358a006c0210172359c00c8cdf1abe1a6c649822901be000c6b1809f1a6a1cdc207881501d2359c1358025001a01e2010c0031ac6027c69a873702fe103c0008815045203a454d8d67192600646af826b01c21a5c009822f004201e66b583bd10720bec0fc80a10eea1292010c22901d24f3c00a876b0142062c6b24019992620540018d631832134c8d7801301420064114807f0b6635ac33d8d64803315d408340038026000c08380790271000e001929909ce00840508229003202146b289a71ad60684a2d89390efa045a03cc0032532139c01080a1002601e40838019010a34346b28d6b01ae24cca2d4079815e0086001818900422054a6b834d27b633c4193838d186500860098d69013a30cc001818909f2170411c807904ba042c1688507049e008403181fa80f3000ca45845d296a13146798d67279e35ac6b487ff0452004c1178cdf0bb6357ca0288a31925000e51d822901d234d4619807919be037c00181bf279e08e40168d6b045e05d42ed933b1abe09ac6b383bd0d3601ec6b48b5d0e6213cc12982fd0032043c6b2884b12d21dd40888113151606c404c803301ce210a04ec579020d01ee03c8cdf0bb6357c34d800304724cec6b3826b279e35aca6a85a108b2343437b82491925000e00180b91acd000e35880030bb609aa001c003010a041c05782231ad1000e050800300f602846b281a1134e08a403c8cdf01be027203dc019015e041a001cd69018234d439886b1077a35ac03c8cdf0d32103c3ba8003025a214405d80f880f334d403c88151ad2203c6b587fd18662a6c08c8d670596156c2ed8d5f04d601ec060cd650032088c083407b8d2e1cc420782290eea000c0c3812d120e22ec05d95e501422b04a64802c80f330cc54d81191ace34d451d822901d201ec0608d650bb6357c13580e115121a5c485890112d202ec05093cf005a35ac11781e11516066c08881a7034a00cc03c8842817708a4070840f147603a409081a10336044409a81e1006602ec0bd80cc818303049ed80a08183004c00c8107037e15e4094409d9a6a343416781ed002501ee54d85db04d603a403d80a1045204640908d5f01c204440608c9280f7176c1148c33005a08bc54d93cf1ad608e497081bf0232359c69a8a3b01d2357c13580e103361a5c088807b00f202749ed85d71aca168417e84590dee05a4686845d04925794421890b034a078209cc5791ad1046642989731ace04649e78d6b0bb6357c13586971516324a08cc119020e0b2c0098d671096240442788bb1a6a156c11485db1abe579456094c9025302bc6b441199096043c0508013003235940d08121109634d4207822902ea04e407080f8821f00646b28d671a6a103ca6b93cf1ad235ac1de87310eea043c34b80f8822f5cec64940f98bb6357a073c1a3034a35246b2878f2c0503360bc8442815f004c5cd80b90a1e033400080a1015e34340ac873d02d6205407382a10ec600540b481cd02de1aa2073c5db04d6359c6af822901421174af289031216219c42a80f91925033600080a1015e34340ac80e90a1e1372057c5a50b5235946b580150ed5021e1c0841b037e02bc0438116815f20541c081bf02ae08b420d8001019e101c09480cd12be046437b80e7015d04660df841b0002033c1c0822d102a04a408c876881cf4a5410882150a1e15142a6859b036e1fc40ae92510d3e157a057c0e9195232bc07380ae8253054c0df81570b4216cc65481a103a22cc4433823711a2287c2108397195504660df8001010e033c074840700020532073c5a7195d033e40a80150401021e0df800102d6033420380150ed603a41b98ca505d632a2006c0150ed2577c0009373007e00347ff80630d2250cc9e7847b029e021c073801315a6031e2ba8ca6810f00543b4803f00c6577c0009373078e03a47c590130416033c7ed400da79e0054a199659098a0004348880b029e1dac0b5829f1a06003201fc01500021f2a00ac015007e355a00ac03f02a20714043803f0002202c06387cf0062175c10887110e2e1c646d88015023206a40ed8b3b2e71046615d808a818f00040a8803f279e1ecc06a80b6810f03a4078403f807e1c649e787c5023100fe00987c5264a4f3c05081c50aea00fc04383e318e100fe2da803e810f)))) (q (q (ReplayFast.packedGroup 6 0x437a807303ce07cc0078009223e53041a5807f02960dcc2a6854500ea007435781730026020c03b80c90382000a041c54d279e02aa03aca6f008a143c19a88dd12321bd40f987350106447a039c001001e002437a94c106e601d406c816b009215342a5816714de04dc02280730856101cae28003101e174c2698793010a1314173844f0d6a0992039c17700e501d600080870fd21d7c37a857100ee01d42eb40878172021c03b80010dea447c039842b02d6101cae2839b0e2a03fc38e8279047a30aa043c0010dea447ca60807f026e285c993895f02d629bc39a850f0a8a584c46e8919010706dc0078009058a40048079587199e402a03ac75f0fea1fbc21580a680e7000488f86f50d5e0f2407f8a4c80cb405c032901280b3000437a86b30062076c0648404809f262400940438172139c23d84772026009480480430aba03b46c7402f8116016403180d5038611d423d804f264a08e403994d70b8207ec64394290ace01d4017407381160164031804f0002070c23a847b270a0a8c08380730a5e4642039c0090a5e456c7de91730586064451f40598172022c0008009004a016403180d5235e52d49e7826d00e6020c02192410f3a4642041c0b9013a366a039c0b903ea323c2bc817c80b3022c03180d50386013c06e9325235e52d42ed89b127ce4a1412687eb097e12ec077847714e60e6a019c3430065014e14b8fda80870004020c6b7001100b601680e90ece00f6006816a805b00f4074802c807b1bd49e78cae805b1d9c004879d0016003409d816d00a206ea006c0b9006a0004016800f001200f441c83dd001a023ca6b80d5080e401405f80a0801b00b40078b11017200b401a8001001e002401e883907ba01040068063185d0036007800d185d01060168035000200f40e1800f00120b1488f86f52a2a1a8201ec0b9103a4b8401a8001005a003c0049377007a1e2c99280630172003c05080bf186900b607480b9006a00040048041192600b4021808f070633648a54043805a00d40208c9329b6535c39f811507e606aa016c0b9006a00040048041192600b404794d7175a021c009402d806a01046498caf07c21c04016915b0b82101a016c0b9006a0104657870100660dcc0008c931956089450f88d3116a052c3f983090e9a143c3818407081a08e401683950cf215dc46185d5186e329a020c035195e02e401a800100124ddc01e808f103a1c04019814b25c2355c05085b3048221a4654403d81720e3c1824035a79e203c2df80011aae1baa019c2bf0ece00cc8b5800100123fe40319016806746443b382bf00020fe400480a514da00cc0128149232100ce05c86b7195500a643c8108801704bc3b9832f000d00260048fbb006645a4005847722e1002e0199169231e01048c98753006a18bc01e850f0a86461436c855d005215ec005968d124d00f60209193007a462c2938106807b463c317804123261d4c01a804322920cecac0803d1c6a4052021c0091f76463c317804123261d4c01a80492d0a51640e1812f0dea2f62020c03300b245a2019c0091f7600d401991930082144ca899184808301048a48033232600d48c78ea10cf20cdc1949159226a0a9c03f40418066464c0048fbb006a544c5ea918f230a434c7fa851304aa010c03f88dd11be44d448c89532a4e04744f14033808a14ac01990d3231e18c40da40338a5600247dd8bd51e064522004c0771166014c80a80e5231e00cc03991930ea60104b1083a9110a45c44238009051101068c7807323261d4c01a803301ca387c8c2821722e211d40399193006a014c37a911f231e4054044899f0082434a039c03300b3499c01a403380a6039401b8077231e00d48b48287123e1bd488f88dd11ce237c410883d12a603148b88059232600cc869808307660ed403980992952224c0468571231502661b183b5051e0b7412e818105760e6a046c5a1006a01fc89a911f02e22d3ca87917714264612039c0730c7e09bc046827105ba0aec7c9842d085614842868668810700dc0729169123e239c41e88dd104201dc8c788df12a603148b8803321a601cc31f803500a60a1c02c919300fe44d488f86f5269a076c8bb9259115e099c137802b0ae2462c2928a13020e15148c24033a2d2014c80a918f006620b203fc6b32b0901668b4891f11be254c0298287223e1bd46e8918f006a036c0f5807e80a701dc01a8053050e010c4594053806a070c04540438072013415394cd1531010610780db046100d68c78053092e01048b490771f764bf44738887006a3de48c9403580a6125c020916920ee4bf4473888700863eec01a950125ae081437480590106576c14281bf03c5020e83b80411f7600d4029849722d24bf446e92650086434c13c966701030f54204405980b2014c02180411f76405435980332b6a434a02cc053008245a40218fbb20ee27848c98081040a1ba404180992c42016435995b4810741dc040833f22b2018c0214081a0ee014c910916880b3014c24b804122d23eecb6190d280a7010c83b80411f7600d48c780e50102020c1a1833f040a464c8ac86e900620494312872714fa1d34287918510ca4d540989171013e215c029805921a60d6c366936b03720aea04fd07701060d0c8c9833f22b2081401881cb2316010c0e380a52029020e0408041231e) (q (ReplayFast.packedGroup 6 0x11fc35c886280e7001c3a991a280cf00541b2806680c3000c00a8061066640fc908865121d101c600280150012070c036c8c31ff21a82034c0032a020164153801d002a01dc008832900b2005ca898069000201b2034c00322523fd4897405981d2007400180152a02292200ec0e90006005403b801d00925164287867900b245ac19d801117aa070c8648c030136401a02cc003003a0124a2c850f0cf204ec00080092b0a222c1ce90f500b24b1480340598c32000c23f93150db9007600080090006007433c8ff901e214b40fb8fda803b01a403180150002002430c8003012a092c44288e500e201a48b3803110fe254c8038297004a11e48ae84030e9a1c8c00080090c32459c001824b10fe254c14b802508f24574201874d110a211c43e926510422f5400e90c900b206fcab7823f1ce22282034c0032a0201a2038c0950ee24df4228406d802a008419491a52036468c3ad86b900dd01a600a8021067241a2032cff91fb501868d1901b0ca2436201ac337006901668ae8e412191013e0f28202809b000c60240478f0e0052022c0e30495010e1668008808329c413c403586720422014c7010df656aa011c3f501a9006e39180bc802b000c6384011825600840088013800619e2008c0210892000403d852b0a4a00448ed80f523ae00847ca8ff92051004603d80210a26143c22480012a26474c31b9513004205ac0f88ff92045003e001805f0d7e0102001c0010006004454c80a9012200440018a9904be0134007800900260b0c01440118006003c00a802f0006573c0084015800600442879675001e08ec07840118036003c0018011086a002400a80428037000c0318035008a000c23d800f05b60a9c04a801b008e018423c823b0012005413b804f020e008c2a880591242292456884511f1a239c317885d20d60cac895404f806a000c022801b04ee003c153847b012a011c23c804f00b2064c834907503aa41aa02cc003054e003c1a88bc904ae0eb437492590a39013e1df804f03263a8489d404f9d4241a2022c045000500d60018035008b018c459403580060a9c00180350022011c0078025012a097c0078009138e0d4435583350eb607f201ac08b0023018c001c0010dea000c01a8a6f001e002416280110a5614942968a6d20224c9c53040119a2229bc7308a61001e00241628ccb1dfa0cec800807f14d9000e01a8a6f001e0024008800314c214b4162804f00b2065c8004011802200d4537816514d90046008800f006a29bc02280090cea0194536852b08a6237c4a986ed29810196007800900062984a60852d020e14f403282c5009d019600780450a5a0cd446f89530cea185c5ea805900f247643278577298e430a008c00f006a29bc022800900ca000ca6080110cea06345ea91d9058a3fa2008c015001e002401a8a6f00ca530400180450e6a149422988df12a6238c49f818d0a4a00245ea8a2f0d6e009423c8011268a1d342d88723037e0072032c00f00121cd4536879b006a05945374035811600d40078009002a004c06180031ffe29b439a80430a4e003403440358116003c004847717aa530423d8025006a01945a782cb058a40247f482b32ac5019600782c5201500d60078025058a40247f490612ac500560328001006a4f3c00a806d1aae033c6918577010a347200ac065000200d49e7880f1aae1bac00a8d23013a01b601a8b6280cb019400093cf01aa1f1437a4065806a4f3c036800f279e035480b80710a1e003c9e780d5202e00d43c98c3500ca404c3848fdb12fa17144728bb1200d01c60b581070a5e3f6a01ac035279e065201ad3cf00e202044af816b18ca00d4000801500e63442040c071001e089c0408329066e418c018810881031654038c00100ea01c45304075a79e001401a816a80e70dcc9bb8bda80d302e45d0405f817232aa02ec0b90501010e05c870c804702e4523401d8046007406a850f0002002400294c114c2016453782c509723a82011c0010012001408f854701aa028423d802500ba0a5c021900e803b143c60180010012001404a801103ae1adc012818501aa2cdc0508013038e054c0a38c2d0ba2008a002c1c3000700140b5854d00be2f54242854d00be2f54146801d2aee0004b7b85450a96143c00180e900122fe459b8679049621f448c9163225203f4a93915f0ab62bd202fc01d00021534287800300be11e414680e900025bdc125887d24ca19e413c8c031f6a4324040836c80bf03a40048c03166e00e614b8024803b15142a6850f0006001400e8bd51f4a03a45a6867900d1001601c8003000900762a68480800b00142a2854b29ae355c1ca929929ae2602002c039279e0004391876101d2535411c93e70b6e499c0f9950f2722041c009800500be0f6400e807f018d017e9e787230ebe03a494c85690ada223c23a8213003a0f64002401d81d200e44f293cf0e461d84554827f003a07cc0ef805f111e02c41dd82df2ead017e00e81f304fe2aa40ef9267279e1c8c3b081dd02b6000c354950f07821fc40008aa90536002472281bf00be06cc2d18183027e5404803823f22bd017e10f834d00be08241979501225100769e794d50e45000e000807f223e1bd403993cf03ce000c5548e450e46056c21b87610ebe0aec14d80ad2dca534427d858904f2285c2508d088007) (ReplayFast.packedGroup 5 0x4c008827d04f2007400f8063002d007e366835b0dd2189401881252bb61c9c3b082bb003e1a24637401d8026004413e827906b6014409d820f28b2008457480b4802f004413e801504f20d6c0008003058e011443e927903b6005c1ce80e9001200cc82d86dd1fb500660008625071e0e2401195d91ce6151c4d44017875a1902009c04d0032005c0028015003a004c0088b3525b603a40018209067e41a40a28184802f013400c8001002a000c00e801300222cd496d8017038600b40748208802f00540238016803b00740264023a94a00fc25b401d8032004413c8e8b0901005e33c89c88027004c00b92db111e00740f9854f039d00865b985f7291a09c4923806a803b004c00b888f0039005e00b804c803b00f400a40178006004c008801d279e005c822825d04ea0834002835d01665454127805d012e2d2200bc011002600740f7828d03e64f3c0df8003002a000400b8005071211b4125888312ce010c1669515168e2fe433c866b005243d40759006803b004c00b838900ea101a009c04d0006004c00080192dee1ba40188011024609e412586cd2b6a21f4442839d075a49e4472801d0e46143c05a802301d2095459b80090dba43d200ec01104f2576c00f86f30dd2096c15d4019911a005e008827c8027004c00b86f302a9005e00882790099004e00980170029004e1218012802f03cc00c8afa8023007400b8003002a01dc0108035000a544c0088337065201548ce8ff5233500d600e8017002a0096074805a8043007400b8015001703a4005401d802e000c00a8077003a00840249459000a143c2a680110cf20cdc1034021802e000c00a80210002015419f8058804303a400e8025002a005c01a80770022000c010867903a6143c9e7872303b20512012c0012dee000c5ad824b110a2394074891f0043005c00a9069067e453200ec01d009251640068014803b005c0018015014601544e48d4f0cf1005e0018015003a11240008025009611ec02b8017000a008419491b300bd005e00e80250096005403b80170022018c074801d004a11ec02b804b0002005400486a1052e014e61891908097012c00a94590a9a0032012c06100c60074029806908f603a4000801500122b44012829709723f6a034c1250062072c23d8a5e80cf0d0c36f405380c20074031847b0002000c00a805300ce017a029c47b000200540048c010066014c012406785060d0c8554061803a0054224802106720004001805988f6024c02f401d800601640248069000a007433c850f2d0a049a00ec001003a01640348071000a11b45ea806700c6000c00a8061154a01cc199903f2422))) (q (ReplayFast.packedGroup 4 0x6c00286130002000c266800f00ae03a423a9172800f006c0028001002a001c074801c800f00340038011004e14040688fc0803b000cb10887f12a6221441d887d104200dc006861300121a8414b80c50c0a015a00dc06303b6005400c8625002209e4000801b04c2050400e8331003e010415d8f92803f0004001805f0126004423a8424803b000c02f8001001a004400e80130d723eba00ec0e9001a07a4831401b802a006400082cd00360cc400e401b801a004400d8fae803b03a40008003002200242128fdb08ea00e200dc00300220b1caca887f12a6003400d8eaf0e9a224c1d4864f22561ae48d4401b800600441639595110a003407480032002418c89881910a5200ea00cc00100c6000c00882c72b2a22044b0800d00ce11bc1e680f70d720ccc7ee806f0e0219f200bc00d0022034a009c00d00223e7a006c04d002e004c008827d04f2003400f8018801b005c9928017002209f400a81bd005609e4001842d08560b841fb83f5001a006a00bc04d002e004413e82790002005400e80cb0042091caed40218026038c017800300260044051820300fa0424027810d068628fc1e1847523cd007600b80130002007431292670046151c05b401d8006004c000801700be0054016807d003a01440069458803b1d9c35c89ea802f) (q (ReplayFast.packedGroup 3 0x221447280070836184c0008015001a0024240896505960c0417f86b91556004cb07965e8013000c00881232b2a22144728613001a29240048ff9001e3e2a00bc007002e3ffc6ab4017800e0044015801500323abc6ab8006801700340058016800f001c00a800d003a002e002800a803b001c00a8017801a0092003c063002e00140038001002a03a400dc00d00da002200bc0630006004400381232b2a22144728001002a006c00b8013066a3fe42968f868037000c00880070246565444288e5002a184c00080e9001f003452480092c1e0192003c063003600140088015000e0ccc00780e91f79003e00a80070666) (ReplayFast.packedGroup 2 0x134008827d00060014000801501d200340294003802a000400680e915a10006000800b002900060038001002e002400280630836184c0018015001a0044146801b2b2a12044408965114e0b2c18082ff0d72302408182208013018c0018011002e048caca8881114e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37832 : (runProg 6 (evenMask 217) (s37832,get4 s37832 0) p37832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3266 63),(R Z6946 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z726 15),(R Z4262 u86 86),(R Z7751 u116 116),(R u15 Z726 15)⟩,⟨(R Z1549 u90 90),(R (R Z5196 u20 20) u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2536 113),Z6038,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3491,Z7105,(R (R Z165 u20 20) u36 36)⟩,⟨Z1025,(R Z4740 u76 76),Z1025,Z1025⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5345 u86 86),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R Z2779 u38 38),(R Z6282 u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z364,Z3680,Z7422,Z364⟩,⟨(R Z1204 u20 20),(R (R Z4869 u38 38) u102 102),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2121,(R Z5518 u90 90),Z2121,Z2121⟩,⟨Z2978,Z6495,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z550 79),Z3854,(R Z7550 u88 88),(R u79 Z550 79)⟩,⟨Z1406,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1406,Z1406⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R Z5795 u38 38) u102 102),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3152 127),(R Z6707 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3318,Z6971,(R u65 Z26 65)⟩,⟨(R u79 Z752 79),(R Z4378 u90 90),Z7828,(R u79 Z752 79)⟩,⟨Z1627,(R (R Z5224 u20 20) u90 90),Z1627,Z1627⟩,⟨(R u113 Z2572 113),Z6078,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3542,Z7133,(R u1 Z212 1)⟩,⟨(R u18 Z1077 18),(R (R Z4770 u20 20) u90 90),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1923,(R Z5372 u86 86),Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6346,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3704,(R Z7486 u116 116),(R Z400 u88 88)⟩,⟨(R Z1283 u90 90),(R Z4908 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2145,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2145,Z2145⟩,⟨(R Z3013 u90 90),Z6538,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z3884,Z7587,(R u15 Z622 15)⟩,⟨Z1464,(R Z5070 u20 20),Z1464,Z1464⟩,⟨Z2348,Z5817,Z2348,Z2348⟩,⟨Z3197,Z6747,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3373,(R Z7006 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4544,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5277 u20 20) u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2645 u116 116),Z6118,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z261,Z3589,Z7305,Z261⟩,⟨(R u18 Z1093 18),(R Z4793 u86 86),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2028 u111 111),(R Z5405 u86 86),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2881,(R Z6387 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z447 65),Z3747,(R Z7505 u88 88),(R u65 Z447 65)⟩,⟨(R u18 Z1306 18),(R (R Z4941 u76 76) u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2170,(R (R Z5623 u38 38) u102 102),Z2170,Z2170⟩,⟨(R u127 Z3056 127),Z6578,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z676,(R (R (R Z4086 u38 38) u76 76) u102 102),Z7646,Z676⟩,⟨Z1496,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1496,Z1496⟩,⟨(R u112 Z2387 112),Z5915,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3220,Z6816,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z7080,(R u1 Z104 1)⟩,⟨Z950,Z4630,Z950,Z950⟩,⟨(R Z1787 u36 36),(R Z5320 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),(R Z6158 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3635,Z7351,(R u15 Z309 15)⟩,⟨Z1174,(R Z4815 u90 90),Z1174,Z1174⟩,⟨(R u112 (R u100 Z2074 100) 112),Z5457,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R u49 Z2932 49),Z6423,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,Z3813,(R Z7524 u88 88),Z484⟩,⟨Z1375,(R (R Z4968 u76 76) u90 90),Z1375,Z1375⟩,⟨Z2229,(R (R Z5718 u38 38) u102 102),Z2229,Z2229⟩,⟨Z3110,Z6631,Z3110,Z3110⟩⟩,⟨⟨Z706,Z4164,Z7695,Z706⟩,⟨Z1513,(R (R Z5157 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u49 Z2511 49),Z5991,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),Z6890,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3273 63),(R Z6950 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R Z4272 u86 86),Z7758,(R u15 Z732 15)⟩,⟨Z1553,(R (R Z5202 u20 20) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2540 113),Z6050,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3498,Z7112,(R u100 Z174 100)⟩,⟨(R Z1045 u17 17),(R Z4749 u76 76),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z1892 u38 38),(R (R (R Z5354 u38 38) u86 86) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2801 u86 86),(R Z6294 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z369,Z3686,Z7434,Z369⟩,⟨Z1235,(R (R Z4874 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2133,(R Z5529 u90 90),Z2133,Z2133⟩,⟨Z2988,Z6507,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z557 79),Z3864,(R (R Z7561 u88 88) u116 116),(R u79 Z557 79)⟩,⟨Z1425,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1425,Z1425⟩,⟨Z2318,(R (R Z5800 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z6716,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z6981,(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R Z4418 u90 90),(R Z7837 u116 116),(R u15 Z759 15)⟩,⟨Z1631,(R Z5236 u20 20),Z1631,Z1631⟩,⟨Z2594,(R Z6091 u116 116),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3551,Z7151,(R u65 Z226 65)⟩,⟨(R u18 Z1081 18),(R Z4777 u20 20),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2001,(R (R (R Z5385 u38 38) u86 86) u102 102),Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R Z6354 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3726,(R Z7491 u88 88),(R Z404 u88 88)⟩,⟨(R u18 Z1290 18),(R (R (R Z4921 u20 20) u76 76) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2149 44),(R Z5569 u90 90),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3017 u90 90),Z6547,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),(R Z3984 u20 20),Z7603,(R u15 Z634 15)⟩,⟨Z1470,(R Z5076 u86 86),Z1470,Z1470⟩,⟨Z2367,Z5823,Z2367,Z2367⟩,⟨Z3201,Z6782,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,(R Z7019 u116 116),(R u65 Z63 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z4594 u38 38) u102 102),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z1712,(R (R (R Z5282 u20 20) u38 38) u102 102),Z1712,Z1712⟩,⟨(R Z2669 u20 20),Z6126,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z273 u38 38),Z3596,(R Z7310 u88 88),(R Z273 u38 38)⟩,⟨Z1100,(R Z4798 u86 86),Z1100,Z1100⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R Z5417 u86 86),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z2899,(R Z6394 u88 88),Z2899,Z2899⟩⟩,⟨⟨Z455,Z3765,(R Z7510 u88 88),Z455⟩,⟨Z1343,(R (R Z4949 u76 76) u86 86),Z1343,Z1343⟩,⟨Z2180,(R (R Z5654 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u127 Z3063 127),(R Z6591 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,(R Z4098 u76 76),Z7669,Z690⟩,⟨Z1501,(R Z5114 u90 90),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5958,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,(R Z6845 u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R Z7085 u88 88),(R u65 Z118 65)⟩,⟨Z964,Z4672,Z964,Z964⟩,⟨(R u100 Z1796 100),(R Z5326 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),Z6166,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3642,Z7361,(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R Z4825 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2084,(R (R Z5474 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R Z6439 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3826,(R Z7529 u88 88),(R Z507 u76 76)⟩,⟨Z1388,(R (R Z4977 u76 76) u90 90),Z1388,Z1388⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z5723 u38 38) u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6659,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z710,(R (R Z4190 u20 20) u86 86),Z7710,Z710⟩,⟨Z1517,(R (R Z5162 u38 38) u102 102),Z1517,Z1517⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6006,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3249 127),(R Z6918 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u127 Z3294 127),(R Z6955 u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z742 79),(R Z4302 u86 86),(R Z7767 u116 116),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5211 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6058,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3517,Z7117,(R u100 Z186 100)⟩,⟨Z1064,(R Z4754 u90 90),Z1064,Z1064⟩,⟨Z1897,(R Z5362 u86 86),Z1897,Z1897⟩,⟨(R (R Z2805 u86 86) u102 102),Z6310,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z377,Z3691,Z7438,Z377⟩,⟨Z1242,Z4888,Z1242,Z1242⟩,⟨(R u44 Z2137 44),(R Z5536 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2992,Z6519,Z2992,Z2992⟩⟩,⟨⟨(R u44 Z580 44),Z3874,(R (R Z7565 u88 88) u116 116),(R u44 Z580 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5030 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2329,(R (R Z5805 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3175,Z6721,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z6985,Z35⟩,⟨(R u15 Z764 15),Z4466,Z7851,(R u15 Z764 15)⟩,⟨(R Z1654 u88 88),(R Z5245 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2598 49),Z6098,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3563,Z7159,(R u65 Z237 65)⟩,⟨Z1085,(R Z4783 u20 20),Z1085,Z1085⟩,⟨Z2006,(R Z5390 u86 86),Z2006,Z2006⟩,⟨Z2859,(R Z6363 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3732,(R Z7497 u88 88),(R u1 Z415 1)⟩,⟨(R u18 Z1296 18),(R (R Z4926 u20 20) u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2153,(R (R Z5589 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R Z6558 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4008,Z7617,(R u79 Z648 79)⟩,⟨Z1480,(R Z5085 u86 86),Z1480,Z1480⟩,⟨(R (R Z2374 u38 38) u48 48),Z5830,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3209,(R Z6794 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z7035 u116 116),(R u65 Z70 65)⟩,⟨Z917,(R (R Z4602 u38 38) u102 102),Z917,Z917⟩,⟨(R Z1736 u36 36),(R Z5300 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6135,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R Z295 u102 102),Z3615,(R (R Z7317 u88 88) u116 116),(R Z295 u102 102)⟩,⟨Z1136,Z4802,Z1136,Z1136⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z5428 u90 90),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R Z2909 u88 88),Z6402,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z466,Z3793,(R Z7515 u88 88),Z466⟩,⟨Z1356,(R Z4954 u76 76),Z1356,Z1356⟩,⟨(R Z2184 u108 108),(R (R Z5672 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u44 Z3079 44),Z6599,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z694,(R Z4124 u20 20),Z7674,Z694⟩,⟨Z1505,(R (R Z5129 u38 38) u102 102),Z1505,Z1505⟩,⟨(R u112 Z2495 112),(R Z5974 u88 88),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3228,(R Z6866 u116 116),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,(R Z7089 u88 88),(R u65 Z129 65)⟩,⟨Z969,Z4730,Z969,Z969⟩,⟨Z1808,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z1808,Z1808⟩,⟨Z2753,Z6242,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),Z3649,(R Z7399 u88 88),(R u79 Z343 79)⟩,⟨Z1190,Z4846,Z1190,Z1190⟩,⟨Z2107,Z5496,Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6450,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3830,(R Z7537 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,(R Z4988 u76 76),Z1393,Z1393⟩,⟨(R Z2241 u111 111),Z5740,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3125 63),Z6670,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z715,(R (R (R Z4218 u20 20) u38 38) u102 102),Z7721,Z715⟩,⟨Z1522,Z5167,Z1522,Z1522⟩,⟨(R u113 Z2528 113),(R Z6019 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z6932 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u112 Z3298 112) 127),Z6960,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),Z4327,Z7796,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5219 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6067,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3531,(R Z7125 u116 116),(R u1 Z199 1)⟩,⟨(R Z1071 u86 86),Z4765,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1918 u102 102),(R Z5367 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2815 63),Z6326,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z383,Z3697,(R Z7450 u116 116),Z383⟩,⟨(R Z1260 u17 17),Z4902,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2141,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2141,Z2141⟩,⟨Z3003,Z6527,Z3003,Z3003⟩⟩,⟨⟨Z586,Z3879,Z7577,Z586⟩,⟨(R Z1445 u76 76),(R Z5055 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2343 u111 111),(R (R Z5810 u38 38) u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3189,(R Z6734 u88 88),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,Z6991,(R u1 Z39 1)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4518 u38 38) u102 102),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5262 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6110,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3574,(R Z7171 u116 116),Z247⟩,⟨(R u18 Z1089 18),(R Z4788 u86 86),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z2016,(R Z5395 u86 86),Z2016,Z2016⟩,⟨Z2872,(R Z6374 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z437 65),Z3741,(R Z7501 u88 88),(R u65 Z437 65)⟩,⟨(R u18 Z1302 18),(R (R Z4935 u20 20) u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2161,Z5606,Z2161,Z2161⟩,⟨(R u127 Z3045 127),Z6566,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4040,(R Z7640 u116 116),(R u79 Z659 79)⟩,⟨Z1490,Z5099,Z1490,Z1490⟩,⟨Z2380,Z5840,Z2380,Z2380⟩,⟨Z3214,(R (R Z6803 u88 88) u116 116),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,Z7067,(R u1 Z91 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4616 u38 38) u102 102),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u100 Z1754 100),(R Z5314 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2707 49),Z6146,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3619,Z7322,(R (R Z299 u86 86) u102 102)⟩,⟨Z1154,Z4810,Z1154,Z1154⟩,⟨(R u112 Z2064 112),Z5440,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2920 49),Z6411,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z478,Z3799,(R Z7520 u88 88),Z478⟩,⟨Z1366,(R Z4964 u76 76),Z1366,Z1366⟩,⟨(R Z2188 u108 108),(R (R Z5679 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3088 44),Z6622,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z702,Z4146,(R Z7685 u116 116),Z702⟩,⟨Z1509,Z5141,Z1509,Z1509⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5982,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u63 Z3235 63),Z6886,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z146,Z3465,(R Z7094 u88 88),Z146⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z4735 u76 76) u86 86),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u100 Z1851 100),(R (R Z5339 u86 86) u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2775,Z6258,Z2775,Z2775⟩⟩,⟨⟨Z353,Z3665,(R Z7404 u88 88),Z353⟩,⟨Z1197,Z4856,Z1197,Z1197⟩,⟨Z2112,(R Z5510 u90 90),Z2112,Z2112⟩,⟨Z2966,(R Z6483 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z524 15),Z3843,(R Z7545 u88 88),(R u15 Z524 15)⟩,⟨Z1398,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1398,Z1398⟩,⟨(R u44 Z2258 44),(R (R Z5790 u38 38) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3136 63),Z6699,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z719,(R Z4250 u20 20),(R Z7731 u116 116),Z719⟩,⟨Z1536,Z5191,Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6026,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6939,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3268 63),(R Z6947 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z727 15),(R Z4266 u86 86),Z7752,(R u15 Z727 15)⟩,⟨(R Z1550 u86 86),(R (R Z5197 u20 20) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2537 113),Z6042,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3493,Z7106,(R (R Z166 u20 20) u36 36)⟩,⟨Z1037,(R (R (R Z4742 u38 38) u76 76) u102 102),Z1037,Z1037⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5349 u86 86),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2781,(R Z6283 u116 116),Z2781,Z2781⟩⟩,⟨⟨Z365,Z3682,Z7423,Z365⟩,⟨(R Z1205 u20 20),(R (R Z4870 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2125,(R Z5519 u90 90),Z2125,Z2125⟩,⟨Z2981,Z6498,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z551 79),Z3858,(R Z7551 u88 88),(R u79 Z551 79)⟩,⟨Z1407,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1407,Z1407⟩,⟨Z2295,(R (R Z5796 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6710,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,Z6976,(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R (R (R Z4386 u38 38) u90 90) u102 102),(R Z7830 u116 116),(R u79 Z754 79)⟩,⟨Z1628,(R (R (R (R Z5226 u20 20) u38 38) u90 90) u102 102),Z1628,Z1628⟩,⟨(R u113 Z2573 113),Z6079,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3543,Z7135,(R u1 Z213 1)⟩,⟨Z1078,(R Z4771 u20 20),Z1078,Z1078⟩,⟨Z1977,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6347,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z401,Z3706,(R Z7487 u116 116),Z401⟩,⟨(R Z1285 u90 90),(R Z4910 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2146,(R (R (R Z5557 u38 38) u90 90) u102 102),Z2146,Z2146⟩,⟨(R Z3014 u90 90),Z6539,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z630 15),Z3885,(R Z7594 u116 116),(R u15 Z630 15)⟩,⟨Z1465,(R Z5071 u20 20),Z1465,Z1465⟩,⟨Z2354,Z5818,Z2354,Z2354⟩,⟨Z3198,(R Z6765 u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,Z7007,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4550,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5278 u20 20) u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z6119,Z2652,Z2652⟩⟩,⟨⟨(R Z270 u38 38),Z3591,(R Z7307 u88 88),(R Z270 u38 38)⟩,⟨(R u18 Z1094 18),(R Z4794 u86 86),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z2029 u111 111),(R Z5409 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2883,(R (R Z6390 u88 88) u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z449 65),Z3749,(R Z7506 u88 88),(R u65 Z449 65)⟩,⟨(R u18 Z1308 18),(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2171,Z5635,Z2171,Z2171⟩,⟨(R u127 Z3057 127),Z6579,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z683,(R (R (R Z4087 u38 38) u76 76) u102 102),Z7648,Z683⟩,⟨Z1497,(R Z5108 u90 90),Z1497,Z1497⟩,⟨(R u112 Z2390 112),(R Z5943 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3221,Z6817,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R Z7082 u88 88),(R u65 Z115 65)⟩,⟨Z951,Z4652,Z951,Z951⟩,⟨(R Z1788 u36 36),(R Z5322 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6159 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3637,Z7352,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R (R Z4817 u38 38) u90 90) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2075 100),Z5458,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2940 113),Z6426,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z492,Z3814,(R Z7525 u88 88),Z492⟩,⟨Z1376,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1376,Z1376⟩,⟨Z2230,(R (R Z5719 u38 38) u102 102),Z2230,Z2230⟩,⟨(R (R Z3118 u108 108) u116 116),Z6639,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z707,Z4168,Z7696,Z707⟩,⟨Z1514,(R (R Z5158 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2514 49),Z5994,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z6891,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3291 127),(R Z6951 u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R (R (R Z4278 u38 38) u86 86) u102 102),Z7764,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5205 u20 20) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6051,Z2541,Z2541⟩⟩,⟨⟨(R u100 Z177 100),Z3500,Z7114,(R u100 Z177 100)⟩,⟨(R Z1046 u17 17),(R Z4751 u20 20),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1893 u38 38),(R Z5356 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6298,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z370,Z3688,Z7435,Z370⟩,⟨Z1236,(R (R Z4875 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2134,(R Z5531 u90 90),Z2134,Z2134⟩,⟨Z2989,Z6510,Z2989,Z2989⟩⟩,⟨⟨(R Z562 u76 76),Z3866,(R Z7562 u88 88),(R Z562 u76 76)⟩,⟨Z1427,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1427,Z1427⟩,⟨Z2319,(R (R Z5801 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R Z6717 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z6982,(R u65 Z31 65)⟩,⟨(R u15 Z760 15),(R Z4420 u90 90),Z7838,(R u15 Z760 15)⟩,⟨Z1644,(R (R (R Z5238 u20 20) u38 38) u102 102),Z1644,Z1644⟩,⟨(R u49 Z2595 49),Z6093,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3553,(R Z7155 u116 116),(R u65 Z227 65)⟩,⟨(R u18 Z1082 18),(R Z4778 u20 20),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2002,(R (R (R Z5387 u38 38) u86 86) u102 102),Z2002,Z2002⟩,⟨(R u127 Z2850 127),(R Z6355 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3727,(R Z7492 u88 88),(R Z405 u88 88)⟩,⟨Z1291,(R (R Z4922 u20 20) u76 76),Z1291,Z1291⟩,⟨(R u44 Z2150 44),(R Z5571 u90 90),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3018,Z6554,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),(R Z3986 u86 86),Z7604,(R u79 Z645 79)⟩,⟨Z1471,(R Z5077 u86 86),Z1471,Z1471⟩,⟨(R (R Z2369 u38 38) u48 48),Z5825,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3202,(R Z6790 u116 116),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3392,Z7020,(R u65 Z65 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R Z4596 u38 38) u102 102),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5283 u20 20) u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6130,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z275,Z3602,(R Z7311 u88 88),Z275⟩,⟨Z1129,(R Z4799 u90 90),Z1129,Z1129⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z5419 u90 90),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R Z2906 u116 116),(R Z6395 u88 88),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z459,Z3767,(R Z7511 u88 88),Z459⟩,⟨Z1349,(R (R Z4950 u76 76) u86 86),Z1349,Z1349⟩,⟨Z2181,Z5656,Z2181,Z2181⟩,⟨Z3068,Z6594,Z3068,Z3068⟩⟩,⟨⟨Z691,(R Z4100 u76 76),(R Z7670 u116 116),Z691⟩,⟨Z1502,Z5116,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5959,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3225,Z6846,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,(R Z7086 u88 88),(R u65 Z126 65)⟩,⟨Z965,Z4686,Z965,Z965⟩,⟨(R u100 Z1797 100),(R (R Z5327 u86 86) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),Z6167,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3644,(R Z7380 u116 116),(R u79 Z335 79)⟩,⟨Z1184,Z4827,Z1184,Z1184⟩,⟨Z2096,(R (R Z5478 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u113 Z2952 113),Z6442,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3827,(R Z7530 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R (R Z4978 u76 76) u90 90),Z1389,Z1389⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z5724 u38 38) u102 102),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6662 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z711,(R Z4194 u20 20),(R Z7715 u116 116),Z711⟩,⟨Z1518,(R (R Z5163 u38 38) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2525 113),Z6007,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6921,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3295 127),(R (R Z6956 u88 88) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),(R Z4304 u86 86),Z7768,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6062,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3519,Z7118,(R Z188 u76 76)⟩,⟨Z1065,Z4757,Z1065,Z1065⟩,⟨Z1911,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1911,Z1911⟩,⟨Z2806,Z6311,Z2806,Z2806⟩⟩,⟨⟨Z378,Z3692,(R Z7441 u116 116),Z378⟩,⟨Z1248,Z4891,Z1248,Z1248⟩,⟨(R u44 Z2138 44),(R Z5539 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2994,(R Z6522 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u44 Z581 44),Z3875,(R Z7566 u88 88),(R u44 Z581 44)⟩,⟨(R Z1442 u90 90),(R Z5031 u76 76),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2330,(R (R Z5806 u38 38) u102 102),Z2330,Z2330⟩,⟨Z3177,(R Z6728 u116 116),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,Z6986,(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4470,(R Z7852 u116 116),(R u15 Z766 15)⟩,⟨Z1655,(R (R (R Z5259 u20 20) u38 38) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2609 49),Z6099,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3564,Z7162,(R u65 Z238 65)⟩,⟨Z1086,(R Z4784 u86 86),Z1086,Z1086⟩,⟨Z2007,(R Z5391 u86 86),Z2007,Z2007⟩,⟨Z2860,(R Z6367 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z423 1),Z3733,(R (R Z7498 u88 88) u116 116),(R u1 Z423 1)⟩,⟨(R u18 Z1297 18),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2154,Z5591,Z2154,Z2154⟩,⟨(R u63 Z3031 63),(R Z6559 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4014 u38 38) u102 102),(R Z7630 u116 116),(R u79 Z656 79)⟩,⟨Z1481,(R Z5086 u86 86),Z1481,Z1481⟩,⟨(R u112 Z2375 112),Z5831,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3210,(R Z6795 u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z88,Z3397,Z7036,Z88⟩,⟨Z934,(R (R Z4604 u38 38) u102 102),Z934,Z934⟩,⟨(R Z1737 u38 38),(R Z5310 u20 20),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z6138,Z2700,Z2700⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3616,(R Z7318 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨Z1141,(R (R Z4804 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z5430 u90 90),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6406,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z471,Z3794,(R Z7516 u88 88),Z471⟩,⟨Z1362,(R Z4955 u76 76),Z1362,Z1362⟩,⟨(R Z2185 u108 108),(R (R Z5673 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3085 44),Z6603,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z695,(R Z4126 u86 86),Z7676,Z695⟩,⟨Z1506,Z5135,Z1506,Z1506⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z5975 u88 88),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨Z3229,Z6867,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R Z7091 u88 88),(R u65 Z130 65)⟩,⟨Z1004,Z4732,Z1004,Z1004⟩,⟨Z1817,(R (R Z5333 u86 86) u90 90),Z1817,Z1817⟩,⟨Z2755,Z6246,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z344 79),Z3651,(R Z7400 u88 88),(R u79 Z344 79)⟩,⟨Z1191,(R (R Z4850 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2108,Z5506,Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6454,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z3831,(R Z7538 u88 88),Z512⟩,⟨Z1394,(R Z4989 u76 76),Z1394,Z1394⟩,⟨(R u44 Z2245 44),Z5750,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3126 63),Z6671,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z716,(R Z4230 u20 20),Z7722,Z716⟩,⟨Z1525,Z5175,Z1525,Z1525⟩,⟨(R u113 Z2529 113),Z6021,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),Z6934,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3299 127),Z6961,(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R (R Z4334 u38 38) u102 102),(R Z7800 u116 116),(R u79 Z748 79)⟩,⟨Z1606,(R Z5220 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6070,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3536,Z7126,(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),Z4766,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1919 u102 102),(R Z5368 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6338 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z390,Z3699,Z7451,Z390⟩,⟨Z1273,Z4903,Z1273,Z1273⟩,⟨Z2142,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2142,Z2142⟩,⟨Z3005,Z6531,Z3005,Z3005⟩⟩,⟨⟨Z618,Z3880,Z7578,Z618⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5057 u20 20) u86 86),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2344 u111 111),(R (R Z5814 u38 38) u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3194,Z6737,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R Z6998 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),(R (R Z4519 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5265 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6111,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z249,Z3575,Z7172,Z249⟩,⟨Z1090,(R (R (R Z4790 u38 38) u86 86) u102 102),Z1090,Z1090⟩,⟨(R Z2024 u111 111),(R Z5400 u86 86),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2875,(R Z6375 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),Z3742,(R Z7502 u88 88),(R u65 Z440 65)⟩,⟨(R u18 Z1303 18),(R (R Z4937 u76 76) u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2167,(R (R Z5618 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u127 Z3049 127),Z6567,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4052 u76 76),Z7641,(R u79 Z660 79)⟩,⟨Z1491,(R Z5102 u90 90),Z1491,Z1491⟩,⟨Z2381,Z5850,Z2381,Z2381⟩,⟨Z3216,(R Z6804 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R Z7068 u88 88),(R u1 Z92 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4618 u38 38) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z1763 u102 102),(R Z5315 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2719 49),Z6147,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3620,Z7331,Z300⟩,⟨Z1167,Z4811,Z1167,Z1167⟩,⟨(R u112 Z2065 112),(R (R Z5445 u38 38) u102 102),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2921 49),Z6414,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z480,Z3800,(R Z7521 u88 88),Z480⟩,⟨Z1369,(R Z4965 u76 76),Z1369,Z1369⟩,⟨Z2189,Z5690,Z2189,Z2189⟩,⟨(R u44 Z3091 44),Z6623,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z703,(R (R Z4154 u38 38) u102 102),Z7687,Z703⟩,⟨Z1510,Z5142,Z1510,Z1510⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z5986,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u63 Z3237 63),(R Z6887 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z152,Z3467,Z7096,Z152⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4736 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u100 Z1857 100),(R Z5341 u86 86),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2776 u38 38),Z6262,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z354,Z3666,(R (R Z7408 u88 88) u116 116),Z354⟩,⟨Z1198,Z4857,Z1198,Z1198⟩,⟨Z2113,(R (R (R Z5512 u38 38) u90 90) u102 102),Z2113,Z2113⟩,⟨Z2972,Z6486,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z529 15),Z3847,(R Z7546 u88 88),(R u15 Z529 15)⟩,⟨Z1400,(R Z5005 u76 76),Z1400,Z1400⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R Z5791 u38 38) u102 102),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u63 Z3137 63),(R Z6702 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z720,(R Z4254 u86 86),Z7732,Z720⟩,⟨Z1542,(R (R Z5193 u20 20) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2533 113),Z6027,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6943 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3269 63),(R Z6948 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R Z4270 u86 86),Z7755,(R u15 Z730 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R (R Z5199 u20 20) u38 38) u86 86) u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2538 113),Z6043,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3495,Z7107,(R (R Z167 u20 20) u36 36)⟩,⟨Z1038,(R Z4744 u76 76),Z1038,Z1038⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5350 u86 86),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2790,Z6286,Z2790,Z2790⟩⟩,⟨⟨Z366,Z3683,Z7432,Z366⟩,⟨(R Z1207 u20 20),(R (R Z4871 u38 38) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2130,(R Z5521 u90 90),Z2130,Z2130⟩,⟨Z2984,Z6499,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z555 79),Z3860,(R Z7555 u88 88),(R u79 Z555 79)⟩,⟨Z1410,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1410,Z1410⟩,⟨Z2300,(R (R Z5797 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6711,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3320,(R Z6979 u116 116),(R u65 Z28 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R (R Z4388 u38 38) u90 90) u102 102),(R Z7831 u116 116),(R (R u79 Z757 79) u111 111)⟩,⟨Z1629,(R (R Z5228 u20 20) u90 90),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6086,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3546,Z7136,(R u65 Z221 65)⟩,⟨Z1079,(R Z4773 u20 20),Z1079,Z1079⟩,⟨Z1978,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6350 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z402 u88 88),Z3708,(R Z7489 u88 88),(R Z402 u88 88)⟩,⟨(R Z1286 u90 90),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2147 44),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3015 u90 90),Z6543,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z631 15),Z3886,Z7595,(R u15 Z631 15)⟩,⟨Z1468,(R Z5073 u86 86),Z1468,Z1468⟩,⟨Z2355,Z5820,Z2355,Z2355⟩,⟨Z3199,Z6777,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3376,(R Z7013 u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4590 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5279 u20 20) u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,Z6122,Z2658,Z2658⟩⟩,⟨⟨(R Z271 u38 38),Z3593,(R Z7308 u88 88),(R Z271 u38 38)⟩,⟨(R u18 Z1095 18),(R Z4796 u86 86),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2030,(R Z5415 u86 86),Z2030,Z2030⟩,⟨Z2884,(R (R Z6391 u88 88) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z450 65),Z3756,(R Z7508 u88 88),(R u65 Z450 65)⟩,⟨Z1311,(R (R Z4944 u76 76) u86 86),Z1311,Z1311⟩,⟨Z2172,Z5640,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z6587,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7649 u116 116),Z688⟩,⟨Z1499,(R Z5109 u90 90),Z1499,Z1499⟩,⟨Z2393,Z5954,Z2393,Z2393⟩,⟨Z3222,Z6829,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R Z7083 u88 88),(R u65 Z116 65)⟩,⟨Z960,Z4656,Z960,Z960⟩,⟨(R Z1789 u36 36),(R Z5324 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),Z6162,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3639,(R Z7359 u116 116),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R Z4819 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u112 Z2076 112),Z5461,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2943 113),Z6434,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z503,Z3817,(R Z7527 u88 88),Z503⟩,⟨Z1381,(R (R Z4973 u76 76) u90 90),Z1381,Z1381⟩,⟨Z2231,(R (R Z5720 u38 38) u102 102),Z2231,Z2231⟩,⟨(R Z3119 u116 116),(R Z6643 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z708,Z4184,Z7703,Z708⟩,⟨Z1515,(R (R Z5159 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u49 Z2515 49),Z5995,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z6899,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3292 127),(R Z6952 u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z739 15),(R (R (R Z4280 u38 38) u86 86) u102 102),Z7765,(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5206 u20 20) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6054,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3505,(R Z7115 u116 116),(R u100 Z180 100)⟩,⟨(R Z1048 u17 17),(R Z4752 u86 86),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z1894 u38 38),(R Z5360 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6302,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z372,Z3689,Z7436,Z372⟩,⟨Z1238,Z4886,Z1238,Z1238⟩,⟨Z2135,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2135,Z2135⟩,⟨Z2990,Z6511,Z2990,Z2990⟩⟩,⟨⟨(R u44 Z569 44),Z3868,(R Z7563 u88 88),(R u44 Z569 44)⟩,⟨Z1429,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1429,Z1429⟩,⟨Z2326,(R (R Z5802 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z6718,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z6983,(R u65 Z32 65)⟩,⟨(R u15 Z761 15),(R (R Z4434 u38 38) u102 102),Z7839,(R u15 Z761 15)⟩,⟨Z1645,(R Z5239 u20 20),Z1645,Z1645⟩,⟨(R u49 Z2596 49),Z6094,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3555,Z7156,(R u65 Z232 65)⟩,⟨(R u18 Z1083 18),(R Z4781 u20 20),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2003,(R (R (R Z5388 u38 38) u86 86) u102 102),Z2003,Z2003⟩,⟨(R u127 Z2852 127),(R Z6358 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3729,(R Z7494 u88 88),Z406⟩,⟨Z1292,(R (R (R Z4923 u20 20) u76 76) u90 90),Z1292,Z1292⟩,⟨(R u44 Z2151 44),(R Z5574 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3019 63),Z6555,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z3988 u86 86),Z7611,(R u79 Z646 79)⟩,⟨Z1478,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1478,Z1478⟩,⟨(R (R Z2370 u38 38) u48 48),Z5826,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3203,Z6791,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3393,Z7032,(R u65 Z66 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z4598 u38 38) u102 102),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5284 u20 20) u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6131,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z284,Z3613,(R Z7313 u88 88),Z284⟩,⟨Z1130,Z4800,Z1130,Z1130⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5420 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6398 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z460,Z3773,(R Z7512 u88 88),Z460⟩,⟨Z1350,(R (R Z4952 u76 76) u90 90),Z1350,Z1350⟩,⟨Z2182,Z5660,Z2182,Z2182⟩,⟨Z3071,Z6595,Z3071,Z3071⟩⟩,⟨⟨Z692,(R Z4116 u76 76),Z7671,Z692⟩,⟨Z1503,(R (R Z5118 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5966,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3226,(R Z6860 u116 116),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,(R Z7087 u88 88),(R u65 Z127 65)⟩,⟨Z966,Z4688,Z966,Z966⟩,⟨(R u100 Z1798 100),(R (R Z5328 u86 86) u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),Z6234,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3645,Z7381,(R u79 Z340 79)⟩,⟨Z1185,Z4835,Z1185,Z1185⟩,⟨Z2104,(R (R Z5479 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6446,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3828,(R Z7532 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,(R Z4980 u76 76),Z1390,Z1390⟩,⟨(R (R Z2238 u108 108) u111 111),Z5726,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6663 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z712,(R (R Z4198 u20 20) u90 90),Z7716,Z712⟩,⟨Z1519,(R (R Z5164 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2526 113),Z6015,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),(R Z6929 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u112 Z3296 112) 127),(R Z6957 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R Z4310 u86 86),(R Z7779 u116 116),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5214 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6063,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z194,Z3524,Z7119,Z194⟩,⟨Z1069,(R (R Z4759 u38 38) u102 102),Z1069,Z1069⟩,⟨Z1912,(R Z5365 u86 86),Z1912,Z1912⟩,⟨(R u63 Z2811 63),Z6315,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z379,Z3694,Z7442,Z379⟩,⟨(R Z1256 u17 17),Z4896,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u44 Z2139 44),(R Z5540 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2997,(R Z6523 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u44 Z583 44),Z3877,Z7567,(R u44 Z583 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5033 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2338,(R (R Z5808 u38 38) u102 102),Z2338,Z2338⟩,⟨Z3183,Z6729,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,(R Z6989 u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R (R Z4478 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1656 u88 88),(R Z5260 u20 20),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),Z6106,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3566,Z7169,(R u65 Z239 65)⟩,⟨(R u18 Z1087 18),(R (R Z4785 u86 86) u90 90),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z2009,(R Z5392 u86 86),Z2009,Z2009⟩,⟨Z2870,(R Z6370 u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z426 1),Z3735,(R Z7499 u88 88),(R u1 Z426 1)⟩,⟨Z1298,(R (R Z4929 u20 20) u76 76),Z1298,Z1298⟩,⟨Z2155,(R (R Z5599 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u63 Z3036 63),Z6562,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4016 u38 38) u102 102),(R Z7631 u116 116),(R u79 Z657 79)⟩,⟨Z1482,(R Z5087 u86 86),Z1482,Z1482⟩,⟨(R u112 Z2377 112),Z5835,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3211,(R Z6796 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,(R Z7054 u88 88),(R u1 Z89 1)⟩,⟨Z935,(R (R Z4610 u38 38) u102 102),Z935,Z935⟩,⟨(R u100 Z1752 100),(R Z5311 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2705 49),Z6139,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3617,(R Z7319 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨Z1142,Z4806,Z1142,Z1142⟩,⟨(R u100 Z2062 100),Z5432,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6407,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨Z472,Z3795,(R Z7518 u88 88),Z472⟩,⟨Z1363,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1363,Z1363⟩,⟨(R Z2186 u108 108),(R (R Z5674 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3086,Z6615,Z3086,Z3086⟩⟩,⟨⟨Z696,(R Z4134 u90 90),Z7677,Z696⟩,⟨Z1507,Z5137,Z1507,Z1507⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z5978,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,⟨(R u63 Z3232 63),(R Z6881 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z139,Z3463,(R (R Z7092 u88 88) u116 116),Z139⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4733 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u100 Z1845 100),(R (R Z5334 u86 86) u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2768,Z6250,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),Z3661,(R Z7401 u88 88),(R u79 Z346 79)⟩,⟨Z1192,Z4852,Z1192,Z1192⟩,⟨Z2109,Z5507,Z2109,Z2109⟩,⟨Z2961,Z6458,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z518 15),Z3832,(R Z7539 u88 88),(R u15 Z518 15)⟩,⟨Z1395,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1395,Z1395⟩,⟨(R u44 Z2246 44),Z5751,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3127 63),(R Z6691 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z717,(R Z4242 u20 20),Z7729,Z717⟩,⟨Z1529,Z5178,Z1529,Z1529⟩,⟨(R u113 Z2530 113),Z6022,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z6935,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u112 Z3300 112) 127),Z6969,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R (R Z4336 u38 38) u102 102),Z7801,(R u79 Z749 79)⟩,⟨Z1617,(R Z5221 u20 20),Z1617,Z1617⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6071,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3539,Z7127,(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),(R (R Z4768 u20 20) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1920 u102 102),(R Z5370 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6339 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z392,Z3701,(R Z7471 u116 116),Z392⟩,⟨Z1274,(R (R Z4905 u76 76) u86 86),Z1274,Z1274⟩,⟨Z2143,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2143,Z2143⟩,⟨Z3008,Z6534,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z619 15),Z3881,Z7582,(R u15 Z619 15)⟩,⟨Z1447,(R Z5062 u20 20),Z1447,Z1447⟩,⟨(R Z2345 u111 111),(R (R Z5815 u38 38) u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3195,Z6738,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3359,Z6999,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R Z4520 u38 38) u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5266 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6114 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z250,Z3578,(R Z7293 u88 88),Z250⟩,⟨Z1091,(R Z4791 u86 86),Z1091,Z1091⟩,⟨(R Z2025 u111 111),(R Z5401 u86 86),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2877,(R Z6379 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),Z3745,(R Z7503 u88 88),(R u65 Z441 65)⟩,⟨Z1304,(R (R (R Z4938 u76 76) u86 86) u90 90),Z1304,Z1304⟩,⟨Z2168,(R (R Z5619 u38 38) u102 102),Z2168,Z2168⟩,⟨(R u127 Z3050 127),Z6571,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,(R (R Z4054 u20 20) u76 76),Z7642,Z669⟩,⟨Z1494,(R Z5103 u90 90),Z1494,Z1494⟩,⟨Z2384,Z5851,Z2384,Z2384⟩,⟨Z3217,(R Z6805 u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,Z7070,(R u1 Z101 1)⟩,⟨Z948,(R (R Z4620 u38 38) u102 102),Z948,Z948⟩,⟨Z1765,(R Z5316 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6154,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3632,Z7332,(R u15 Z305 15)⟩,⟨Z1168,Z4812,Z1168,Z1168⟩,⟨Z2066,Z5451,Z2066,Z2066⟩,⟨(R u49 Z2927 49),Z6415,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z481,Z3810,(R Z7522 u88 88),Z481⟩,⟨Z1370,(R (R Z4966 u76 76) u90 90),Z1370,Z1370⟩,⟨(R u44 Z2191 44),Z5705,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3093,Z6626,Z3093,Z3093⟩⟩,⟨⟨Z704,(R (R Z4155 u38 38) u102 102),Z7690,Z704⟩,⟨Z1511,Z5145,Z1511,Z1511⟩,⟨(R u49 Z2509 49),Z5987,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z6888,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3488,Z7097,(R Z163 u36 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z4737 u76 76) u90 90),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R Z5343 u38 38) u86 86) u102 102),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R Z2777 u38 38),Z6266,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z356,Z3668,(R Z7409 u88 88),Z356⟩,⟨Z1202,Z4858,Z1202,Z1202⟩,⟨Z2115,(R Z5514 u90 90),Z2115,Z2115⟩,⟨Z2975,Z6490,Z2975,Z2975⟩⟩,⟨⟨(R u15 Z530 15),Z3848,(R Z7548 u88 88),(R u15 Z530 15)⟩,⟨Z1401,(R Z5009 u76 76),Z1401,Z1401⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R Z5793 u38 38) u102 102),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u63 Z3140 63),(R Z6703 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z722,(R Z4256 u86 86),(R Z7738 u116 116),Z722⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5194 u20 20) u86 86) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),Z6030,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,Z6944,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3271 63),(R Z6949 u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z731 15),(R Z4271 u86 86),Z7757,(R u15 Z731 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5201 u20 20) u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2539 113),(R Z6046 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z173,Z3496,Z7110,Z173⟩,⟨(R Z1044 u17 17),(R Z4748 u76 76),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1871,(R Z5352 u86 86),Z1871,Z1871⟩,⟨(R Z2800 u102 102),Z6290,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z367,Z3684,Z7433,Z367⟩,⟨(R Z1208 u20 20),(R (R Z4873 u38 38) u102 102),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2131,(R Z5525 u90 90),Z2131,Z2131⟩,⟨Z2986,Z6503,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),Z3861,(R Z7556 u88 88),(R u79 Z556 79)⟩,⟨Z1413,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1413,Z1413⟩,⟨Z2315,(R (R Z5799 u38 38) u102 102),Z2315,Z2315⟩,⟨(R u127 Z3162 127),Z6713,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3321,Z6980,(R u65 Z29 65)⟩,⟨Z758,(R Z4396 u90 90),Z7832,Z758⟩,⟨Z1630,(R (R Z5232 u20 20) u90 90),Z1630,Z1630⟩,⟨(R (R Z2593 u82 82) u116 116),Z6087,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3547,Z7144,(R u65 Z225 65)⟩,⟨Z1080,(R (R (R Z4775 u20 20) u38 38) u102 102),Z1080,Z1080⟩,⟨Z1993,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1993,Z1993⟩,⟨(R u127 Z2847 127),(R Z6353 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3725,(R Z7490 u88 88),(R Z403 u88 88)⟩,⟨Z1287,(R Z4918 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2148 44),(R Z5567 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3016 u90 90),Z6546,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z633 15),(R Z3982 u20 20),Z7596,(R u15 Z633 15)⟩,⟨Z1469,(R (R Z5074 u86 86) u90 90),Z1469,Z1469⟩,⟨Z2358,Z5822,Z2358,Z2358⟩,⟨Z3200,(R Z6779 u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,Z7014,(R u65 Z62 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R Z4592 u38 38) u102 102),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5280 u20 20) u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),Z6123,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3595,(R Z7309 u88 88),(R Z272 u38 38)⟩,⟨Z1096,(R Z4797 u86 86),Z1096,Z1096⟩,⟨Z2040,(R Z5416 u86 86),Z2040,Z2040⟩,⟨Z2888,(R Z6393 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z452 65),Z3763,(R (R Z7509 u88 88) u116 116),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z4945 u76 76) u86 86),Z1341,Z1341⟩,⟨Z2179,Z5650,Z2179,Z2179⟩,⟨(R u127 Z3062 127),(R Z6590 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,(R Z4096 u76 76),Z7651,Z689⟩,⟨Z1500,(R Z5112 u90 90),Z1500,Z1500⟩,⟨(R Z2399 u102 102),Z5955,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3223,Z6837,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R Z7084 u88 88),(R u65 Z117 65)⟩,⟨Z961,Z4668,Z961,Z961⟩,⟨Z1791,(R Z5325 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z6163,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3641,Z7360,(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R Z4823 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z5462,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R Z6438 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3823,(R (R Z7528 u88 88) u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R (R Z4976 u76 76) u90 90),Z1382,Z1382⟩,⟨Z2235,(R (R Z5722 u38 38) u102 102),Z2235,Z2235⟩,⟨(R Z3120 u108 108),Z6647,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z709,Z4186,Z7704,Z709⟩,⟨Z1516,(R (R Z5160 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2518 49),Z6003,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),Z6900,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R u112 Z3293 112) 127),(R Z6953 u88 88),(R u1 Z14 1)⟩,⟨(R u15 Z741 15),(R Z4288 u86 86),(R Z7766 u116 116),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5207 u20 20) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6055,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3506,Z7116,(R u100 Z183 100)⟩,⟨Z1063,Z4753,Z1063,Z1063⟩,⟨(R Z1896 u38 38),(R Z5361 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6306,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z374,Z3690,Z7437,Z374⟩,⟨Z1239,Z4887,Z1239,Z1239⟩,⟨Z2136,(R Z5535 u90 90),Z2136,Z2136⟩,⟨Z2991,Z6518,Z2991,Z2991⟩⟩,⟨⟨Z579,Z3873,(R (R Z7564 u88 88) u116 116),Z579⟩,⟨Z1438,(R Z5029 u76 76),Z1438,Z1438⟩,⟨Z2327,(R (R Z5804 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z6720,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,Z6984,(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R (R Z4436 u38 38) u102 102),Z7842,(R u15 Z763 15)⟩,⟨(R Z1653 u88 88),(R Z5244 u20 20),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2597 49),Z6095,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3561,Z7157,(R u65 Z233 65)⟩,⟨Z1084,(R Z4782 u20 20),Z1084,Z1084⟩,⟨Z2004,(R (R (R Z5389 u38 38) u86 86) u102 102),Z2004,Z2004⟩,⟨Z2855,(R Z6362 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3730,(R Z7495 u88 88),(R u1 Z414 1)⟩,⟨(R u18 Z1293 18),(R (R Z4924 u20 20) u76 76),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 Z2152 44),(R Z5585 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3024 63),(R Z6557 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4006,Z7614,(R u79 Z647 79)⟩,⟨Z1479,(R Z5081 u86 86),Z1479,Z1479⟩,⟨(R Z2371 u48 48),Z5827,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3208,(R Z6793 u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,(R Z7034 u116 116),(R u65 Z68 65)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z4600 u38 38) u102 102),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5295 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6134,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3614,(R Z7314 u88 88),(R Z294 u86 86)⟩,⟨Z1135,Z4801,Z1135,Z1135⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5424 u90 90),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6399 u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨Z465,Z3774,(R Z7513 u88 88),Z465⟩,⟨Z1355,(R Z4953 u76 76),Z1355,Z1355⟩,⟨(R Z2183 u108 108),Z5662,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3074 44),Z6598,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z693,(R Z4118 u76 76),Z7672,Z693⟩,⟨Z1504,Z5127,Z1504,Z1504⟩,⟨(R u112 Z2494 112),Z5970,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3227,Z6861,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,(R Z7088 u88 88),(R u65 Z128 65)⟩,⟨Z967,Z4706,Z967,Z967⟩,⟨(R u100 Z1799 100),(R (R Z5329 u86 86) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2750,(R Z6238 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z341 79),Z3647,Z7397,(R u79 Z341 79)⟩,⟨Z1186,Z4836,Z1186,Z1186⟩,⟨Z2105,Z5491,Z2105,Z2105⟩,⟨(R u113 Z2955 113),Z6447,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3829,(R (R Z7536 u88 88) u116 116),(R Z510 u90 90)⟩,⟨Z1392,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1392,Z1392⟩,⟨(R (R Z2240 u108 108) u111 111),Z5735,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3124,Z6667,Z3124,Z3124⟩⟩,⟨⟨Z714,(R Z4210 u20 20),Z7717,Z714⟩,⟨Z1520,Z5165,Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R Z6018 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z6930,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3297 127),(R Z6958 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R Z4312 u86 86),Z7780,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5216 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6066,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3527,Z7121,(R u1 Z195 1)⟩,⟨(R Z1070 u86 86),Z4761,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1917,(R Z5366 u86 86),Z1917,Z1917⟩,⟨(R u63 Z2814 63),Z6323,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3696,Z7443,Z380⟩,⟨(R Z1259 u17 17),Z4901,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u44 Z2140 44),(R Z5541 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3002,Z6526,Z3002,Z3002⟩⟩,⟨⟨(R u44 Z585 44),Z3878,(R Z7575 u116 116),(R u44 Z585 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5054 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2342 u111 111),(R (R Z5809 u38 38) u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3188,Z6730,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3353,Z6990,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z787 79),Z4510,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1657 u88 88),(R Z5261 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2632 113),Z6107,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3572,(R Z7170 u116 116),Z244⟩,⟨(R u18 Z1088 18),(R Z4786 u86 86),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2015,(R Z5394 u86 86),Z2015,Z2015⟩,⟨Z2871,(R Z6373 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R Z7500 u88 88),(R u65 Z434 65)⟩,⟨(R u18 Z1299 18),(R (R Z4934 u20 20) u76 76),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2156,Z5605,Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z6563,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4038,Z7632,(R u79 Z658 79)⟩,⟨Z1483,(R (R Z5093 u38 38) u102 102),Z1483,Z1483⟩,⟨(R u112 Z2378 112),Z5837,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3212,(R Z6799 u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,Z7057,(R u1 Z90 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z4612 u38 38) u102 102),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u100 Z1753 100),(R (R Z5313 u86 86) u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2706 49),Z6143,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3618,Z7321,(R (R Z298 u86 86) u102 102)⟩,⟨Z1153,Z4807,Z1153,Z1153⟩,⟨(R u100 Z2063 100),Z5436,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2912,Z6410,Z2912,Z2912⟩⟩,⟨⟨Z475,Z3797,(R (R Z7519 u88 88) u116 116),Z475⟩,⟨Z1364,(R Z4963 u76 76),Z1364,Z1364⟩,⟨Z2187,(R (R Z5678 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u44 Z3087 44),(R Z6619 u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z697,Z4142,Z7684,Z697⟩,⟨Z1508,(R (R Z5139 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z5979,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3234 63),Z6883,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R Z7093 u88 88),Z141⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4734 u20 20) u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u100 Z1848 100),(R (R Z5337 u86 86) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2774 u38 38),Z6254,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z349,Z3663,(R Z7402 u88 88),Z349⟩,⟨Z1196,Z4853,Z1196,Z1196⟩,⟨Z2110,(R Z5509 u90 90),Z2110,Z2110⟩,⟨Z2965,(R Z6482 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),Z3842,(R Z7544 u88 88),(R u15 Z519 15)⟩,⟨Z1397,(R Z4999 u76 76),Z1397,Z1397⟩,⟨(R u44 Z2252 44),(R (R Z5789 u38 38) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3128 63),Z6695,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z718,(R Z4246 u20 20),(R Z7730 u116 116),Z718⟩,⟨Z1530,Z5190,Z1530,Z1530⟩,⟨(R u113 Z2531 113),Z6023,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),Z6936,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z6970,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R Z4374 u90 90),(R Z7815 u116 116),(R u79 Z751 79)⟩,⟨Z1624,(R (R Z5222 u20 20) u90 90),Z1624,Z1624⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6075,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3540,Z7131,(R u1 Z211 1)⟩,⟨Z1075,(R Z4769 u20 20),Z1075,Z1075⟩,⟨(R Z1922 u102 102),(R Z5371 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),Z6343,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z394,Z3703,Z7472,Z394⟩,⟨(R Z1282 u90 90),(R (R Z4907 u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2144,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2144,Z2144⟩,⟨Z3012,Z6535,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z621 15),Z3883,Z7586,(R u15 Z621 15)⟩,⟨Z1452,(R (R (R Z5064 u20 20) u38 38) u102 102),Z1452,Z1452⟩,⟨(R Z2347 u111 111),(R (R Z5816 u38 38) u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3196,Z6746,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,Z7000,(R u1 Z42 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4542,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5267 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6115 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z258,Z3579,Z7296,Z258⟩,⟨Z1092,(R Z4792 u86 86),Z1092,Z1092⟩,⟨(R Z2027 u111 111),(R Z5402 u86 86),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2878,(R Z6386 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z446 65),Z3746,(R Z7504 u88 88),(R u65 Z446 65)⟩,⟨(R u18 Z1305 18),(R (R Z4939 u76 76) u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2169,(R (R Z5622 u38 38) u102 102),Z2169,Z2169⟩,⟨(R u127 Z3051 127),Z6575,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,(R (R Z4058 u76 76) u86 86),Z7645,Z671⟩,⟨Z1495,(R Z5104 u90 90),Z1495,Z1495⟩,⟨(R u112 Z2386 112),Z5872,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3218,Z6808,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,Z7071,(R u1 Z103 1)⟩,⟨Z949,Z4626,Z949,Z949⟩,⟨(R Z1786 u36 36),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),Z6155,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3633,Z7343,(R u15 Z308 15)⟩,⟨Z1171,(R Z4813 u90 90),Z1171,Z1171⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R Z5455 u38 38) u102 102),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨(R u49 Z2930 49),Z6418,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z483,Z3811,(R Z7523 u88 88),Z483⟩,⟨Z1371,(R (R Z4967 u76 76) u90 90),Z1371,Z1371⟩,⟨(R u44 Z2192 44),(R (R Z5717 u38 38) u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3101,Z6627,Z3101,Z3101⟩⟩,⟨⟨Z705,(R (R Z4156 u38 38) u102 102),(R Z7694 u116 116),Z705⟩,⟨Z1512,Z5147,Z1512,Z1512⟩,⟨(R u49 Z2510 49),Z5990,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),Z6889,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3489,Z7100,(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,(R Z4738 u76 76),Z1023,Z1023⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5344 u86 86),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2778 u38 38),Z6270,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z359,Z3670,Z7412,Z359⟩,⟨(R Z1203 u20 20),(R (R Z4868 u38 38) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2116,(R Z5515 u90 90),Z2116,Z2116⟩,⟨Z2977,Z6494,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z531 15),Z3849,(R (R Z7549 u88 88) u116 116),(R u15 Z531 15)⟩,⟨Z1404,(R Z5010 u76 76),Z1404,Z1404⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z5794 u38 38) u102 102),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3151 127),(R Z6706 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z723,(R (R Z4258 u86 86) u90 90),Z7739,Z723⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5195 u20 20) u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),Z6031,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),Z6945,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37832 ok37832)
