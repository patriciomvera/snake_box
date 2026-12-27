import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s36306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 114362765934666) (lf 57349)) (node (lf 1319063) (lf 16107462768) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 138550679928886) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 1062972120760156228) (lf 16175145191) (lf 16175145191))) (node (node (lf 92918464454791) (lf 3457359) (lf 8560262131081817030716) (lf 92918464454791)) (node (lf 128104447402121) (lf 927820693713305616) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806795) (lf 8265123247394833252438) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132323242088) (lf 134149546344456) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 44531361882121) (lf 3359103) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664260774) (lf 131948912214040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 747678908379611156) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248985273) (lf 108861583835156) (lf 17248985273) (lf 17248985273))) (node (node (lf 48932092846101) (lf 11275624488) (lf 48932092846101) (lf 48932092846101)) (node (lf 1531963) (lf 11274977320) (lf 1531963) (lf 1531963)) (node (lf 9445746397715736690848) (lf 13154902084) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 909407) (lf 7453367402570055188518) (lf 909407) (lf 909407)))) (node (node (node (lf 1597579) (lf 3162407) (lf 129757942218856) (lf 1597579)) (node (lf 6509830173) (lf 138549404860500) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 9298167921729048674362) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 1062960569982378058) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380184383498) (lf 1008892084880637976) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 53331750412305) (lf 12818907144) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 9002956938666584981512) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233932) (lf 756694357259911184) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 466995) (lf 819740898383806492) (lf 466995) (lf 466995)) (node (lf 48934106603545) (lf 909808494965243924) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615707) (lf 6936804515414115024916) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 1008900885470511148) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 837764092986343468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 15839256684) (lf 1990891) (lf 1990891)) (node (lf 1827007) (lf 6936777505910978658346) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 9002902918560800620594) (lf 10000343173)) (node (lf 827433) (lf 927820693310210064) (lf 827433) (lf 827433)) (node (lf 12175328513094792527882) (lf 1135030259721961536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507057873069) (lf 1062972122102333528) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743115) (lf 3309923) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094009387) (lf 95661806960664) (lf 4094009387) (lf 4094009387)) (node (lf 132506252353681) (lf 1044909887320743944) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846315699) (lf 101164465455116) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 92369915805720) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 1134992876326354972) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 1004403883113906214) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 9002893894868871446548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10477894764999764770828) (lf 1080963977066709046) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8389140541) (lf 963864884029325356) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 1004421476105519154) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 103366441533496) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 7969930289725995352120) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 819734301314039824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1941707) (lf 138552827412566) (lf 1941707) (lf 1941707)) (node (lf 7584210991) (lf 6789149491433807593480) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3408241) (lf 3154239499) (lf 3154239499)) (node (lf 129754989961386) (lf 117653516058648) (lf 129754989961386) (lf 129754989961386)) (node (lf 48933972369477) (lf 860288693293219852) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023655) (lf 9002857861673805905932) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 89620667170844) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8855446047466539712540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 11409285162) (lf 778331) (lf 778331)) (node (lf 17249050861) (lf 6936741474914936373286) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537312397) (lf 5637693504) (lf 10537312397) (lf 10537312397)) (node (lf 1135011022429847708) (lf 119858445107246) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577798375) (lf 1004411581171810364) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 127555966140476) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 9518817189505810874372) (lf 3522845) (lf 115462680232016) (lf 9518817189505810874372)) (node (lf 1269903) (lf 16913031292) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 9298239977124063477814) (lf 1663171) (lf 1663171)) (node (lf 16175145129) (lf 945864779774967878) (lf 16175145129) (lf 16175145129))) (node (node (lf 756683911430455428) (lf 3211601) (lf 7969939303522319876164) (lf 756683911430455428)) (node (lf 127554691580040) (lf 9298167898639304491024) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405666967751) (lf 105013293342740) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132188991568) (lf 8707664918298619166728) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035389081661512728584) (lf 3506559) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1466419) (lf 1080987063388209176) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 9932890132) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248887001) (lf 118757188632596) (lf 17248887001) (lf 17248887001))) (node (node (lf 84628054252200188107210772) (lf 1008898686447255592) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 131952670539816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 14966898758) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 9003056034351061729318) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3162411) (lf 7231952437086679138354) (lf 1089541)) (node (lf 4362346513) (lf 1008923977362178134) (lf 4362346513) (lf 4362346513)) (node (lf 118211393151111) (lf 14630469696) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 1004421478118785104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 102815948431499) (lf 11274616856) (lf 102815948431499) (lf 102815948431499)) (node (lf 1513262256791076880) (lf 860290892048072712) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986896979) (lf 81373255860236) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 89619861864464) (lf 3422724115) (lf 3422724115)) (node (lf 417813) (lf 837755296893321244) (lf 417813) (lf 417813)) (node (lf 1549287205854937112) (lf 1044940126843371540) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16980599027) (lf 7969822183543728963604) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 13087653934) (lf 14698127515) (lf 14698127515)) (node (lf 4362575931) (lf 11543248940) (lf 4362575931) (lf 4362575931)) (node (lf 8929278100447367282850) (lf 16375513183) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 8707709972986590625834) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 9002983983354093436978) (lf 13221666949)) (node (lf 10846928735012546469894) (lf 702640711002193936) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 15772278987) (lf 119860592590926) (lf 15772278987) (lf 15772278987)) (node (lf 16175177957) (lf 5460866824533992112136) (lf 16175177957) (lf 16175177957))) (node (node (lf 95117487743109) (lf 3178857) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477723179) (lf 100059853537304) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026216531) (lf 1098983321566609416) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329415253) (lf 111060070252556) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946361877) (lf 10939269144) (lf 1946361877) (lf 1946361877)) (node (lf 93694038668630720082395158) (lf 119857237147676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980386011) (lf 1004411579695415334) (lf 16980386011) (lf 16980386011)) (node (lf 14020102025499227553852) (lf 7969903248337021779988) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10478020867438799912972) (lf 13087752250) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 1098983324385181746) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 114361557975096) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3162439) (lf 9002956965054864048184) (lf 1122313)) (node (lf 3825541159) (lf 927820693310537744) (lf 3825541159) (lf 3825541159)) (node (lf 15906513093) (lf 131956428636256) (lf 15906513093) (lf 15906513093)) (node (lf 16175194319) (lf 9002758780282980319240) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3539313) (lf 9731956875) (lf 9731956875)) (node (lf 129754989961356) (lf 138546787123224) (lf 129754989961356) (lf 129754989961356)) (node (lf 46734814781461) (lf 891789698409218060) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 7969939272735994298380) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 89620667334684) (lf 3691175955) (lf 3691175955)) (node (lf 4362543159) (lf 94569274638376) (lf 4362543159) (lf 4362543159)) (node (lf 1827035) (lf 909820589593149482) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 108862791794726) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 131952334995520) (lf 270363) (lf 270363)) (node (lf 516151) (lf 9298167915131978907694) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 1062954528037240892) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 111063828348996) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 134154378182736) (lf 1335429)) (node (lf 1564823) (lf 1008919577168183374) (lf 1564823) (lf 1564823)) (node (lf 1459212463387459588) (lf 1008908577555349562) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742795) (lf 1098987173548294214) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3277139) (lf 8707908145663846449220) (lf 1138699)) (node (lf 1400875) (lf 819740897712504856) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 860264503768612872) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 8560117987306438590472) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114908697059465) (lf 10939293760) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602945163411) (lf 774704902110019612) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164807) (lf 860288693830090772) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153056760913527000) (lf 6936777493816350752788) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1269787) (lf 837764099630121004) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 1008898681950863400) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 13960208464) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 107763548586026) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 9002839868166017318962) (lf 4630585349)) (node (lf 15100813469) (lf 1135026963804553306) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 113255335444544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930661) (lf 1099000918584492112) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944059559941) (lf 3440993) (lf 15944059559941) (lf 15944059559941)) (node (lf 129205167055019) (lf 1008898681950502936) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174948559) (lf 891817738707189768) (lf 16174948559) (lf 16174948559)) (node (lf 7718199347) (lf 7748299120674179547148) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 89619862028304) (lf 10134659219) (lf 10134659219)) (node (lf 466965) (lf 8264979100320919928860) (lf 466965) (lf 466965)) (node (lf 12765570287405265141786) (lf 1062972117538930708) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16846315739) (lf 7674692292762348781588) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 13087719478) (lf 14698111115) (lf 14698111115)) (node (lf 4094124077) (lf 1008900880973955116) (lf 4094124077) (lf 4094124077)) (node (lf 7047258181) (lf 860290894866645042) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 107764085456946) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 7969840217733447778360) (lf 4764803079)) (node (lf 96218610196615) (lf 8855139796094808195088) (lf 96218610196615) (lf 96218610196615)) (node (lf 129206509461643) (lf 14362001492) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175177901) (lf 6567707497755597504520) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611021453) (lf 3342697) (lf 11611021453) (lf 11611021453)) (node (lf 7315234829) (lf 1080963973643681816) (lf 7315234829) (lf 7315234829)) (node (lf 133605361377491) (lf 860278797688422412) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549875) (lf 127552744914956) (lf 16980549875) (lf 16980549875))) (node (node (lf 5704425477) (lf 13086916632) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957911) (lf 927827290783072284) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980336797) (lf 1004418176765280294) (lf 16980336797) (lf 16980336797)) (node (lf 16980599029) (lf 7969939277134040809492) (lf 16980599029) (lf 16980599029))) (node (node (lf 103914386186381) (lf 981886984287633466) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399599773) (lf 819750793988456494) (lf 103916399599773) (lf 103916399599773)) (node (lf 7986815079) (lf 882810542673657912) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 129754720993336) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541129293829) (lf 3162443) (lf 9002893916859104002108) (lf 22541129293829)) (node (lf 57728185999399) (lf 1008885487811166224) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906513037) (lf 1080977167783460942) (lf 15906513037) (lf 15906513037)) (node (lf 16040911055) (lf 101164197019656) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 11142112669538808283150) (lf 14630469656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610133) (lf 1004418175020449804) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896681) (lf 9003056020057410568204) (lf 16577896681) (lf 16577896681))) (node (node (lf 12282159239) (lf 981874339434151964) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 9297933724652820332584) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450662480) (lf 1099000916034355242) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 1056891) (lf 129753513033766) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 1335380) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 963870381587300406) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 909834883244310596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424531) (lf 127556503011396) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 134154512400466) (lf 1335431)) (node (lf 1318945) (lf 119857706909780) (lf 1318945) (lf 1318945)) (node (lf 125357547602052) (lf 123157785346106) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846266603) (lf 1004418179181199434) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 3359063) (lf 9002983999846767853648) (lf 5033517067)) (node (lf 32438747488267) (lf 927827290380009496) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125265038) (lf 1004384089891045384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1085498367919587536) (lf 9002893888271801679880) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114909770817673) (lf 119857706909763) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089971177395601554) (lf 783712101364776988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061472918) (lf 882810540257738772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153056760108089528) (lf 7748434233061047418900) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 6107144219) (lf 927836092177694764) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 783720897457799212) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 14497079384) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 118758665027626) (lf 2023647) (lf 2023647)))) (node (node (node (lf 172037) (lf 3457327) (lf 8560136024794692288562) (lf 172037)) (node (lf 1400995) (lf 756683904919994384) (lf 1400995) (lf 1400995)) (node (lf 58829979639883) (lf 1008923970718318656) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314407980) (lf 1062964968028889170) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9887652997286160605194) (lf 3539297) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8633859947400709554314) (lf 11543085080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178595473) (lf 936823495659749384) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662515) (lf 91268860657676) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 1080953530431176720) (lf 12013723795) (lf 12013723795)) (node (lf 958525) (lf 85767544635420) (lf 958525) (lf 958525)) (node (lf 16846119123) (lf 14966636582) (lf 16846119123) (lf 16846119123)) (node (lf 16846119099) (lf 7674728321559367811092) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 963870386754863158) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860077) (lf 119858310889516) (lf 68723570860077) (lf 68723570860077)) (node (lf 893029) (lf 1004411580500721714) (lf 893029) (lf 893029)) (node (lf 2105569) (lf 118759201898546) (lf 2105569) (lf 2105569)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 7748515317645549535288) (lf 10134560903)) (node (lf 100617059360903) (lf 774698305040252944) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906513099) (lf 16912449620) (lf 15906513099) (lf 15906513099)) (node (lf 16980484269) (lf 7969660047360073564168) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 130304812884139) (lf 1080966172666970136) (lf 130304812884139) (lf 130304812884139)) (node (lf 981902380672499858) (lf 9396019212) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896951) (lf 8560090967907697573900) (lf 7986896951) (lf 7986896951))) (node (node (lf 10470203538) (lf 756694358065217564) (lf 10470203538) (lf 10470203538)) (node (lf 100617327796375) (lf 1008892084881096732) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072733) (lf 1062972118746890278) (lf 2072733) (lf 2072733)) (node (lf 16980598973) (lf 9002983966861419020308) (lf 16980598973) (lf 16980598973))) (node (node (lf 10805813397) (lf 1335360) (lf 10805813397) (lf 10805813397)) (node (lf 103916332482716) (lf 963865983540789294) (lf 103916332482716) (lf 103916332482716)) (node (lf 7986798631) (lf 1044940129259290680) (lf 7986798631) (lf 7986798631)) (node (lf 3440907) (lf 111063291478076) (lf 3440907) (lf 3440907)))) (node (node (node (lf 9740061023700435124228) (lf 3293515) (lf 8560226102284798001212) (lf 9740061023700435124228)) (node (lf 7046766601) (lf 119856431841296) (lf 7046766601) (lf 7046766601)) (node (lf 1941645) (lf 1008923970718318676) (lf 1941645) (lf 1941645)) (node (lf 1974385) (lf 114358336749576) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3391869) (lf 13892968591) (lf 13892968591)) (node (lf 131403384971431) (lf 113255335444504) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308436063486509076) (lf 1062954524816015372) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16577798329) (lf 97866467393556) (lf 16577798329) (lf 16577798329))) (node (node (lf 31337759301641) (lf 774711505823563816) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825541145) (lf 102265856147496) (lf 3825541145) (lf 3825541145)) (node (lf 106390194929471083827036192) (lf 12348809272) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007735) (lf 7674674288259443916838) (lf 1007735) (lf 1007735))) (node (node (lf 778263) (lf 14631067738) (lf 778263) (lf 778263)) (node (lf 11806492703664705601568) (lf 12214501430) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160193960349040680) (lf 972885278027612228) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408153) (lf 118760544075846) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 118760812511306) (lf 90117)) (node (lf 1319055) (lf 16107724912) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 1008906378532257846) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 1098986074036666436) (lf 15638257833) (lf 15638257833))) (node (node (lf 92918464454789) (lf 3490127) (lf 8707836083671761879100) (lf 92918464454789)) (node (lf 128105521160329) (lf 9298086833846011674640) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465358) (lf 9298167937122211463254) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 7231925392399170682888) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44532435656717) (lf 3383707) (lf 44532435656717) (lf 44532435656717)) (node (lf 1071961176664260750) (lf 1008923970718318616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003799) (lf 1004393986301149204) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443580633) (lf 111060607123476) (lf 16443580633) (lf 16443580633))) (node (node (lf 48932092846089) (lf 13087604776) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064487979) (lf 117659019165736) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 13154115652) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 7674728331454972461094) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335443) (lf 3227943) (lf 134155988795496) (lf 1335443)) (node (lf 2214797329) (lf 138551552344148) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 13825065024) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 1099000918181838922) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 102816082665643) (lf 1080949679992307736) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843434513) (lf 14966390792) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986913395) (lf 8707836055084459556872) (lf 7986913395) (lf 7986913395))) (node (node (lf 936836693155233928) (lf 774708755769425936) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825623061) (lf 819740899725983772) (lf 3825623061) (lf 3825623061)) (node (lf 53332287348761) (lf 936830092729516052) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 1080958479508570156) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 102266124582956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 15838576735) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 6936804527508742930474) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 7969930286427460468786) (lf 13221568645)) (node (lf 1315106069726691332) (lf 79170474541072) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 12175328519691862294538) (lf 1135039055815114816) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484331) (lf 1062977062656868447) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940491) (lf 3342691) (lf 9731940491) (lf 9731940491)) (node (lf 3020251149) (lf 11677319192) (lf 3020251149) (lf 3020251149)) (node (lf 1080987069898670224) (lf 1062954524547579912) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16309182643) (lf 103363488743436) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 94568939094040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 113260167282716) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 860290894061338662) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227619436) (lf 7748524305053594992660) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478020867438799962132) (lf 1135007172595253302) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35738221912093) (lf 1008900880974118956) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 1044940128856637490) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 107764488110136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 8560226100085774745656) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 100065222246416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663117) (lf 123159932829786) (lf 1663117) (lf 1663117)) (node (lf 7449731119) (lf 6936723444023752441864) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3457393) (lf 5301723147) (lf 5301723147)) (node (lf 129753983303820) (lf 119852807749656) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327403610195) (lf 846753702135431180) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023639) (lf 7748515293456293724172) (lf 2023639) (lf 2023639))) (node (node (lf 1677910023) (lf 10940022812) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 9298239962830412316700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 14966669354) (lf 778327) (lf 778327)) (node (lf 141304224653501) (lf 101166210285606) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684861589) (lf 117658683621440) (lf 12684861589) (lf 12684861589)) (node (lf 138551150084252) (lf 123156980039726) (lf 138551150084252) (lf 138551150084252)) (node (lf 15638257863) (lf 1004418178241675324) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 129754989428796) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 118761215164496) (lf 1106053)) (node (lf 1564827) (lf 113260637093966) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 12482773050) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 1044943972181205062) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92368171745412) (lf 3244369) (lf 8560235113882099269700) (lf 92368171745412)) (node (lf 1044936279962468488) (lf 9298239956233342550032) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858267791) (lf 107764958093380) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107241) (lf 9002812823478508863496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389081661512712200) (lf 3539327) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 3959873587) (lf 1135030259721961496) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 14966489108) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248886969) (lf 127553281785876) (lf 17248886969) (lf 17248886969))) (node (node (lf 84628054252196339615170568) (lf 1080956280485314600) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 138549740404776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 13557555274) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 97867943788586) (lf 2105567) (lf 2105567)))) (node (node (node (lf 872488965) (lf 3244331) (lf 7674674294856513683506) (lf 872488965)) (node (lf 6509830161) (lf 1080981569252753494) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173319) (lf 15033172032) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941613) (lf 1062963868517261392) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 927833887449874456) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513271052884099088) (lf 1004406080123928584) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986896947) (lf 6567707499954620760076) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 10939924496) (lf 5570207763) (lf 5570207763)) (node (lf 958515) (lf 102265050841116) (lf 958515) (lf 958515)) (node (lf 15101272279) (lf 1044916484390510612) (lf 15101272279) (lf 15101272279)) (node (lf 16980599019) (lf 8707691946493453205524) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 837769597188259894) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 94563637657644) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 16376389748) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 9002983978956046925866) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 882786900221427845) (lf 3506491) (lf 9003056040948131495986) (lf 882786900221427845)) (node (lf 10847144907794660253702) (lf 85771570872336) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893197963) (lf 123159127523406) (lf 13893197963) (lf 13893197963)) (node (lf 132507057823917) (lf 76974940848136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731940485) (lf 3211625) (lf 9731940485) (lf 9731940485)) (node (lf 59926403964941) (lf 12214255640) (lf 59926403964941) (lf 59926403964941)) (node (lf 63227757748243) (lf 1099000913752653832) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389566579) (lf 114358605185036) (lf 8389566579) (lf 8389566579))) (node (node (lf 46731190542357) (lf 4496818200) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 123155772080156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101288605) (lf 909832139229970470) (lf 15101288605) (lf 15101288605)) (node (lf 14020088513050675347516) (lf 7748569341049868779540) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 86322065875085) (lf 927843788759089210) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 8855401020266358947884) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 1099000916571226162) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 115461069619256) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541129293831) (lf 3211591) (lf 9002983986652628320312) (lf 22541129293831)) (node (lf 2751782921) (lf 79170474868752) (lf 2751782921) (lf 2751782921)) (node (lf 14027366541) (lf 138553498501216) (lf 14027366541) (lf 14027366541)) (node (lf 16175194287) (lf 93467615510536) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3277173) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 13825064984) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 909804096918732812) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 9002956940865608237068) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 85767544659996) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 774711500521963560) (lf 3825655849) (lf 3825655849)) (node (lf 1827031) (lf 1004421475568648234) (lf 1827031) (lf 1827031)) (node (lf 16980549821) (lf 114360350015526) (lf 16980549821) (lf 16980549821))) (node (node (lf 270359) (lf 138549404860480) (lf 270359) (lf 270359)) (node (lf 516143) (lf 7896044233139708969014) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 1099000917242314812) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 114362363281476) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 118761349382226) (lf 1597573)) (node (lf 1826967) (lf 1080977171206242382) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 1080966172667019322) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 1099000917913403462) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3391829) (lf 9003056050843736145988) (lf 2885787659)) (node (lf 32438747504683) (lf 837755296490422296) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297862) (lf 630578720997998600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 7674692286165279014920) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88520417976457) (lf 1335363) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213598867) (lf 94568469331996) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 828743701672427540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153056760913526968) (lf 7231925398996240449556) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1946378259) (lf 94568939257900) (lf 1946378259) (lf 1946378259)) (node (lf 103916399583387) (lf 1080956277062533160) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 13959422032) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 108863060230186) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 7231970451485188653106) (lf 1409392645)) (node (lf 15100813457) (lf 1080987066810892384) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 123151745450048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 972892974609006674) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167022219) (lf 1080956277062172696) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027448465) (lf 909832137216704520) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 7969660049559096819724) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 963859940119330832) (lf 10403094675) (lf 10403094675)) (node (lf 958521) (lf 9297996768450533867548) (lf 958521) (lf 958521)) (node (lf 12765696389844703002650) (lf 1098983322371915796) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846315707) (lf 7969840197942238478356) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 927841589735833654) (lf 14698373275) (lf 14698373275)) (node (lf 4094124061) (lf 1135001672419377196) (lf 4094124061) (lf 4094124061)) (node (lf 860261) (lf 1004406082942500914) (lf 860261) (lf 860261)) (node (lf 2105597) (lf 108863597101106) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 8707709980683172020280) (lf 2617434119)) (node (lf 127005338443943) (lf 92368640737296) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 14630469716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484325) (lf 7231790284410349322248) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988677) (lf 3178861) (lf 11610988677) (lf 11610988677)) (node (lf 59927477723149) (lf 102258876825624) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953375891) (lf 1004393985764278284) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 129751768203276) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980732527781374738436) (lf 123156241842200) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669491) (lf 8043708243428550230044) (lf 135802102669491) (lf 135802102669491)) (node (lf 2072801) (lf 1004421475300212774) (lf 2072801) (lf 2072801)) (node (lf 139105067245757) (lf 8560235087493820203028) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361549) (lf 1008908582051905594) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021037) (lf 837765192497971246) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274567) (lf 1004410481391730744) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 134152767569976) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3195211) (lf 7674737350748855124028) (lf 22541666230281)) (node (lf 57727112241161) (lf 1080943082922835984) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941701) (lf 9298140911126400680014) (lf 1941701) (lf 1941701)) (node (lf 16040911023) (lf 103363220307976) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 11142328850567594852366) (lf 15033171992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 972854491702034444) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896665) (lf 91269397528596) (lf 16577896665) (lf 16577896665))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 14429642887) (lf 14429642887)) (node (lf 31339772715033) (lf 95668786282536) (lf 31339772715033) (lf 31339772715033)) (node (lf 12986944728738332016672) (lf 12819251250) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1056887) (lf 134151559610406) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 1597524) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 1008906378532094006) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 936856481008582724) (lf 1908841) (lf 1908841)) (node (lf 3490067) (lf 129755526299716) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 127557845188696) (lf 1597575)) (node (lf 2214830105) (lf 123156241842260) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 131953878499386) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 972888576562495562) (lf 15906726091) (lf 15906726091))) (node (node (lf 80396297311661228071944203) (lf 3408215) (lf 9002984000946279481426) (lf 80396297311661228071944203)) (node (lf 58827831894059) (lf 85767544340504) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837136) (lf 7969885227341442498568) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 720655664502898824) (lf 131952334995523) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 95667980976156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 882786897200971796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153055660596461752) (lf 7969795161945964691476) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 3959644179) (lf 94568939421740) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109979) (lf 95669054717996) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 14967046232) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 127554758180906) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 9002857882564526833714) (lf 4630683653)) (node (lf 1466531) (lf 783705503086870544) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 1080981565829988416) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590572) (lf 1062972121699680338) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 3162467) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8633913990596238000266) (lf 94563637493784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16175079633) (lf 945830694914506760) (lf 16175079633) (lf 16175079633)) (node (lf 16577880275) (lf 93467883945996) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 1134996725959720976) (lf 14161207443) (lf 14161207443)) (node (lf 958485) (lf 963856087936139292) (lf 958485) (lf 958485)) (node (lf 14698569883) (lf 860285396503117862) (lf 14698569883) (lf 14698569883)) (node (lf 9298289549712696230074) (lf 7748515297854340235284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537051025421) (lf 981884785264377910) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 123156845821996) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 936853737799548978) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 127555295051826) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 7969876246530466807864) (lf 11208302727)) (node (lf 127005875364007) (lf 94567664025616) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663173) (lf 119861129461846) (lf 1663173) (lf 1663173)) (node (lf 9298240007368016167084) (lf 8707529810309797806088) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140973575) (lf 3342701) (lf 1140973575) (lf 1140973575)) (node (lf 130303739125901) (lf 1135009369000722456) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089988771729391762) (lf 14966423564) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 6936804511016068513804) (lf 7986667575) (lf 7986667575))) (node (node (lf 10000416900) (lf 774708756574732316) (lf 10000416900) (lf 10000416900)) (node (lf 135801968418983) (lf 1080949679992766492) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499271324) (lf 1098983323579875366) (lf 138553499271324) (lf 138553499271324)) (node (lf 141304224719085) (lf 8707908119275567382548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914654638221) (lf 548928) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150198956) (lf 981880382318706734) (lf 138551150198956) (lf 138551150198956)) (node (lf 6912794663) (lf 1062972119954849848) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 114361826410556) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061028098481635332) (lf 3342667) (lf 9002947960054632546364) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 123154966773776) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062963874826322060) (lf 1008926169741606996) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 62129722695761) (lf 118756383326216) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971407) (lf 963883575726948376) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 1062926485121916940) (lf 1761367) (lf 1761367)) (node (lf 16577667257) (lf 101165002326036) (lf 16577667257) (lf 16577667257))) (node (node (lf 48929945346057) (lf 819747502097350696) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953443865) (lf 11274813480) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272273) (lf 14966784056) (lf 15101272273) (lf 15101272273)) (node (lf 1007727) (lf 8560118003799113007142) (lf 1007727) (lf 1007727))) (node (node (lf 778255) (lf 14631329882) (lf 778255) (lf 778255)) (node (lf 11806492703664705568800) (lf 117659958689846) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621353597059760168) (lf 1004421477313478724) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3424537) (lf 127556637229126) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3473693) (lf 127556905664586) (lf 90119)) (node (lf 1564833) (lf 16912769148) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 1080963973643927606) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 1099000917779185732) (lf 16175145189) (lf 16175145189))) (node (node (lf 756683911430455428) (lf 3539279) (lf 9002983988851651575868) (lf 756683911430455428)) (node (lf 101166412513416) (lf 1008885487811330064) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 9298240000213807661152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 7453286321284087955464) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035172900632860393480) (lf 3408255) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1071961176664227982) (lf 1080981565829988376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 860280997248581652) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 114359142055956) (lf 16443580601) (lf 16443580601))) (node (node (lf 84626873552489231146975240) (lf 963862690173468712) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 119858042454056) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 14966882372) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 8560199068592405823526) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3309863) (lf 134156257230956) (lf 1597587)) (node (lf 4362346521) (lf 981902377450422358) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 688192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 945870277333106768) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 96218878664843) (lf 774711497837576216) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192721) (lf 860285394489851912) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 9002983960264349253640) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155217544) (lf 819744752043212816) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852204083) (lf 7896026204447548293148) (lf 7852204083) (lf 7852204083)) (node (lf 53332287332377) (lf 1004418175557320724) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255332443) (lf 7674674278363839266836) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361547) (lf 1135001675037114412) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 837764094328520748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 15839518828) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 7969822195638356869162) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 9002947954557074407474) (lf 10000375941)) (node (lf 1368103) (lf 1008885487810838544) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 13825114190) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726061) (lf 1099005865245966440) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537246859) (lf 3424615) (lf 10537246859) (lf 10537246859)) (node (lf 7315234859) (lf 927837185984806936) (lf 7315234859) (lf 7315234859)) (node (lf 1728595) (lf 1062924286098661384) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 107761535320076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 107213926793240) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 10469670940) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 1004406082137194534) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 9002902902068126203924) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10478020867438799962124) (lf 102265520652346) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723839311917) (lf 1080958476085788716) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 1062954527366152242) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 108863999754296) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 9002947957855609290808) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 837748699823554576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 131956025983066) (lf 15906463885) (lf 15906463885)) (node (lf 16175194347) (lf 7674593206973476683784) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3482023) (lf 5301723143) (lf 5301723143)) (node (lf 1062952877763674252) (lf 123151745286168) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972369429) (lf 1004406080392364044) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023607) (lf 7969876222341210996748) (lf 2023607) (lf 2023607))) (node (node (lf 3691192343) (lf 13087506460) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 6715389554328785485864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 860285396771553322) (lf 778319) (lf 778319)) (node (lf 17249050813) (lf 103365233573926) (lf 17249050813) (lf 17249050813))) (node (node (lf 12684861581) (lf 119857706909760) (lf 12684861581) (lf 12684861581)) (node (lf 532543) (lf 138550143057966) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 972880879981101116) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 134153036005436) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 127557308317776) (lf 1138821)) (node (lf 1826971) (lf 963883580894396494) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 102260219052090) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1062958370959122502) (lf 1925227) (lf 1925227))) (node (node (lf 92368641532038) (lf 3293521) (lf 9002956971651933814852) (lf 92368641532038)) (node (lf 1044936279962468488) (lf 774704900767711256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 122609640030271) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107217) (lf 7231952413996934955016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 79724190736521) (lf 92369916026920) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619585683) (lf 92369446043676) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 860285395295158292) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248755897) (lf 129752305074196) (lf 17248755897) (lf 17248755897))) (node (node (lf 84628054252200188107210760) (lf 1134999476013858856) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648939) (lf 8855364989270316662824) (lf 103916399648939) (lf 103916399648939)) (node (lf 13060808272824844976194) (lf 13556768842) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105535) (lf 101166478721066) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 7969822200036403380274) (lf 1409359877)) (node (lf 6510092321) (lf 1135024764781297750) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865442498) (lf 16107044928) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930667) (lf 1062972121565462608) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 129204227498123) (lf 92364614205464) (lf 129204227498123) (lf 129204227498123)) (node (lf 1513271053890756624) (lf 882810539452432392) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8255332435) (lf 7231790286609372577804) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 13087408144) (lf 5570453523) (lf 5570453523)) (node (lf 7852154901) (lf 837755298235498524) (lf 7852154901) (lf 7852154901)) (node (lf 15034163414) (lf 1062954525352886292) (lf 15034163414) (lf 15034163414)) (node (lf 16980599003) (lf 9002839851673342902292) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 100066497396790) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 963864884029161516) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 860288695843356722) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 101167015591986) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3350935) (lf 7231970454783723536440) (lf 1105927)) (node (lf 10847144912192706764806) (lf 702640712344371216) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14698504331) (lf 131955220676686) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 6789032397843495747592) (lf 16980517101) (lf 16980517101))) (node (node (lf 95118293082253) (lf 3228009) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094009357) (lf 100061195714584) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020456222141603906) (lf 860268902083624972) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389566549) (lf 115458116829196) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704458261) (lf 1335320) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407757334) (lf 131951865233436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2072795) (lf 1004413778718703654) (lf 2072795) (lf 2072795)) (node (lf 14020102025498824900668) (lf 7969930269934786052116) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 103914386186389) (lf 102265520816186) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107741) (lf 8855419034664868462636) (lf 8389107741) (lf 8389107741)) (node (lf 1099008067021611204) (lf 860290895269298232) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326211) (lf 118759604551736) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666164743) (lf 3227975) (lf 7748515319844572790844) (lf 22541666164743)) (node (lf 7046766631) (lf 963849490866372624) (lf 7046766631) (lf 7046766631)) (node (lf 1941713) (lf 138554572243056) (lf 1941713) (lf 1941713)) (node (lf 16040943823) (lf 7231889363602151653384) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 25841409253391) (lf 688152) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 936825694683004940) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 9002983962463372509196) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 107212853379100) (lf 12282159251) (lf 12282159251)) (node (lf 3825655833) (lf 7895981175048344272936) (lf 3825655833) (lf 3825655833)) (node (lf 1827023) (lf 1062942977796333610) (lf 1827023) (lf 1827023)) (node (lf 16980484285) (lf 118758396592166) (lf 16980484285) (lf 16980484285))) (node (node (lf 270351) (lf 13825761358) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 8043618185729653817398) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 891820491177246788) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 115461874925636) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 127557442535506) (lf 1138823)) (node (lf 1564815) (lf 117658683621460) (lf 1564815) (lf 1564815)) (node (lf 11953940565910645915652) (lf 1135009369000771642) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 936859779543466058) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3424597) (lf 9003074065242245660740) (lf 5033271307)) (node (lf 25841543503883) (lf 85766202163224) (lf 25841543503883) (lf 25841543503883)) (node (lf 8191291231262545068174) (lf 1004379691844468744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014928) (lf 8560136001704948105224) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697043081) (lf 113260637044803) (lf 114908697043081) (lf 114908697043081)) (node (lf 837769598262853778) (lf 774704903452196892) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191327264458147414166) (lf 860290892853379092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153056760913395896) (lf 7305712375291212873748) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1946378251) (lf 11544059948) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393259) (lf 1134999473396285480) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 14966980688) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 111062083518506) (lf 2056383) (lf 2056383)))) (node (node (node (lf 106501) (lf 3408175) (lf 7674692309255023198258) (lf 106501)) (node (lf 123156108116112) (lf 1135039058432458864) (lf 123156108116112) (lf 123156108116112)) (node (lf 8486466157489704943750) (lf 131948912214080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 1004421478253002834) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 819749693805658136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132506252353743) (lf 909801897895477256) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846332147) (lf 8559955859918876213260) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 981874338628845584) (lf 12013707411) (lf 12013707411)) (node (lf 7852204053) (lf 10469507100) (lf 7852204053) (lf 7852204053)) (node (lf 12765696389844702937114) (lf 1099000914557960212) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846250203) (lf 8560136008302017871892) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 100066497560630) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 113261241024556) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 882810542271004722) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 111062620389426) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 9002857885863061717048) (lf 4765048839)) (node (lf 100616656707719) (lf 756683907872915472) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027415749) (lf 15033172052) (lf 14027415749) (lf 14027415749)) (node (lf 139104127590573) (lf 7674512142180183867400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11611119757) (lf 3195245) (lf 11611119757) (lf 11611119757)) (node (lf 11068532865973856059404) (lf 927843783054671896) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605092909203) (lf 860280996711710732) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754148) (lf 134149814779916) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 131952334995480) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 963856087936303132) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843357) (lf 1044940128051331110) (lf 1843357) (lf 1843357)) (node (lf 16980599021) (lf 9002956945263654748180) (lf 16980599021) (lf 16980599021))) (node (node (lf 12684861595) (lf 1080966176089964602) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 11677466670) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 1004418177973239864) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 107764756545596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79790579942186610048679940) (lf 3244363) (lf 7969903270327254335548) (lf 79790579942186610048679940)) (node (lf 3825541129) (lf 113259361976336) (lf 3825541129) (lf 3825541129)) (node (lf 1613965) (lf 9298167932724164952142) (lf 1613965) (lf 1613965)) (node (lf 16040714415) (lf 107761266884616) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 11142328850567594819598) (lf 16107044888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544182333624451366932) (lf 1004421473555382284) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577896633) (lf 6936723450620822208532) (lf 16577896633) (lf 16577896633))) (node (node (lf 14429905047) (lf 1080953531236483100) (lf 14429905047) (lf 14429905047)) (node (lf 4362543145) (lf 8855220874082240544808) (lf 4362543145) (lf 4362543145)) (node (lf 12987084341976450662432) (lf 14966734898) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 6936777503711955402790) (lf 1056879) (lf 1056879))) (node (node (lf 778267) (lf 14362632278) (lf 778267) (lf 778267)) (node (lf 11806492703664705601592) (lf 1080963973643763766) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621357445551800420) (lf 945863680263340100) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326229) (lf 134153572876356) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 129756868477016) (lf 1204363)) (node (lf 2214830097) (lf 123158389325908) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 138550948364346) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 1004421477716131914) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3424599) (lf 9003056058540317540434) (lf 9597722763)) (node (lf 10994736881380318609451) (lf 963856087935844376) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1712209) (lf 860280996443275272) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 7969930263337716285448) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7674566190327676371080) (lf 89619861536784) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 8264925057125391384604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 891794096455729172) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 8560090972305744085012) (lf 2056315) (lf 2056315))) (node (node (lf 6107127827) (lf 107213927120940) (lf 6107127827) (lf 6107127827)) (node (lf 7010609527555859234970) (lf 819749694476828716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 15570821224) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 129753781469226) (lf 1958111) (lf 1958111)))) (node (node (node (lf 565253) (lf 3522863) (lf 7969876243231931924530) (lf 565253)) (node (lf 368681) (lf 79169132363792) (lf 368681) (lf 368681)) (node (lf 12175328519692063694914) (lf 1008926169741606976) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 1099000918718709842) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997286160605188) (lf 3195235) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8633913991695749628042) (lf 963864884028997656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206673) (lf 1004418174752014344) (lf 15101206673) (lf 15101206673)) (node (lf 16577880243) (lf 6936741460621285212172) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 89620666875928) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1008892084880932892) (lf 1499191) (lf 1499191)) (node (lf 16846119115) (lf 1004400584578973734) (lf 16846119115) (lf 16846119115)) (node (lf 2072701) (lf 7969876226739257507860) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1008906383028650038) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575917) (lf 131952938975276) (lf 4362575917) (lf 4362575917)) (node (lf 958565) (lf 936846585403932722) (lf 958565) (lf 958565)) (node (lf 3162371) (lf 129754318340146) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 9002893914660080746552) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 783705504295010320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906463941) (lf 123159664394326) (lf 15906463941) (lf 15906463941)) (node (lf 1957999) (lf 9002677715489687502856) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3285391) (lf 3154255887) (lf 3154255887)) (node (lf 130304812884109) (lf 524312) (lf 130304812884109) (lf 130304812884109)) (node (lf 1089990970752647314) (lf 860285394758287372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13798700558169410289718) (lf 8707691942095406694412) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 85771907383428) (lf 819744752848519196) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 1134992876326518812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1099000915765919782) (lf 1826911) (lf 1826911)) (node (lf 17249050869) (lf 9003056024455457079316) (lf 17249050869) (lf 17249050869))) (node (node (lf 12684894365) (lf 1597504) (lf 12684894365) (lf 12684894365)) (node (lf 138551150198940) (lf 1080959575597252654) (lf 138551150198940) (lf 138551150198940)) (node (lf 108203214782563847118569510) (lf 1098983324787834936) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3244301) (lf 115461338054716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098951421958) (lf 3359055) (lf 7969939299124273365052) (lf 9740061028098951421958)) (node (lf 101716168335497) (lf 131951059927056) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 1080987063388209236) (lf 1695823) (lf 1695823)) (node (lf 70926084153425) (lf 127552476479496) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 981897974504865816) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587207) (lf 1099000914021089292) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248985321) (lf 103364025614356) (lf 17248985321) (lf 17248985321))) (node (node (lf 31337759285257) (lf 837761900606865448) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639145) (lf 92364614402088) (lf 12416639145) (lf 12416639145)) (node (lf 17248821465) (lf 12617244732) (lf 17248821465) (lf 17248821465)) (node (lf 1007711) (lf 8560136018197622521894) (lf 1007711) (lf 1007711))) (node (node (lf 86441664369572614215221262) (lf 15033720928) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 123157516910646) (lf 565315) (lf 565315)) (node (lf 1621357445551800360) (lf 1044942872669577284) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3490073) (lf 129755660517446) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155655) (lf 3490077) (lf 129755928952906) (lf 155655)) (node (lf 1269911) (lf 16912449603) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 9298122883533751631926) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 909835982755938374) (lf 15638241449) (lf 15638241449))) (node (node (lf 79174032212100) (lf 3178833) (lf 7969930296323065118788) (lf 79174032212100)) (node (lf 127555698237606) (lf 1080943082922999824) (lf 127555698237606) (lf 127555698237606)) (node (lf 114912858300615) (lf 122604673818632) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323209296) (lf 7674647250169005228040) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512728588) (lf 3473791) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8781505959233624260750) (lf 1080983764853276696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 12819005460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443449529) (lf 115458653700116) (lf 16443449529) (lf 16443449529))) (node (node (lf 84628054144109948558278664) (lf 981877088682983464) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 67623924949035) (lf 123156577386536) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 13289119814) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 8560226090190170095654) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 6936804531906789441586) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 1008923975214694486) (lf 6509830169) (lf 6509830169)) (node (lf 127008023109831) (lf 14362001472) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 1004418179583852624) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3490139) (lf 11476885643) (lf 11476885643)) (node (lf 129204361732267) (lf 92363272028184) (lf 129204361732267) (lf 129204361732267)) (node (lf 1513271053890756686) (lf 1004400582565707784) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679219) (lf 9003056017858387312648) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 837759150552727568) (lf 1204243) (lf 1204243)) (node (lf 499763) (lf 9297978754052024352796) (lf 499763) (lf 499763)) (node (lf 1549291054346977364) (lf 1004421474092253204) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8255135803) (lf 7748461254658811691028) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 11678277678) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 9297996777246626889772) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 16376127604) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 7453331375972059414570) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 8560262125584258891826) (lf 13221601413)) (node (lf 30239724216359) (lf 1080943082922508304) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698537163) (lf 117661569302606) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091621) (lf 1099008066416705644) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720901) (lf 3506535) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124898317) (lf 1008901980485435416) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 1062972116733624328) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 108861046964236) (lf 2007157) (lf 2007157))) (node (node (lf 1946329107) (lf 100066497314840) (lf 1946329107) (lf 1946329107)) (node (lf 65424633159703) (lf 117658213859356) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843419) (lf 1004410480183771174) (lf 1843419) (lf 1843419)) (node (lf 14020102025499227619388) (lf 7748542319452104507412) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10478020865789331144716) (lf 12483584058) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723839311901) (lf 1135001672419541036) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 1062972119552196658) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 111063023042616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 7969939296925250109496) (lf 13356032135)) (node (lf 1384489) (lf 9664200720) (lf 1384489) (lf 1384489)) (node (lf 1712325) (lf 138553095848026) (lf 1712325) (lf 1712325)) (node (lf 16175194343) (lf 8560036922513145774088) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3506545) (lf 5301985295) (lf 5301985295)) (node (lf 1062952877763674252) (lf 131948912050200) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327135158341) (lf 882782499154460684) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 9002893890470824935436) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 927831143905607708) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 774711499179786280) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 891817740988891178) (lf 1843423) (lf 1843423)) (node (lf 16980549869) (lf 107763280150566) (lf 16980549869) (lf 16980549869))) (node (node (lf 6936696433977169445004) (lf 123156241842240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 8265069182209072152622) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 1004421476776607804) (lf 16040911047) (lf 16040911047)) (node (lf 3440913) (lf 108864805060676) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 129756331606096) (lf 1204357)) (node (lf 1237135) (lf 981897979403911246) (lf 1237135) (lf 1237135)) (node (lf 1459221260487139394) (lf 963872580610555962) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449976939) (lf 1062972120894373958) (lf 7449976939) (lf 7449976939))) (node (node (lf 92368641532036) (lf 3162451) (lf 9002983993249698086980) (lf 92368641532036)) (node (lf 127555698237576) (lf 783712100156669976) (lf 127555698237576) (lf 127555698237576)) (node (lf 113813078204559) (lf 122610042732607) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074449) (lf 7674674271766769500168) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059469) (lf 94568939282476) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213631667) (lf 756690504942682140) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441649815) (lf 801722103908155412) (lf 119311441649815) (lf 119311441649815)) (node (lf 15638143161) (lf 134150351650836) (lf 15638143161) (lf 15638143161))) (node (node (lf 84628054252200188107194376) (lf 819749701120606252) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916399648923) (lf 963862685006069800) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 14966931530) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 103365502009386) (lf 2056439) (lf 2056439)))) (node (node (node (lf 73733) (lf 3326251) (lf 8707691962986127622194) (lf 73733)) (node (lf 10805813393) (lf 1080983768276009050) (lf 10805813393) (lf 10805813393)) (node (lf 963883583311200390) (lf 16912449600) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129722712109) (lf 1098992671106433104) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 15944059559947) (lf 3408225) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816082649227) (lf 963862685005709336) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101206735) (lf 882780300131205128) (lf 15101206735) (lf 15101206735)) (node (lf 8255332403) (lf 7674512144379207122956) (lf 8255332403) (lf 8255332403))) (node (node (lf 82814444134824463330082835) (lf 927831143100301328) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499769) (lf 7896044218846057807900) (lf 499769) (lf 499769)) (node (lf 1794139) (lf 1062930883168428052) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 7231970434992514236436) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 12215148598) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 981879282807078956) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 1004403883919212594) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 103366038880306) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 7674692312553558081592) (lf 2617319431)) (node (lf 100617059377319) (lf 8264843985735028801552) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314800843) (lf 138552290541646) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091565) (lf 81372987424776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537279629) (lf 3309929) (lf 10537279629) (lf 10537279629)) (node (lf 7315365933) (lf 1008906378532012056) (lf 7315365933) (lf 7315365933)) (node (lf 102158438002440724053245970) (lf 666609717040283660) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 118756651761676) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5704491029) (lf 1597464) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957927) (lf 138548935098396) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794205) (lf 1004417077253636134) (lf 1794205) (lf 1794205)) (node (lf 139105067245805) (lf 9002947938064399990804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361557) (lf 963872585778118714) (lf 10537361557) (lf 10537361557)) (node (lf 68723570745373) (lf 9298167914032467279916) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 1004406083345154104) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 7969876248729490063420) (lf 13745036271621)) (node (lf 31338833174537) (lf 981863889644290064) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712269) (lf 1008919572671791182) (lf 1712269) (lf 1712269)) (node (lf 16040943791) (lf 97865662087176) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3309943) (lf 13892722831) (lf 13892722831)) (node (lf 61026049810471) (lf 14362001432) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 945832893937762316) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 8707908114877520871436) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 963859940924637212) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558569) (lf 8264916056523206393896) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 1062972119015325738) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 127554489745446) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778273) (lf 13826023502) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 12214337590) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 891820484734795844) (lf 15503777959) (lf 15503777959)) (node (lf 3358995) (lf 118760409858116) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 129756465823826) (lf 1204359)) (node (lf 8191210140627507527822) (lf 117660831105108) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 12482936890) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 945866978798223434) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885902347) (lf 3539285) (lf 9002983996548232970314) (lf 2885902347)) (node (lf 58827026571307) (lf 10469212184) (lf 58827026571307) (lf 58827026571307)) (node (lf 8781650092566125297806) (lf 666607518017028104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837160) (lf 7748515291257270468616) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114909770817677) (lf 117658683621443) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089973376620322978) (lf 9297933718055750565916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571222) (lf 1004406080929234964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1108019664322756792) (lf 7674647256766074994708) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3959660571) (lf 13087637548) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 8265105207707556298792) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 14966997074) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 114360618450986) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3440943) (lf 7969840214434912895026) (lf 4630618117)) (node (lf 1368227) (lf 702640708586242064) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 138546787287104) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 1044950569250971730) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913991695816810658) (lf 94562295316504) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 123709085573265) (lf 936853734980976648) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662547) (lf 9002677717688710758412) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 14161191059) (lf 14161191059)) (node (lf 499733) (lf 927827290380304412) (lf 499733) (lf 499733)) (node (lf 14698569931) (lf 860280998456541222) (lf 14698569931) (lf 14698569931)) (node (lf 16846250171) (lf 9002857866071852417044) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 107214598209590) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 11543412780) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 891817741525762098) (lf 7315693637) (lf 7315693637)) (node (lf 2105585) (lf 114361155321906) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 7305793459875714990136) (lf 9597689991)) (node (lf 127005875314855) (lf 8264898028930557345808) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712331) (lf 16107044948) (lf 1712331) (lf 1712331)) (node (lf 15906676909) (lf 7748299118475156291592) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 3244397) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 102260219002904) (lf 103915460059277) (lf 103915460059277)) (node (lf 1089990970954113218) (lf 12818939916) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 6936777489418304241676) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 138549404860440) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 981870486714220572) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980385949) (lf 1062954526560845862) (lf 16980385949) (lf 16980385949)) (node (lf 139105067180221) (lf 8707836061681529323540) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638229) (lf 1135009371618508858) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905906333) (lf 927837185984954414) (lf 139100905906333) (lf 139100905906333)) (node (lf 7986798663) (lf 1004421476508172344) (lf 7986798663) (lf 7986798663)) (node (lf 3326217) (lf 108864268189756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9739988966106397196292) (lf 3260747) (lf 7969930291925018607676) (lf 9739988966106397196292)) (node (lf 7046897705) (lf 9664364560) (lf 7046897705) (lf 7046897705)) (node (lf 15906414733) (lf 9298239990318203011150) (lf 15906414733) (lf 15906414733)) (node (lf 8855513644349823500462) (lf 111059801817096) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3375485) (lf 13892706439) (lf 13892706439)) (node (lf 96218744414351) (lf 16912449560) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308436063486623764) (lf 1044912086343999500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577798361) (lf 93468420816916) (lf 16577798361) (lf 16577798361))) (node (node (lf 963870385950048390) (lf 1134996726765027356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543129) (lf 100066832859176) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450596896) (lf 12819300408) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056863) (lf 6936804525309719674918) (lf 1056863) (lf 1056863))) (node (node (lf 188431) (lf 14362894422) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 113261912113206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 1004418178778546244) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375385) (lf 114362497499206) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 134154915053656) (lf 1335435)) (node (lf 4362346525) (lf 131952334995540) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 1008908577555513402) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 1044946171204460618) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3211609) (lf 9003074085033454960744) (lf 10403029131)) (node (lf 10994736874783114616842) (lf 981870486713761816) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 62128917192783) (lf 9127321608) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011597586640) (lf 8560226073697495678984) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936828446616682632) (lf 734172510832263184) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4094107699) (lf 6863008536317934354460) (lf 4094107699) (lf 4094107699)) (node (lf 53332287348821) (lf 1004411578487455764) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615723) (lf 9002812830075578630164) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107127819) (lf 981879287706239020) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150620029098) (lf 8264961094718503436332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 15571083368) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 134151828045866) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9002893911361545863218) (lf 9463472261)) (node (lf 335877) (lf 9663873040) (lf 335877) (lf 335877)) (node (lf 12175256455500754599946) (lf 1080983764853276736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 1062968266563772504) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720907) (lf 3228003) (lf 86321394720907) (lf 86321394720907)) (node (lf 1417261) (lf 1008900880973791256) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 1004421473286946824) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 97865930522636) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 85766403489816) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 1080949679992602652) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846119067) (lf 860288695038050342) (lf 16846119067) (lf 16846119067)) (node (lf 68727732019261) (lf 8560172037099036901396) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85835946946058649289785356) (lf 1008913531129298998) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575901) (lf 138550008840236) (lf 4362575901) (lf 4362575901)) (node (lf 827461) (lf 1004418177570586674) (lf 827461) (lf 827461)) (node (lf 3187075) (lf 134152364916786) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 7969903268128231079992) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 95667175669776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13624713357) (lf 131955757547606) (lf 13624713357) (lf 13624713357)) (node (lf 7584211023) (lf 91268592222216) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3375473) (lf 5301739535) (lf 5301739535)) (node (lf 103365704237196) (lf 5637668888) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929206034056095482002) (lf 1004400582834143244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023667) (lf 8707709956493916209164) (lf 2023667) (lf 2023667))) (node (node (lf 10470203524) (lf 837759151358033948) (lf 10470203524) (lf 10470203524)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 12819185706) (lf 794719) (lf 794719)) (node (lf 141304224719037) (lf 93469628776486) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386137229) (lf 113260637044800) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135011022429847708) (lf 11677630510) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040927463) (lf 882810542942093372) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 118759872987196) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061028098951421956) (lf 3408207) (lf 9002956967253887303740) (lf 9740061028098951421956)) (node (lf 128105521160359) (lf 138548129792016) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523139655) (lf 1135030259721961556) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991999184976) (lf 129751499767816) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9346855575561) (lf 3539325) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780147877691534) (lf 123151745450008) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 860278798225293332) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985305) (lf 107762072190996) (lf 17248985305) (lf 17248985305))) (node (node (lf 48929945329673) (lf 92369916002344) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416630952) (lf 113260972589096) (lf 12416630952) (lf 12416630952)) (node (lf 15101272225) (lf 14966816828) (lf 15101272225) (lf 15101272225)) (node (lf 974943) (lf 9002857875967457067046) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 15033983072) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 1621357445551783976) (lf 1062957271447494724) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3522841) (lf 134153707094086) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p36306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d620384348863101c218442d880e10b2217c407085d137620584dc8a2715ac28945158ad614522a2c5690a89473620391cca34f102c8d3518d8472463287cc56b21f144ae11d912aa20b0fbc8824639846e18e28efc66b0d3947760679170a3b7048c02f8260a3b306248ebc8b10ff723c43fd480d901a07f2420c8f11081475602f8216a3a719ac34b51d180e639c28e7c1a703cd0bf63d182fd042d473603385ef0869472e07a80f1004d46f68a391bc882b0ff420a50898b3a006c1304f518abe1ec42ba4f3b9ea2138c27884ed1e753d467a884eb09ce3cf27a8cf5109e642228ced1cb233a2dde554837116ed46761bd919ca3972b745f7837316f5136e20584daa3930f0c8d951c787e203b40af508b89e613ac84551c5844222e40e1880990b620228d9c22d2365470e0d08727098e14ca8e0c72f073d15e62af85788833010c20c51bf8cce19942d451bd8abe08842ba508d9e82423c272908c89b71b0c26d51bb8f6a193c3b751b99a6a38f42748e04a36f3cdc83f84e920e146d67fa8f0f09d2406226dc14109b546ce2af87b10aea44e41fc51b18812189c2d443a187da0e82417c84d105d46be09b84dca35b004c00d8084a35746948d4c05b04c5469e2b4856b09ad46962f685e90f45468e205813709b5468639783a0a25f1ed4897519f8816136a8cecacb06de2b728cdc5d300a217ec03d9199919e1f5645587d4a32f01040455195880e178c2185193846e179412f519181ba0bd23e7c5d90d560d0c2c6824d0f9e230a1d1c3ed0745463e1f6872f0745463631380a90575462e11780cd02410c161f88304a2fb45f48c051899d763b0c1648ed2a30f16c42fd51858602460e339866f0b5114a627e852888230ff4208518181260a828bfc5b10829459e309809322ce0a848bed0e30fb545ee73881011d8145e677d8e7102fe3f328bbc78f0f0a1c628bac3ed0d6a1ae41d247cb880218543e590c581320a8220bc5b7082d21964558864917f219c3fac84d0fe920ce2cc859b0e7520ae2c885930e75208e2f790c48fd3053c0e14169894a08ac3d6855f0cc20fac06e8381115a22cc48188e5101620cc48087e911c645cc17a810702121a1434382910baa013c049802b0c2616b4150882d105622ac47687c9117e208c004858d049a05a436c81fd0f06064438e83a2a2e719841f580dd05e5238647c88fb11c145c60768120a2df19843198684a2db1eac1fb516b8abe1eb42528576a2d30ff42db8412a2cf024c88e50df8b6a437a8b2d1430f661e8a8a0c23322810a7e37c870b0f45049604c829e823f0494101811ea2c73bfc0bf8feea2c303bc08e515f8b7a16e484a515d84d63d9a8adc14109bd0d2e1f4834aa2b31f4c42f513587ca44d28abc03108254556203806101f210d28a9c34f2189454601390cb06220d828a7c56b219a009c0d18216a29b213c8a5c903106545261358ef2a28f22bc8a2c8fb1005450e39587290b514506076812284c308dc13050c5846e431229ac1990a6944fe3308686892f15b407c8496a27b03b408f513b8abe08b489a85772273215c45ac8b7116944de1f4836f226b08b41fd51338e4e06841c4513187da1cdc897c6650f4544b62b483ed0e721e8a895c6c302820c6288bc58d222e18ea894c5db00aa1092893c24300f220643e9c8f50fa54496335869aa247011438dc1df02a91c5e38d87870e2d448646b881aa23f09e4121511d8056040405b511b8f7e217288cc58d222f234c47988baa22b11d4171511385a2444633d86110c6d443e1c98216a21b104c31d910b90c2235e47688d6a213076c08980d6a20f0cac83551058dde05d41b0487190e223cc42e5103802a00340435101806e0b0c87fc5bf048543f62dd803b09e6105a87dc6910d161e8a87cc6ef02ea145a87bc1fd114a23ec40650f590e223cc3ed50f38de21bf43d150f1896243be334869a82bf19ac182415982be003c0ac408f8142035a046c08f001602322c0c5670b0118f637b87090f4518e62f2827f06aa018c13145858c7a161431c469fa1ca055234cc6990f121a7a876c6110c7543ae2d486770d6a1e8a874c5870bf143960998131042d20862fd90e51041125e33a849686070fc418150b18ada19d424d4879847642c2413c56d092d1f3e3e7882690df22ac437482990f220a2434c8f310e11efe3df8868a1cf21a4872c8f31191438e4798828a1c321ac43950df8e8218ea465c0d7112300740aa47c78f8e22423e1c7c3119521ae3e1886a8f9711043e5882ca1bb18ec86dc87110f323cc46942ff87e20bfa3e5c7cb10f143664798820a1af101420c50d58baa17ea869c13702b9042e08590d19166433e47287e8a19b05bc0b98026a19705c40b68026a193037408450c78d36170434e50c580ce098a1fcc3e507f1430e09a8318a18302040418026a17f02cc08250bd9d760b447ce50bb85a23b5285cc3b1181942c609a86b9063142b611b859b061e0992818d031217242c2770d0ad065e0c8481a4ed79dae0cac77050b986660c8481d5031865e40c2859c32f216542de3c68785034e0e8285ac32b1f5d42c6858903186720c9c81850b386723f4a858d02706564152857cfe30cf63f82856d02b064e413a855c05f00c6085a854c04502b9429e1fe84ef082142960178039006a3922851c2d305923aea850c22d07ed) (ReplayFast.packedGroup 6 0x45cc9438106a52b18ec46dc7e111b54a4e1498f8ea5231b9c3d1528f8cc6120a946c73307424a2e35e87a2a513198c179528785961a12942c5fb25071f0c40c528190ae22d42bc527f806e02ea93ec05d010d49ee31282bca4f31cdc1d15277878e1eac1fc52758f5215da89fc8b311ba433c456914b01ba198489f88ed04e60422939c29122e549c63c883a2a4df1c8c1c5526d8c3a0ada930c66b01da1a749308122a4d7172c86b52698f56499e1fc92658e92498e4638850a4c30a040af51f9a3f21a1292fc57923ae063292ec7c311a9496e17f83050cde0aea92cc81f10cd495e8a587e28193020c064811ea4ab0fdc3fe818ca4a7432c1b1525181ce1212927c7390a89064e0c981c2a28f088425280b322d6451c45981f3219e041a926c64b0b51492e06480c1004d49263288698a48f129490352038cbe480a922c0dd24870fe49078106a47f1ccc91f524181d6048a91fc1ab06260e9291cc661247148f6076923b85460c0a91cd21311d21a1291bc8a3100148d6229847aa4671d2447fc80911fd48c60d08727071520160e28805020d48be15e82e2a45b03b48c5522b80b60982914c2c51ebd46ae8d58576a44f1794130522582ce0632911c65f0905488642688fca28f08848a3521f889602aa90ec447092d486e0678120a43307dc0c2521791ce1a1a3bac14b03851a260c387ff11511a0e34487750d0548561108576a427087c908c7af07f1483e3f58856a41b03b4181520b8f620fe28a3d16b228e0712904c0ed23d9481e3d883f9240b44e42bb520381be120a900c0df105d47fe46e868691d3216447451fda28a1fe28fdc37b07e547e68f785788ffb1ff442b51f783321c848fac4c70a6547ce2a384d6a3e315dc8f7c8b511cd47b63358302a3d719d418151e98cc60bd28f3ce7b1cea13b47404805a19e20128f2c4bd0b01478e3e38862a3871c8429948e191c21d228d5c749118e22ba8c8d16b105f43440844811905e20428c2c167031145fe02b8059042d203e3e4880e82171294085916aa2df07f445e516d820e1a143f688e8a2cf19a424c51578cd21a528a8c7210a6944ee06f8108a26f139c77f512f8ca24492886c66b060144260a086c30635432673f85b71ce942fe00590a7802e0572850c0ad023d42363a385b50e9105a61f6816885fb0fc417e490b87de4542484c3fd2219241e1f89184920b08dc8d549039e764232480c7a722dd23ee1f2913a91f3087485f48f58ac2470a479c2cb22cd23c6018917e91df1cac89747cb81321f2a476c3eb232123ae1f2916c882f0ff420b48e587fa455a092c615024914d62b0853491c71ec489b48b7807e44221fdc3e507f50bce1f582f2888b100422248ab845243222bbc55f0aed107e1ff841e884b0ffc212434d87d20d3217ac3eb05e90bc61f582f088831004220434987d20d22453c3e521410fde1f283f687eb0f941fa43f387ca0fca209c3fd0825216e01d90a6881f0ff420744cf8806133a210c3ff0841108e1ff8422899b100c26645318ac214c2241c56509051fce42d87f290b3216c42c483d90b620f23ffc85b0ffd1fb642d87ec83fb22dc0fe412f916e04ba403c8b7100d220e45b8882909b22dc45347eb916e1faa3fec8b70ff900264268008903f213440f47e1909a1f823ebc84d0fad1f2645587c8911b22ac44647df91561f7a46ec8e511c5220647288809073239441c45dd91e217723ecc8f10fb122564788894913b23c444e48c791f623e2452c8fb1149224e47d8892908f23ec423483191f620c245dc90311751fbe48187ee8f9b240c3e648a39206228a44cc903113121f6481887c908b240c422483f920620fa462c8dd11d5228646e88a0911723b4445487591da21d23eec8ed0fb9227e47a889e911323d4444481391e6204a3dec8f30f79223e479888e8f07241c3c148c392161e0a460c9050f0522f64848782917724043c146dd91de1b722eec8c50bb9205646385dc8b1b22f42c6481391761632408c8c30b19203e460858c83fb204c0fe480b902207f23f9c81503f91fc640781fc8fdf202c0fe412f8fe604ba3ecc7f1025d1f363f7812e81371f6404d40098f9a00223e4c7c900111f163e280088f831f0400447bd8f7a0022401c2210abe15dc45788fb1006065c0e188f90e461d1c4568903108a0cb41c4c3e707110e2e1f3838a8a67158429945078ac6141a242c565090910fe200843e88871004221443d880210f22bac55f0ae915c62af85708ae7157c2b94f51845a3d428e0c3ed238110662028418a35308dc8d451b1847246c28d0c3ed234146be20591aea2a717bc8a9516b845645aa89ac7b12269431630a90c4a2b71b0c8ad50fd87fa43f2899c3e7226544a61ff912882bf0fc40af51e18b8a435a180c3f106010c1e1f88306893715b424d42b584720ad215cc23905710ade11c82b688a7102422950c38476430a24ac56d0929124e2b68492893315b424c435f87de0d7a1b1c3ef06c50d961f7836489af102c26b43a587da0e921cfc3ed073d0e761f6839c84c708dc131425f846e097a132c23704c90aee11c82ba862b08ec18a431984760c6226fc40b09bd136620584d884bb08dc12e4433880e10ca28dc56b0a3514662b585188a2f15ac28b435d87de0d721b0c3ef06c10c7611d831c862f08ec18b431b84760c6a15ec2390579)) (q (ReplayFast.packedGroup 6 0xafc9db8d811b42357c23b93df8586335a9edd3cf27b634441948daca7b70cc49ed53dd87da0fc49eb538387de33441f885e527054f6e19093cf1a194f66018841522b201e29ebc2e905be187415e53d5a73e090a9e8c615102243129dbc3ed07de0fc415b93b70569468e0f181568bef1f0c2fb4e0380a201ea6efc59b04bd32969e78ca51b6a4f4419383291c06377c68c85c70ed24f5a6dbc6b7234532969ea8ca506520c846db85c70ece341c9ebc3ef07e21b542cd938384ca3916005801702b5384613e93769b6f36dc01e93bb1c2239146ecc5d3263536de133937704ce0fbc6db837f1bb136de13c8ca0994b4f3c9dd8dc91b6e370c9c1826704f24ddc6525383a70600f49eb8242a7070fb415f8d571aca0b049c18db0a7af20643e19394a7ab4f3c9e9c32b1ae54f461958db4a79f0fb41f783f1279b0c5c18a859b2797005c1324db787da0fbc6db8d3f1c214f2605082bca78f024c05b53c58f2a0fb43cf83ef07e20afc6f485990c52099400a82b49bd30fb41f882bf058a0adc6af4d438ba64b3a67cc3ed048644041948327057e33e46968d431bd14f0e31380a905794f063e185fa8b1b16342fd53bf8c2a11029dec56501ce07f29ddc3ef07e24ee62f7806704c94ede2cc801504c94ed640b881d103621a43ef88d7088202dc2518636a767060c03d53a3812a4e8a9d8c5d3083d4ebe33d8636a75b14249d5c05d08654ea604c861508854e9e04a80baa74b15ec29653a3903a1f7c05d539982821b0c18e537b809247829bccd4b016d356e1f683f12731355e1f683f124d9355625f81209a87077c1ec4d3f8d720c5a69dc093017534de0f0815899ff00740ad4cd1a6f6099c9bc8d3b06520c84193832b19fe34fc6a18d5b1aae1c146aa85b302b2077c6688035048634dc6a5c7dd103534de1f683f1036e077c66880bb0122024c04a8d371a96189c15e4d57a6f234ec1958d5b064e350c1948cff07da0afc1ec83db03be1da46ab53a1809249aa9cfc81d10ca104a9cec1e121514e6e35b87670da94e6605082b4a72f174c0288424a72b174c8c353938a12468a9c8c5e308654e3e020938d826e056a9c5c04124d5355e6ab82d119a14e261f6863b01761cf40db83dca70f012486b53858b9610629c1c76907b54e062e28418a6ff1adc8d7537d87de0dfa9bdd3791a760fbc190837f1a7d4de61f683ef062e4be435c8cff0676356a9bbc3ef07e2016c12e53758cc21a128b3c4b922cd4dce1f387231175490e1da83c1181531363d78229248529d66268a751896128c53d4a75894a127c53a4c4d94fa31342508c68a6e300f42079259a4b2090a9b7c59b08624daa9b6c239046e0c029b5c4d50a354da63db86090d2d4a2e360928aa6cf1c8c3a453659e4a0cec83252e3804e472c9715363843a07129b0c303060a0a9c12985a8a6bf08cc26087bb0b014d761038544a51f039c947535b8f0e1e5c34b5359809e00c403d915908214d5e3dc8714a6ab03a40758026a41f483c1fd53538dda0d92958c22b09424ac29a8c6db02d60d329a7c841109148ce1dd9232a69b39c413c8fcea697127c5a65349896610c29a3c2d11da14d161688ec0a68740741688ecea68318cc3a6533f84ee406a99ec1750a35497e113925ea6771c848d5413f827e04ec10b53398086022a99bc00d002a022a99ac22507821eac1bb83f6a6670fb40d38216a663069c1d1532f8f0a1ccc39b90c70b514cb629291b2a6571eb43199306a57f0ae433692bea653033c08f53278cea03e424c5325834a487e079921ea6473b0c1618f8ea5e705ac9795231852648c2990c38b07f24c7e4238850a63b028498c531ba59e104a98cc61d0571482e116920aa62f0f5c32c80d505d146860d391a0a62b08a48b987af2296213c1fd47e983321fa2989c0df043a1284988d27521a3434408352af8f5a08ac957529ba536041a987c04f04994bd633a92f4a61b0bfc985c20f06c94c260a4821b03854c1e3908748a60b0cac74053038082021a980c16d06b94bfe44088b2a5fb0c2c89952fb86160e2297cc13506294bde0ba8518a3571ea48d552f581f20c12979c6db0695463624b918d23d54bc64568576a14f01048538086a2db1e9c10e8633016645b2977c16b0db645ba976c1ad042d4bae47f81c4a5d3201c4255233832e1c8c91981c48fe31fec3f852e791fe1d1a972c04501ad4b8e1528302a5c30664299458d8f86163296ec24f06020bfc3cb92dca5bf093c18292dd841e0d8a96dc5ef00ce10ca96cc24706d63d8a96bc2a323d703e48f552d5816e4b4e3f08866a5a30a8402787c91059064e0a38192a59f17ec966c7c310bd4b2e2928f50a2c3033c8b0528d87da4a32964c04122fe009a963d0851e6613cc83752c58412048a961c3c325694b063fd885307f54afe3138826a3fb086c0a5818f23fa0702903c22d240d4af609a815aa54b0aa495252bb9d3e09b473252b98296070295bc07302114ad61fc81c52567201c42b52b181be041a957c65f255b037c8b652ab859e403a897c7bb225d4aa63da864f22494a9e12c92a5861a009a0d1c1a3034a4302951c0c7229d49be0cb926ea543068c0d28026a53f06ac10b526f877649ba94ec0d105d14a6e867880aa533229443f52878cc20374442887d0fda20f446f9286a52f198406e88ad1166452c86788dd250f) (q (ReplayFast.packedGroup 6 0x15b42d994231ade00d42b38bcd0486207440c87df10ca1f0c9e384130bf203f4700867908aa36925e6c27704da376ca1b8d58899313246854bcb869e0972264cd631b1e508ca248d6f1b3e02b43ce878b0d2e0b8c26493fb1b2d13262d984c928263622264c6130ba6132422b8d948993100c2b585690cf644645e584c91799358e6c794231ac535be16882c31add51266c7942328920b0c6b15449806a367c2d9945310ce104ca2454538ad2363c2b6861b08a60074048800d006a1f8405d81b702aa342aa28c64d07c551266c7845d1b09369653a8e2c9b1f342ca2880351b3e16cc6c78da505a25124a298d7f28ab078c0ac54498c220254a245453806a16cc65b826704ee09b41938d7b1a724ffc6ba5451a55a35fc19c8dab064e50fc6ba52ad8ace15a4956544f83c6513609a8154a50b4a14121543388fe108a718c5ad1c6250cc888847f2897234c4348daca893159c2b4881d10361f7c46b80bb0c7606dc39e855aa23f16cc88f54478b66090aa22c56b0ada01440278e0f9c1e47346ac544383c6159c2b4941ea883187415d543f8d724962a1ec22d0f620fec89c8f50a877003c86b539b8b16161c9cd54398fe2061aa1bc041286b09f4a0054338ad615b46ae91cd1c2550c602e9196a85f172486b542d8c3a196aa15c6b9285304d418d4dc790f2371a6e1c6b91b85317e62e849f18bd108e02a85db0845509e8ec8574a84b15ac2b693f6a84715a42b694218152189c229541f8ed6156aa0ec6b90635506e00a80d681cb159c2b5852c81c7038c07287bca83315640ac5417a4c61d12a0ac38d07b54fe62b5856927f1504e2b585690ada10b42178599002a114aa08c38d07b1503e024815aa6b309ac9ac528981ce4a22a06c7dd0aed22fe45f8152913f227c42f540b8f5e197c11484a3281347fc1fd54078f5a12948b587dda3de1a1a3e2c7dd0f8950163d783f4a3ff47fc42a5403a4c61d1a659c8670fae32caa00c05b011532ce6598e02a7ff0d3c1bf53fb8ad615a49fd53fd8d6e469a9fdc13709b14fe6205915aa55b1db40f1855a9967217c3e188670fae21743df85d3196636d402885f900f2197c11192aca7ef017421753f58f521d329f9c73903660e8a933c7ab0e42499a9f8c237050d4d2e9a58b42a7d71edc38c53e1a59a17e29edc2710bf54f3e1a790ad06314f162f28d32a76b0cac19d8e50a75f025430893b4a71718749c5539f871a0d3c18a539b899e001c2125119a2324eba9c5c38d05754e262cd8262a7070ae42cc8260996316b4658933da506090a987c47d09554ad608080bca1bb025405b4de99b8a1edc3d14dc9835215126e2c6e30a59370e1c6831a9b5b02546d64db58ba601442114dad8c221102652c5d31949359630982cb230134ce1a782629a5b17549874d29869e0c6268cc6ef2679345604a861121ba1102688c26706fd343629b91ae99f300f42084cdd8f6215da666ccc9199a36d41948d18999b34546648cf919ba0ca46664cf999f2344468684f31bd23722688c329065637a46994d05843e4ad267ccd1119f2341468883291ac9344616b8d5a99f3344467c8d0d06763722688ccf906560ca46994cf98b7e00f41f68cf91a1a1054433881f1a220afc16283db0ed234b267ccdad06520fb467c8dc49a2316fc01e8c9104860c841368d110e0a34a26d6c2c5065216fc01e8c91082a219c40f8243066209b46d687051b8537a61f681e51b631dac1ee4d15999237a46d883291a2949663b38e118b8e1b526f4ccc91bd137b60bf807a9bd30c9c19b8d0c9bbb184c31d4dd18b8e4e6a6b3d187119e21942074d43878e2e9a67cc76905ba0f6a670c6130c6d335600e831499a30fb41f792f899930fb41f792f91a0e330e1f683ef06760c5c35c8da6996f0b441214cb38ba601442fc80790946108a648cc911ae64f3c6684cada24218da652c05127e1324666893bb194a32446c34ca5a7d633441338279196d32469f58cad194a33242d9824310321f0c6588c9108ce3642658c5d30cf617e2656cda108e63242652cca5192132a603c91990bf132962068cd1194a338466a4c919962324466b8ca599a20afc9db82c31abd324666493eb0b6633449dd8c9104f2090c40e881910ca1f0c4728ded193b174c2fd4c91996233249f585b319a20fb41f783f11966090c652826704ee0c9c12e825f26ee324465480150b3232b415e8413193a219c430861301261f8446b9388996733249f585b3103a21942098d80996336046588cc927d616cc659827924b22392659ccb119924fac2d98cd11966090c1338cb7a6ee3282659d3eb0b664e7a652d3eb0b664e0c668824304ce32949bb8cc2996333441f783f11962016c13285991bd24fac2d9938319a232946d04cb19992360466882bf276e4fac2d993bb082621744348cf9196232741628cc308ca11c46598cb70132185423f844099f3219c40f8cd1057e4edc66493eb0b664e0c9dd82791a86359c65282c519f1335666882bf276e335416293e099c311dc22f93c527c13326017803d00520c841958ce1195a49ac6644ce199a238446e893db27163772648cc911c2233829f8c47f08454fbe9bc8242a7db025422053eba70636729f4c5d30bf14f9e05d88db21d94f9602d9302a1c3438422053e3905a1f7c69d5383a70633441f783f1232609fc9ed53e199a2) (ReplayFast.packedGroup 6 0x19da5d3d3f907820ea45d353f997420ed45d953e1845e048a9e8c1ff0412046a9dec22f03cd4e6e02e8430a6ef19d46b55371a7c2104a9b7c1371ae94dae2448d6aa6c317542fc53478af6156a9a0c22f023538b61a78e2d1a654cbe05382b8a63716c498d531d88024f42971d36d25c54bde8c19360a5e31e4499752a784764a9a485c5a5121524262db89089a8f08a46a34a87806a2a1a976c03708254ad601592b4a58716fc9b852afa68e408293bc7a72681491e25192aea4731ebc91c524584524912401c3b5100524169bb8904a3f713b47114d978bbe365a669c13d19a5321e1158c86996f00d465b51b9806e1052876c5b721d944462d69110a34f0fac9de5167879e451a8b0c22b248d456e11191fa9ac716fc6b14d5382e2354a280c4b30a01447e017911e9a5b09cc69651138dce4daa87bc21f24ed4106110927491e30ff447848a78f62229a7a2c2db26393c5e07791669e2b07fc10481209c7738ec78a89d7075a25da78ac3af078e257a71dc9c513d60eec4b04e35847608e41ed8e3187c6069c1d24e298b622392713c4ef0829388e2dd84149c3b112c07984949c3301040ad4e0f8dde4bda6fdc5df0bc21e8a04ec0a1013a0c0a242c57725fe12126fbcc6314f212846244dd78086021a6eac7970f221b148df4dd380ca10ba6d7c01702de4dba6d2c61f08a5365e30b85c10b5135d62a784dc9ad7179c2184d5d80c2085a6a9c25506c5354651f852514ed353e6358c590a4a2bda6a6c337064e3c6a6a3c3f3229a23b26a2c22f01d6085a6a0cd4106520cec8224d419e9e0cac78b4d3d9a7a0cac1948f449a7b3c5419d904099e333c4825833b1e3933c619583291eb93286648826b1941334e106820b197f4a2c18d4cbd8ada03bc10b4cb1844a062264dc21f0452089451b4adf9936053c0a48ade99372a540a68b38991f19b42d44c8d8f22209a643c0dd094a43448b54c7184421ec496148fb8f6223ea45cc6330f4e1a1242cc0df0946197c24247f581420aea358c7b30e211ab62b492ec8a6308cc26081208a0308bc8b044ff8cbe501a267c4e509e213bc70293fd1bed04ae0cc812a883f08840e1412b84420712072c8b910b244d203bcd390be6039403b812b083e33d42648dd30f3a1e2c2b685f308b611cc2338e1d1c821a542678e28883f04ac03b93fd1a721e743c5856d0be6107c67884c908b611cc2338dd31c3238ec34a8e27099f11fc33d8c70883f01dc2e593871a7213f42b58d0b1ba63142095c47500ef01dc0728d851a1634e4358812b286e16c401e841310be1f0c6d79394883b077c05082d725c904ae3cc85f30f161c6203bcd85025601dc20f93f91ba616c401d841510c6228420e8d38883f0ca46ba407781ca01dc1948dc080ef1ac403b805b1b0a374c0728d390b6200ec20a885f0f86217487185690ada1ae419883371bae379c13e834f1a66097418c83170b324e54175801d071a114c11e8d6b024a387220ec5291b2d054e02d80868257054c6e985670ad6038e628852318a901de9fe80771a7236146e985b10076105442f87c310ba223c3df85670ad6054c0bf8cbd09fa04ac0718c5c82a703946cd41298d7234a2071c2271a9215740bf85230bea32f4643841f099e197c24f87ad0d521ab445d92f080ef039469c85f31b0a374c2d8803b082a219c3eb87f510ba1ac43c585670ad61e642b4856d15de2bc45758af327fa01dc093812b025236fc35c8d290e3101de20e83ff0aba054c07187bd0442066421d84ff191e32fc71a80770a021284057929a89ff157427f84fd191a43dc2984a8785a232c24fac38d28551c6e6388c7d09422a1a358c5f30d62354c4fa84c91a16334c0228c9b1aba0cac19c8d3d1a8a04d438d4c9b84261e643838d4106c60c8470749f58d62354c19d8d5d06621c1c6a046b19a7217cc3588d4713ea374c6ea8c9b02fe2bb24fac56b0ada13246858cd327f6117c6a88d4d09fa311c23f846b1a9d1ac669c8d490be616c401e8dfb0992342c66986b127f63542358c3ff0ad613f427089f513ee105442e87bf111e4e6c2128813009a1a943588d5d1b4a34f26fdcdd31a7215ac2f98c510a3a1e2c3cc84fd1aa24ff43884dd5808614743c587990be649ac3884dd39c4638c49fe83311baa37dc6e984e50e0e37ea6ead3fd09de13a471a87071ba938c67118e3106763812718ce23028a15ac2b484f32372102c8ad83291b95388e69c8e310b26469c2e585c908ea116c233911309d6388a718c4192825388e7118cfd1c8e0b4471851138b6633c470c8e271c7611fca259112a82734e42b5856908ea504ca118cbd09ca039465f5423828a42942d98279029a466aa09d43b09b136266da886f103934e62b5856d1b12473469c52cd8016435a88cc1df25c935262e785d50ba635242e9856b0ada47346c44e2d802e0c62707c8791a79380602194349a9335242b5856d0859376e05082b89b5f09e46514da5808a1e4c10681352856009c050871b074536566ca8321065e36ca6cacdcf064e36ba66dc4c908f2336a6c7c05b267135be1a783169ac700f4209410b8456042a6acc3771a630624663c7fd07ed2f3696691868993363c6cf94491ac613246988bcd0ad615b42ea85d31c1d2f36a118d6f006a16cc5e68cc7288a09e488f881d0faa219403c88e50202380422a8e2c979b)))) (q (q (ReplayFast.packedGroup 6 0x3745f341c982920722adcc4bb14f556de19b8f4eab6b089410d8a489e433c841949026ab6708b42bc55b1834e0f441d055af894a2bd2ad6d59b004d47563cf879d2b06475413255ab826a42a2ad4c14109b9569eab0851aab4b16fc9ea557d807e021aa34c21b029251a2830c2310b013a7674e957d20c142667a6833b2131568e2308494ab4354741b254e98f221e5ca744eb3806a3acaacfc4bf08f5550eaa18af2ab3b0ecc605559b8f3e1e7409c94beab330aa4055549b835e526aacbc23301de12dc09055958f5e0fdaac9c36104fa0d92ac8c0a72afd563e2cf85a30ced41161939044a06b40d4195907a869305941a4558d82b2050aac5c5e70869562635c8318ab0f03bc24a55858f220b5c1d0957ea24f00bc893558380c65562ac0c22d0442089c54a557f8c420af2abec17d1e9955ee1198580aaf308bc066811aaaef1eb4a5055758bce10b2a33c20128cd559e2c79566a0ab4154790832d204d2fee0b3816517f5242e6a9890aa9e353eca78557387520efc1e08b32aa3f0804a8f557185c60ba41e882bcaadf2b9410d8b3caadb08e4171556b81a2047a0e4c3bf2a624acc0e4556985ca0e8415e55678b2219daab2c3bf169d558e2db945296c70efc1e08b62aab31e7c3c8879d0f125562aa4c3a507b9531e3cf879d05f20beca63510f8f3e1e74aa494ed221d55860308430aabf12f408f555d8c420ae2aadc0a7042d15c68f78570aab346941325557829e2a82962c1ff258955560128023247e46faaa9c2090749554611c823b13ca523c4e2551d84025472a94d5290fed553e0b08364aa9b06640fe554ba3b60d92aa4c621056d551e0a78a96aa8b05240a68b22aa87127c57555418f221e2423c876ea61b08e411b823b261954fe1df87e8aa7b149455c553b932e26542d454278f52509aa9cc7690da954de043804308f554d62ef860aaa6704d49ce5531843e0efc1fb552f846e0a12a96c22b094215e2a95c4790d3154a60cc87eeaa4f166c2d08676a3ef052c11283c711d6214c42b87fb100e47daa92cd6b0a35548e1008516aa430d841af817104c14cbe1cf932f074154463d49510aa3f083c091551d841e0482a8ac7910f2e0c3ca8a8364aa3712fc08f5519877e2ea2a8bc0690309509e1138525029a509a8ebd1d70ae9545610383a4aa2708bc07780cf09660482a88c1492941543e24e9328aa1b185c32d550b846e08ec1af55098c42376aa50c21b0aea22c445787fb228a47dea5081889183158c8fb8721114a2302a83c55502b1323e3388c8eaa0b052c2b991d7030d540e0ba95031a3134c61bb8d3096230f345884d31844a34c2a81c6c306c951be0b2822706da51baa80c24f06fa52ea698c149077e34c2a7fc24f051153f628b851302e610c2a7dc40b080e144aa7cc23b08161b0c2d454f79776127c5da4945928625142d454f5807e022aa79c06506c951f611c823728892a36a3e8abb029e2a32a78d0cd0a3153be32494eaa99b1464a668512a9db029415c54eb897e1a62a74c545040e146a8ecc22702ca4762a73c74711ff23fc0e148cb82ce232aa72c8471019538e420834aa9c30f04a3151dba456476aa6fc14b038d1f163e280baa9bb0e3415b54db89761a628ecd1d90ae553660ba83648a0f05ac28354d7a8e2496a5adc149029a2d6a755ceb706563aaa8e2d1c50aed5356127828694af089c1118a56a7eb231c9fa521b845e486aa69c4c70a0d53461178cbca99f03b4a6554cd82de1372a65c47929551f4e10383648f8301e43e987c0a40b0ef494048a78f62481445354c98f5a15e22b8c7ad0ae1531ea398216a8c30144a3093e8a98b43940bb54c38196432a3f8c7f1031153063d588ca998f08940a483bf198e062aa5fc13d042d52f60d981ab09b952ee0ba8362a973010c0a954b79c3252d600b8086a96706dc1f153d5807a4f52736c02f007a39b2a58c21f295f0f1c47554ad914a2142a55c233097a0482a54c0351d124f1aa53c03501723a266a582429cb7396c1948e88a94b06649759306a94705240c253b5a76a39741948e8a83d7154c1f141c7838e07a40e4418f8072090a0c5c18f03d6062aa50c1f10385200e3d48802a93f10c407a82fea6ef52340339376a93b176c02a8825049549568b8925497ff30b45ff837115e9526e0d590c0a93307941f1546580c6098a92ad4650241232e1129254813f027c4655497a2120d92a4ac0590a35524e5548149161952462a68c28a91f06cc1d2548d80ce0982a3fc06328fd51c60789470a917013ca295489986a4a0463e5473841251cc17f548780ca143c219548580b601641b2541b8016506aa41c37716cd52065d483771571232e0e880d690df01144654825904a21bc894547f86aa098aa3ec149162551ee0188908a50308b4940547990824d42a3bc05127b151d63df8424a3cb08cc8f254738726029c92d547181420bfaa37c14928db47642bc546b829a0622a34c18903e206faa33c20f023551960778676a8c73d4489c88a6a5031ec494088a6a8c3466403c545f8baa4c6a465c1df1195517600e80d6a8b7033c1f15459827e137a05ed0dd0fc2219c97640b9817a000c05c54538062514aa2bc05d2329514e03c944ba2b22392a24c22f019e046aa22c0ed05fd50d61e08b708cff22cc46e867ea8470f2c617541397520f045df53f985f2) (q (ReplayFast.packedGroup 6 0x5a9607882baad47358c44584a6ad4346542f1956100ce057ab4fc5e504c54ba618592e89117222c430569d8d6a1acc3d1569b843a0f3c05981c4ad331cbc1d25697878a0fe2b4ac7b7224947a607391e8ad27193c34c56918dc21b7c2d446858cbe128c342520f8452483a87ad0dd21ea36b2b47c22900e6483e9078108896b12d433487bb0d391ff63fe95daad1b1eb411584a50af15a2e3b693bcad131b44358407f8dc6146203ec07f000201f2663c377198d011e02391e0ad0b16642d09684ad0f163c2c994fd299a5a1626e80170861592eb258f6f84ee3dbab41c5eb0f4558fe921963eaaeb4b6c18286752ae95a0674a8982acff12bc993567da6da009c8e5805b060959ee11b8306acf3004400c8088acef08a4b10567584520fe26a5cd4b1a7558fe61783a9183958669078106a1731adc26b4ba5a1720ef41d48ba4a17342e45d54f5d9eba424ab0bd63f2c32585aa09d41328470ef4a115673932a265c013562f974e58bab38c59b2ac159be2c785990cb559b6044805700ba1262b35c4a31899592eb258fceacd310b4030c43300c2209ab33c21d079e02cca52566587821eaca019334acc7186432d56618f221e1434b549782ea383c87c948d292d4c868578fdaa4231e443c2869a83db1814300914283d30eac14987af0cc207a417981ed03e64c820f4c8352296211c427838b03d2484203bc0771b3d597e3dc8580acbb1824b2dc7b70d3959662f1860aacaf186414f5649880e5922b2ac2f91ef9310e3d687a91885594e6358c2b078e2d2ab28ced105863e6a713c02d1c4d593e2d892ecac2b16dc97653f98c424fe2af2c1e12c2956d611195b4aa031b94a8055038dde540a928c66324a136be3738daea3f700c48fd4cb78b7232daa5dc6ef297552362f7948ca22705bc88951a187aa4682a4ac05d29295326af294c89edf09a47b753778bd24ddab26c03f2a39580e3459602ac9709b47b156498bce16a2b23d10b081d591631a888911a9590e08a86989dbf003c00b808a9d7b3af476f50bdac4e42f41618ed2ac8309b47b84bc18bbe17143054abb95762f0c2918bc0ac7f585c27684ef1e1d2af628f85251579428e08a82e89d7b428c16882c51d7958f60088019011558ee24f8a00ac7301746b5563792063cec27784e11ea958d680d826d1ed958ce0c691b58ffa0fca84ec5e7091a4e6a7bec05b20b93b8e2758ee29ebb42742748f5c9e0f3df478391b4ac5f58bc7f05631a01a09b47b5562f84da3d92b16c68f023d58ae076811a902317a412f46818d02576a092c615102204928f8c7ad23e21a12b0fd61f2bb52e5e2908b968cff1eb433f8576a7f317a49fc54f7a9ee2ef2b14cba911f62eeab13c2c52179589681082791cfd12262f384890ced1a064748680ac472dec5b483c316195886b0f9210aa87550c57a561f91d244da9dfc099277d203e02a880e930b08e417049419282261429189889e5b3c8c79684e71e4d3dee13a8e5e9d2316f48124e678b66427a730cf7b1cc209dc1348e669cc339847484f7b84ea09e41358f7aa0d316cc2dc85bf212141762f482609d4340942798f0c9cc309b47304e978b7a16fc7fa4e5d9cba13cc27490689cbb417427590589caf3a5c7298e5709ce397274bce9709e613a47504e979d3213ac74b561d8cf639fab0dcf99058a4072b0cd01f09e63c22b0bcff51fde13c477f5615808a434a74ad6151d2a39f2b0ac27904d63dbab09c2771cf9584642e886908853df68da84eb09e63fb274ac27904da397a731cf7d1d2a09b47314f7d84d609e47be444190e21102b07ce7f058a39aab06cc57188a127c62a560b9ec658261358e70ac0f39ec1358f6cac0b403c1628f96a39326548e489f113fa14944a656038bbe58062e0860aabff3e6c1608fe0abfb547c9628123197a5582afdce7b04f2406aafccadd281b149461252bb98ba14845794f798f5a5032732cf7904ea39927bccf7904d63a3a7c3cf87257539961348e64a39327f44ec91c912c53e1e13c826b1f0d57de17c955cab5b08ecad655f59ad6578c00b84dcabe701440278f68ab531b0cad455f18072394a94ac6130596024c94a80b69f0b3e1c23f8f84abdf0b4476555e7a03e0ccc7e655cbab96579aaf6cf9b058a4082af5c2c51f2157a61628f9297472e8c59a8ba9076e302aae5c2cf05823e72163c2c721463e727d4d5cb1f51579e7c782c51fc557963d687dca4271ebc8ff9212aadf4bfc9474ba3aade0f0c1d68ba2aadf2c4c1d58b2a9f535604ab74edf9dbe0b0c7d455e38f2e179ca7e9574abc308b41128af2abbf089410f8a96883f066420f55d79856575c61655dd9d9e406c7cc94a98b6652a2aedc7af07f55766ad28fee97db06640cb8beca26f1ebc3424f07a26e3c1a8f7d1ef0d05061e1128186abaf127c61151f98f5a47e295cc21b2571575611687b10af244e4905411d88f20472340c7af0d01574e2238494aba31ebc34095cf91d24842a61c0c3298552a616194a8ab9b0804107811c81830a9406082e2ab975604112821f15415726068847aab8f0a8c0d383d1074523fe391819711fd566e3c881ab2b360e9247fc8ff0e91564606894aaa5d30ecc89992e90fd11e763cf879d0c420af4ac880a5042d57162508c22ab871944ab655c184720b7aadfd103057956f68848d18ab7701541264be781be) (ReplayFast.packedGroup 6 0xa86021927c827719ec2d785ab118a0a8444388890f7e217c9d890fd081e45a447284e7006e32ec2318c8a800736a42d78d01000637fc1508e3f084213cc2738d2f1c7210fc2848e0d27621efc09d885d1c42104c01b86a4887f04dc2b1855f09b2151c62e44218b5e37fc1508e3f0ac6157c207885d0f7e223c9d884cd1c1a38e428484210b15000e23c8002827715942b08588800712a46808da90b5e15942b084610276360c2228527276221b43df887510ba104c0018037087e33aa222cda90b5e139c2ee84f30a3a15942af841b0a12111433c84a71112217c20988e5006e32ea222cda90b5e139c2ee84f3013636342228cc1199e1b2c09b85a109b2153432d45dd99de330470b413b9a0211842548da919d2339c6f8812f10ee21cc3e3886b111213346628df5195e04ec2ee4ce988c212a46d485af081e21743df888f276213342938cd90ac633046848e168a4f33a46608e06895334046d4847908c216bc2b2855f19e60a846738df1025e21dc43988a110d6222429393b1198a12a42788def195e03f468d804124f933ce6fc8cf31982386a662c5650abe3312684c50918a134062398da299ef186c2d44cc5820212a2352c4370d4911162d78cc505b600f4209885d10d211146b04cc58b5e3364660c037025e21c42094cbb99de1b2c6748c930b3632ea645cceb1c2e579469044458aca158404c8615088904ee02e8c8b275a14242cd93f709ae467c0d6800f0276021c2968233197932ee9d68cf2996b09e433d85650abe129c44688cf0bfd23162b2855f087a129c3ecc88910e5026e04d88c50fb1325e3db869498b71b8c38848c58b8a172462d849d0d3219ec4624c5b8b92368a462c5610abe31a42a38c648a4f158c2af8526913f15942af867b05a2129c444888d11aa233c31b85870be91f6604d8da90b8a1f6440ac5610abe153c2aa8c628fb30cec0ac8d2a8f9b0b3c86f477f88c637c204dc09b1b051a9e3668d148c5f077cad545dda76237ba2d5c5650abe5b422c5c5610ac6316a2c4c86d0f7e21d442e843f0006104a210c54718f10a862b1855f09da103c0fdc89f0a4d026e04d85f30b9a07ec14ec47919b107ee2d5803d08262174434812f03f311846c6412f8aca1584b69409b9b52164c1508cc10b8233dc42e88690136331421e803d2daa32d465d8537235e0cec64b409b90be22242b2855f1b4612a4253810101fa2174434843d0b5600c48f18593013601ac9ea82bf058a0cec0978cef1a12333a097c62f08c6348204dc33b0ac621743df8565084203f4434843d0b5600c48f188631142231443387d707fa164c0fa81f903f617743e6833300f6099c135829d0b121a9c7048d0101361ef4097858b057e3434317c6cf014602846b4429d865620dc0fd878105ea21242b187bf0aca108419c8869087a16ac8f190e307fa1df40fa81f9071218bc2c5812f0012026c309829c8b171e043bf88150b1518be3c0877f03ea07e40fd82c50c5e026c40987bd025e20523e6c56310d210f401891e307fa07d40f781f903f6157c03993d5058a0ccc195809b0f7a1f343fb87d88bbb158c07e81ef03f2157c3fd85dd06661f660c484ed0a4d17762b187bf0aca1084434843d0b5600c48f187d707fa164c3c0877f03ea07e4199807b04ce09ac2ee858b057e18bc40986a70fb200240488d010d9e34366778d099a1a33aa680cd1d1a26343c8a98d008d9f078497246cb99de333c674939319e5162e434843d0b56478c1fe85931a12162c409862d0d9e382c69b8cef272633a22c5c58b0d95382642e83fd0c260b1440986cb8d96242267bc5ab11ca331401e9168998333042d5803123c638dc2c98cf7235e34ac2798d6c99ef15942b085371c3e239442e8869087a10fc721809508f233da150c2a11b5135b62b08c52854335b42c985ab0aca158c150804d00ba38cc207885d0f7e21a44478421087a13347048e071a1a3422719c2a100ba01342b2856309ce358c42e87bf08425b5c70442a185424c0c6844e0b89da38cc6868e1a9a130cec6844d6d854216ac01e91e31ac621744338869103e1efc70585c11c725b646b6833b1a5d35b62cb85950aca15840208137004e024421f8e21014602a467d8d6d2202099c04256d98aca158c026805d08423832705cd6310ba1efc2b28563067634acb6c804d00ba108470556d98b5600f48f18e371ac6217443485970b2a164c2b28561008204dc8d780270a6e024421f8e1ea3c7139c8f142a181fa16ac2b2855f007a0a8420951e3882a478c26646a599f6118c71044cd8ac2158c35284ccadab15842b184e70d4a5b5420b56d786764e3c68e56d5a3c6133221ec5650ac2184421e53b18aca158c9d856d3812a10fab68c67b094d5b3e09b8026ad4715942af8c4a8543222c254419b8aca157cb514097a1c6025c150819b0f795b3600b825506295b2e3088442ad9300ac03c56c7878e4582b62c7ad0aed229e11688a6ad871b443698c8ead830fbc37287a2a49b1b5c3cb834d048a0c12320c64124995afe335965cad7b12e4076815f2d6b019cb5a56bb8c0a18042d456b98dc61c4a855d0ab04c95ade19d832b1e255ad62f78430ad6729fc0398af6ad631bac28c56a58cd6057cb528300ad5f4a2c18b56ad961a01cc54b56ab802a03c4131815ead531afc35d87a2ad4f1b9c3d186bf0a35))) (q (ReplayFast.packedGroup 6 0x4b9e195833906763c4278fcf1f06520cdc81d4f1f9e6e0c9c78f52e5898e1dec970468581be087c1f285652bb6502c42b954d0d0906e606f856510a6215c3fd87eb03fa06140dc81048d0b215446e885711061fac3d782290d0a197c06f85ad0906041c30880b3015e18ec86d96ca90530dc4b0f42c9859218ec41490c4a583065c1dd81c4a52356f4882527d8b22168436a52738a6e4dfa932c56b2521493e0768d55845e033c6aa431da5160c7291bc0ed0a621eec26084790d351b763e486dca3df128cb1051e381da564289cd0e502b544a68d083a10e661b5284fc0412d9d419e1f481650fe5224e2ba84f9112622ba7bdc7ab03323412796c0df2cd53ca633484b10d39390e3bc83889c6f118424b4e3381ba041a70fd6b51c1d386e40891930d39385e2c7859b0da9383625291ef22d5382e15a80a52ab5382613496089c0f3dec7b14dfd8dca1c623eec6610f5a5a3425287dc9bf31eb4b4684a5252d37d629c84d69be339747964defab5234626e4c18b1b4708949604d698c121a626b0c6030c0e16a2695d4c5042d347696980b4826f53ec28b8217026e4d52689d6b7207e0ca47a04d0f8b6e16c42dd909e9a1b13842768eea9a13416c83384e91e51340623f844099ef08e4b3d4cf39c1e5234a5d4cef87de05b4a5f8ce98dca0d82669d2a103cd33168df8696997700cc0de80ba995f16e46568cb699130b646ab4c838f6e1a6a640d0e51c313176112822914890e6e1cd8cd296bf0dbc1238f629607024c3de4a2789fa44a24fcc56b0ada066a462c47f09fa311a44dd2d511c911062208d62912316cc13c911f25063272443d48d01f25ad23f4d68d2272576a3c0c7e9246e23d23bfc6e30a251d0e452889a8d9754a40c4448f87e219cc3d141b1a37e1a720cdc5e30859000e00185650ac231242a3819a835b06c40d64445a5d61d1a0cdd6a30007000c24e848f0b8e170c34c877f088e1e0424786cb093a11142af8c690006171c2e5877f0d8e1df40fa81ef0eee1d7462a819b18d6153c23d8e3f0e8637fc5a580ad11fa13bc40381c0891f111424780030eba1b523c0c4450dfe000a3bfc4a90d971ee4222448f888a1ee425480030d6e11143c48785093a111c24746a5969605245794695a4c60fe2247c493091e209a314c8910931111631484450d9518a622285610a8e314a246c1b310d6136c246458987ba111c435455d8366123639c83a0888b162422285630abe2c0c2b185890abe1114001848d16be15842a78c80891b158c2af8c39029606dc2b1855f144e28a42b08c810efa15740fa81ef0eee1234641872d2d8605641bb8c891a261bd43d141c986ee0722246c6c7091916262a385888b17178c9d545898b16111624e844504061624254852b0b01066e00185c30b9619ec0cd8dfc8b1316242a680030efa07d40f787770abe1b8c89685470d8e153c34a4589888a083c00186c70efa07d40f787770abe1e5c24885190a562bcc2a7854d169631ac246c3cd0c5111162c4849d196a16243c884450d4a1dfc284848d10d6372400186c70efa07d40f787770abe153434acc6b15e62d2c34a8c188eff1274ae946a58a8e162234ac3bb0c534b9c3ba45898b121112268c671084e1262222c0030ac2157c24e84450d2a1e5c26886b70a2e08042c08c6289a31e5ca7d866d0006533424684d10b96435c008964889a319a40018561110e323c2e385c30c52066c2688c648d2b111400185610aba157c24e88270932084421387810d4a18ac443877f0b861a546319061093a15845788b4918ca052c33d8d2b235e324a3bfc4090efd221e2b089f88f0310242e590d700221dfa352c4610c5337fc71f84ef09c234bc8d78e38889f10242e38cf6888b12742228cb484235a7435b86b30422145a222c44f088e1112268c67b1bf9113e001849d09a21adc3cb94fb0cda19c422785a8888b000c2e585c30c52066c6f884451bf9066e352843d1c3e19ec0cd46a590d221746b146298006171c6d144d18f2e32bc28b848d1919113e2af854713f9000e4628547000506b60d68026800715942af80031895026e26886e729f9000e46286a50006026c3c0855d03de1ddc2af849d110e102c62e84d113fa323c65d8511084e17742d4844f092e209c5f1821501de1e8c53d87b718d220542a68c2b2ca65744b3a862b109e18a48a592729977323c2498499089e083cb5885a898bb158c2af8c5c910f158c2af8cbb118a36a444386cd18f13236103820f191a151265dc8c50d4a12746578cbb0f2e1e44246935d0a2d32ee24e88c51976083c65a4cbb893a1a9465788c50a2e1e3c2478cb5888e209a247c209091e1512657c5150a26083c3cb84989927597c3719522991749941fb48c58952154c6d4856118a615843668c668eff11242d446a58d4a15842af877f18c5227e24984950f2e2246107851a911f1cb42a2477f8d4a1dfc2af854d18d5221e2b1855f0a9a320a3bfc77f10e71b346d4486b8366493a3bfc6a50d97157c62a46a58a8e14ac2c545dd8e621cd42d445ab81de12622c4c5610abe14ac63145278b76478a254c5610abe318a253c0ef231510fe008802302ad108600688908277178437385a8800710846d48003027610fc673877f088b19ec462443f9b5210fc0014421800636a404d841908ea108421fc5af113d10862d78cb51925) (q (ReplayFast.packedGroup 6 0x34644cb8a030c125d14ba396ff25322822ba2d745129d5d1e4a789ff2e8b27cca2786c90aa6155450491f712c95d0e25d89fe932f280c00d8013132e5d0404384bf0c124922ba0c609051d5c76140860aae2b126c261552d8f6e1824b8a482f925a08a436497390f6215e441788b313de433cb8e88ab1351513ea27894ea3ff12f4ab54e09a3fe0fe2417c0df094220bca964e079c12381a8eec22f23b95cfe25f951eae7b1b941b146cb8ac21b2aa25c03128955cee3648d332e761652365c14b0d9546ee39783d323751d0e283874311e93d1e11295da8a0f131c2834f399e9e139c79c4f43880e10242058f471e9611fc7a1441f8292107a072c0e52b6551b6113946cae7704549a15739925a128425289ef2e475c8c5015735845e0334b1557299f1a0b147e84df9845637e2a71cf8d05863b02a60c22b105d4a661e286c9236547be3dd84c10d352126a718848a20f197c8f750c5880e102424e849f212f561c4f7508fab4a3f0a83fc7ab241d41d61f289dca0bf1ebc34346c98d92253c29089f28d9327dc28e86c8a07b41fc2709070a027087c0cc81c29f571c843d587469f4b02cc6824f599f320b0c7674ee5841a1e8a686cd0d1dc9288e1348f6c936f1b941af499d88fe4bb44388dac92db069c1ce495186720cdc7ac4595a07a25b42ac85a50b2a1b541d38d3300d20094009815b2e52288c4a88fa5136e0d9ca6089dc92db16940128595002605744b686d5202525b681e876b002600940ae85a52e5226744b6895107a6052418d96ec9f4b1694012840508123e9419983212092425c847831b1ac60e041c6885d25323eaa7d2c5a5004a1014204905f20b60c6c6b18381071a21748718fa4a0bf441c8164fa5a0be43147d2503d880a40f48378d6310c2235cb9a9739081641f42049075080a41bc2d280250b2a004c0ae86d51e661cf427490ed133a196484157398b4a16542ac86d4ae6b009400990850676056c799503dae6a0ce41938337207a358c43088d72e720cdc19c85a5004a1654009815d0daa3d62b9cc0250026102439e815d1eb23d243b390ed1ead40f62028013207a513479e573782d2129489f573586720cdc2d280250b2a004c2ac86d502b63d62b98c8651ac532b601785b9195a090aa27c37713b94a6687190c4a0275ca44f94d33880e102c6998fcd289e34644fb840b2026169401283211f720c6c1c09299098e27caa27c9b106d22772699ce7b1a6616942ca944f2e623ee41938fdf2e671dac36a57318b4a0094b97c37d0631513e009901f06560ce419d8fb91fbe513c7844d33803616744c1826b04f209d47b6901b1f9a34cc382972d9f720cac80f544ba89601eab95c78f0f0a1c52addc5db2b755ca6202840b1e76423c84dcf5909d2426ab93c7132e4b1e3c3b756278c56589a447c4090816223ab1bc51d2c6d5c8e25884070812495ab90c0d105bd48de3359236a9f711bc09152e78a5a371428d4f1fa5ce3c7a407c611101d539e11192b6a5830d5c131525f8a46497a94cc4090816272443589fa945305248e249bf880e102c0b28167137e34645145233a17a59ca911c65f23f114d691192990a691b2637194fa888b053c36694e6824b0eec0cb872307ce1e9c32f84a301be15949609233088a2004318884510fa22ec364926f244621642eb8124ae3f1b8c29594faa6cf0eec9b3571d8cea101c20480f909355c6e20384090cd2126a92bc669092542c69589257251126de203840b02ca059c4db4a1781f242c24dbc9b71a32285a662c58f0b3618046624887910e0c0ab8cc4b12d695c5e832832f20f54c7e98f94b0ae2b19448e9571386723c7ab88d2f51ad60c122a0c7a30a825c1a3b0c7610eaa1e8ab87c4b32e1b1184413570b85b20f8ab84c5c72dcd14fe29f81b49117222c2555707ad5213728e7c3d1239d5c1685e8978ab3306bcacc5703893e2dfa8e2c22123895c060779590a35708848d556ff8f665bf62968718adf712cc9cd56f98bd61b8c9d556f78c4a0e5415e533980ba4ce2b7ac6692c7152be119965ea7eb52bc1e393f510a15bce30b86190f455bc62e396ef8d6e1b52b76cf5906563c6ab75c333065e4212b74c6570c8a16a294fc2f7253e5102b73d1830b52187418156e596b6053c55156e3a54208bc10b8121017e432ab70c7b30e315b7e30b861d24195b763dc9060adb70ddc28f94e0adb305bcb6756d78f2e1e2438c445181e61142963c6d10da616a2776c23302413ba657483b515a513c696384f11e5e13b479b44f189de13c48384d0d9a1a3ba42738eecada717ac3718434ada31b941b256cf8dc6145a0d8c7b70361582630e9608ad6f0b6498c534f8b424d3ab51c03b082559ee2d885d526e159ae3da869caca70ba405082e0ac931e1c3cb869cac13510415b80a5060911462288826ab7b4424882555b8cd2562aaa6d011201613b47f5552981da0c12a91c0ef0cd212e441351898c3a0b6c3fa42c7874e0b1c8c454d9859e0b3476954c596d2296c0398ab8a97f1bbca6c540b9f7e0ca47874bcd979a38a29f1c5372b514f6e9f18d64a7670aac39b83a4a69f0a9c48352f3876a0c2c97e934f25e54e5e2ea93da8f7b060c701426f809e09ba265c05108061efc3de84cb272d09be13793b2a7ab46642fd53b1890e5ad29c9c6052d214d76131919300be0c0a975c5cb0da9) (ReplayFast.packedGroup 6 0x1e044d58969126d26ae09289a70f0212942518a10933724a449383ad123d25be8b0920712d3127c4974933875e2642498c93112b60eb44c8493187560f0c4af4919932627ac1dc89c4922f268c4f483ab13a923de11d8239073a0e7c104879119ed23d6114910691830ebcb3a48a986f65a3a3c0c0f90cea33da092c55502491b6e2a384528a0b169c2cb85a30b3e54ea092c9a728fa4db411b92f50472443417f80d904061e5c986823b04121e441d2820f0f1219742d380230032007c0088a1d0a3a154c2a384dd16ba1e044608505015a035c23c82bf05c20e9c36d8a15145a273c48b896f024a28aa36dc9a726da08dc11c910d05fe1e5c986823b04121e441d2865d1152274436d895e91530afc2b289a726da08dc11c910d05fe03643cb930d07ce22a44bb8a35138608740cb84a302d64a6a454c3e70aca269c9b68797261a08e411b82ff01b2197488687231152286450f8969136a06843d3821d25dd22a64d3936d0f2e4c3411b8239221a22a448c8971145e049610e8124915323d43a181a111522574404936291832494493893512621d0c49947819366282c50689cb0e86283a282ca250a0a25744af89710e8625a2282c50513a21b6e4d589cd13aa275c1f486db0f4e2302282c5970b4608e44cd862b0cb60b7c1d38505138228bc3a18a1e8a0b08742828a210f0228c2282c19707ce08742b287230f4e4d9c47e88f7110607f445d850510b1266e11c90bd2ada267c4c7899b0e871b6c3a14a25942a28b44e7896f1456289439083bb0f4e065c10e844496bb1e5ca924a1d8b0211bc2d385970b46167c11c846d217a55b4a9d4a099d2a0a244c04a0385863b2a4ffc329037d27ee11c932293ef08e417082df0c5602b4a5249f3829201cc0c549ef8c5655b24eed14510a20fca4e4c0cd2b8526fe11d823907a647024d8c0d52b8126a611d823907a225b24cbc65905c1260e11b8f6492cb1e9c3198744929f08e4b90492d844601cc0c2474d9c860d2a203c1b3080d1d2e3a687710e95240e0088019010d238e18683a4917f179414091a8913f142496d489987420e74447c6251bb504161119219020920de116849f0cbe0092417c6f30dfe1e8a3fec5d50b6609b42fd46c980761b223f8c7970f121c42365c6e10be11b2645f84148b4b3cec4819637213516763d5940307e9165685a8fe48a0f004c39987372d75102e334965a8813088410f821d14e1101e11d82390e720e92202c21f043a24a20c6c3c1077e2d720bec17d030239ea036cc9b07e500963d794088043146c296401b844a1ff46584013929e004c4ee818d00da0084a2786c90f5e48141de8225137e35640a68a1c8027006c2bd8013004a056c0c6894f080a27ca00dc6c90036004c6998087295e11b4b9d418d8d92006c009849d080e34cc0c694af010d101e24e8021289e1b24203840908160634b8f89f720ea253c49689f302ce128c11189ef0a8e12542aa89fb01b21b2c4b2418d93fe0634010440b893a102c283849d080e102484b45078042127c4ff440b880e1024ac3802500265c7c4fb894f13de27cc0ad859d029a3d0c4fd406d8d921654036859d0a0d10160a6944f080a102c7a58f250e0e3ce22cec5470a59141e03686c90b2a513c01280130816141c4fb89fb13e6056c4a7814d098e3c9c3838f550d9a154c504450780da1b242968594831b4314b9c406d80da1b24010944f080e10242058d192e3e227c4d889f313de27fc4a781650f5a127c0c6406d8d9216542bd806d13fd06360a6946c80db277424e8f808043253c4ee8997136205943648225004216745044021844a5c8c4f78565132e26c40b28a03004226a428385a5004a0c640c68965234201b41d489c88b3b0f043d58d59029a27ca283c0d901ce5c6c4f7418da0ea513c36481490fe206440cc888f13f501b64cb89b120ea16940128319234215444e489fb0342539497e402180da280ca2786c9004a006c010801313ba5afc24e818d2ce64814ba1418d940654b4036ca0300da260c00d89970b3a098c4ee944f080e26c44968f17238e27bc4d480e70cc6091c17a883722962104427935111c627dcb8f89fe80db265c4d88013003603f4044806d132e513c73886c90026006c07e80891a661c1c4ee86c90026006c07e8089289e0094202840b105e08a44ff971f129e27dc4f98bfb031a1b6c72b87f702ae22642a5850713f53e06a2786c901c901b64cb973f00da280c4ee801b0b3a098c8e3898313622d7c4d4406dae7e1b240348d330036265c2ce8263080e1c3c5018983129e26c48e3806d1352091c7b489971362280c8e389a9048e101c78b89ef081212fc7c08f850b6242227c0c40508123e0423f8f82a113091ca2785d30bea23248f487bf106e51e421249978d92265c1be89dd235a01a4699870f0e1a280c4c1973f00d248dc74a908923be19ac24e944f0d9227fc902923ca46f48dc8449680a35b265c1be80130036022c8d64f43898e3d0a8d6c99706fa1b2469987070e1e260c74a834f004a004c0ad93b481cb1ec407249979406265c94c91ad289e39c4b9fc92d130601cc4a75299932e277494c801b0026022cb9f973d211219ac91b923d81da513c364802500360084009967313fe55e491e896513920eb4a31573f8026006c045973ea533265c11e8982932f277437284070816))))) (q (q (q (ReplayFast.packedGroup 6 0x26b635f8df4935308b462e49a78452576a4d2c52b1925265e36f9688931f1ec462144518cda1142001c0031a4526160018d929307000c6f94971800632e24afc0031b7925760018cec929f000c71549458006385249ec0031c4924c600982eb024a472a47fc3bb11fd246610d95048eeb086c3ba41c9844a0722485c621221d1f4eac295088f031ba4485473f879a54422f4c5e923a90fd610f953e870b543c0678385047212fc1c3ca031f2d0e164e48504852b16dc31a4085852a1564042436b81de209a1a2c2c11d750bbe0a4891c852b0a542a9808485db23044d64297a416453417a4295852a021432c8985052b0d1411d8239010a47040928237052a26444ad89a1032e08841b583851eca0e1c17782ed0616263c14b899286d708ec11c808523821e0214bc55f024a0fac11d82370f62482c42b884f03fa26ec45d4295868a08ec11c80852382049414989d3047608e404291c1024a0a4c14a82970f0208e4ae5823b010a47044fd846508ee19342388fd91faa27547ed849f08810d161b5823b047202148e08997068a264a1b5c23b047202148e083f506d627121fac23907ea0edc7c743f5857e08ec11c808523820d144b0436b857e08ec11c808523820d164988f8e86830a4c4e34085868211e404282392b950d061a089fb01090d061a08085057e08ec11c83c5079e24644b689608683021411d823913d60d041d583c313ae25b44bb4341810a049411c8341131a260c12389c30fa64a4c4eb4341810a049411d82390682275c1498fa106160d121a0c2391f1e0d041b389eb047608e41ce81a712ee087c1f98857080e28c42b087d3138606444f58977043e04941f58023046e00444ab815502ca05240fe82ed1de90d06042812513d608ec11c836b0526275c203839d0fa6069c5188191138625dc2b0821f06d20d0442b83f286d708ec11b82391ec23e847d1833f068b23044e143438e3a1c843919550868304941f5823b046e08e41b490271eee3e8c1a082ed03f90b9e3d5967521ee247a14dc38905360e2a042c08505ce0d144d2834306ce08dc1be898f128605941e083f5266a08941c28fe510a60ca438287fb2a2e0a221a1c2e7068a26943d58085024a0fac11d823727e217cc4a18225136e18244c789a306e21984aed8fc10d023d8c6bc8fad109e1cfc1a188ba868b02141738345004600441b589b112ee0efc0aa893312ad0daeae080d506d50fd611d90b486d70d9c1e083f5043e1eac4fb823905c208ec85a94b110a2231c10f87ab0c564fd41b5874487eb0f041c287ab06ce08e4170862b2b820df44ae83f5061623ac4af8851080e231c983897087eb08a4112891d019a24f21b5c23b04721c74391839f06d6274a173c08513260b9c1fa89c513522584011801112920554499c1491df90d161a295c0918308ec11b88c087eb08ec11b83f5135a23061be89b687eb0c2c1c2c23b1f5d0d1611b828501a2240a173c993134e264c4f589a9079a2582042c2e7068a27ac4c989c5076a57044bf80d101090d161c2894f068a0b9c2d385970b4608dc2cf89a5132224cc3d58f651afa09a41fa8857109e272c1128944870b0d141738385134a264449189330f5608a4b3a8d7d13990e16ae0808501aa38ea1a2c2e7024a0fac11d8237047226344bc897d136a1eac4a789211eca35f47c78faf01ba08a446082ef070a215c42781fd26e605841a286d706ca25ea43ac875277d24ce4998992939b215c42789cb824a0fac11d823704723d947c78faf048e0bbc1768385131e4dcc0fe89bb8dae553a4dac98d075e25f24d3c9b11c75266e8688576932f08e44c2895988f20b7a1b5c54713a10b9e173898d0fa6270c11d8239073a069c4bb8125048e27ac11b83bf1ec90b9e11d8239073a069c173836b078225821b5c3cd05cf0494173836b048e25644bc42e7847608e41ce81a7073e1c743e98407135a263c4dd895d043e0b9a1b5c23704763dd411c839f0e3a1f4c4cb895906d60dfc7bb4959847608e41ce81a7080e25fc4c389590f56087c4fb42e79ef60b9c9344997932625e41b7832b0b391f4e11d823704720e7c1ce878f0fa50b9e31580ad05cd25a6495896913011f3e2cb859f0c150a6e14d87ce92d301cc4a64085803208dc0088f65010a245e1358e7291ef02b44f74125934e08dc11c944502491e063c089910792257a3c0c3b10766256a1c1c0d52ad904964d38781024a0e0c4da84c28707269c4e6838328fa25a44e584a1136a24e21c1c9cd134e0e0c11d8237047251f49b6910d05fe1e5c32e87911272082498683a5124e08e4494822d11ee248c1d58f97058a588247bc929124a23dc1b488a691ef0e9c4d8899a870727644e680fd134e1e0447b891712de23dc11d82391f6e0e0c7cb4917870208e44da89cf074e0ebc48b89971469273e9b68797261a2704453837112a923de4d389cd11ee08ec11b823926da443417f87912aa627524e5c781046e08e48868a1291ef481c3c08239074e23dc4e589cf1322570417080ad0c56491a4e7c2cd059e491a4e6c125134e1e0450889b51466197c2b2823b046e08e4a3e936d05fe24dc4b487970f220364104930d074a26f44e989e707d208ec11b82390f5e08a47db8f971ed60e141c38341068645ba4dac237047244324d9d69907b126ae4f389490a46278a4b4c125134e) (ReplayFast.packedGroup 6 0x3747b0429b909602141d3812507d600ac13993db1a761c8c3ed88bd012e0a6a14cc22b116a49d20f4c8b50aed02ee0368053010a0e9c4b7405385de04940f480dd00da014c3308085074e02ec4b089772cee31343158633015a55b44ad40bb85de02141a083d1057e07a40368053024a03743308085074e28144ec89ed138e253448987a72cee3134b3a85650e4622a41bb86310c5a213c98a8d47241e21149b982990056013c05d829b012e1f6a1a0c2ef024a07a406e806d0cf202141d385970b4608e432d8505217a02b462689d885df07a402989630e7a049406e806d0cc202141d380230032007c11c801107ae10fcb3b8c4d0c5602b491941e980a601b40428125123e24dc177893b07aa0f5c21f8927124607a4393854b12690bbe0928661010a0e9c49482ef124618ccb10822512390bbe49481250cc20bbc42a88dd226e18ac1c142efa66a2472029c12500da19840298341125e249c177893b0f4e065c09280e70aca02141d3823b046e101449483f910ae213c8d3914b26e6058417a86d7068e0d9449242ef832e04943308085074e1cf4202892924261ebc91c83f905de16b442b884f100e452c0df9289006a4a521a0c06d00a6140c10e812501ba14d408387e3229645cc09283410a0914d60118019003e004405996728a0701b44ec80af824a03743308085074e02ba1a1c23b02920b9e787832b1df107161ee8084815f59dc47b8c4c80a7014c05789bf140902be0118019003e0044b39806d00a602bc10e8125080e02141d380b31c661f948a281c5146206640df814912ad071600f81b70022035c04283a7047608e4b4c819113fd02be0db8085074e049400f8239002224ec1e980d7124624a4b13923880a701b43d38407070204943308085074e07141a180dd043a45b44cc890f05ce15940cc8721100a14d4057805310b2250c281930886871e9c04283a7024a24d449187210c66238448041c580da1e9c2038381024a198404283a707d60afc2028343125e24d4494856501ce0664390926707f214d43188857109e2134441914b1176470c92892890bae07121a1c12501ba1e9c20383810cc202141d386a31222277c4f283430aca066429a843b00a6216428193091291140e3d381250cc202141d383eb1002201c8a588a3117623f48b991c30bae42340e2c6a92639014e0cc812501ba02141d383eb10fe22144409145114a20f43f98783032607148e182f500a617641a380b10d52140c36e46a3824a03743d38661010a0e9cb3b8c4d2cea18b405780b110ae213c40387eb1106452c0c988ab22e60bd40279181105a1f241ff8859122915468a2969a85cf2644203899e80db01b4173443f810a0e9c09289df13d60f541eb89c513260a4c94488350aa2211c91889e485cf27f44ec8085074e481a036c5551f42284c0368a35127225d410e81250cc6159448d8085074e0fac1ee89e9080e1eac1738a2f248a215c42788510e4202bc0588807109a220c8a588c711761d1c3a48193211a454492891e90bb21a8c407406d9f4224e42aa8975043a02141d38125003e004403680d7134602cc71990cf10aa27a421f83f306623aa2036cfa1142615544ba808507a627544f48197127225d410e81250cc602141d3895506ee01b46a388570fd6220c8d388ab24a2059c0b2807310493e862a98fa093ff27fc75f4fa18aaa165c2d386d51f41240e48182889f470a244bc4fa1847610fc25d8d409abb171ca9c4bc98b861b5255ec5c10cb52aee55d8abd157e14845e4406580ca35727cbc7ad24293e16054862705713e0e12291a50bca01da7c0c0f7004d3dee1e192069eef523424b96b49ec3129411591908dcf144c70786e706313d567a186969e974a44b5a94ba9e871e5c3c487129e7718242054f3980924e32412c8252b7517fe2f282370b861bf4879969d0c4a16a22fec5e52e39160e2ff85830bf937b60168dec8363179cb414013802606c278bc0132dcd3b9600996e29d77004cb844e4380264b1a71dc0132dd133160098cc49c6b004c9c94e2b80264d3a712c013213d35860098d608bbb004c2ee413b802604ea0d6c0130359334e0098cd29c2b004cb3e4df580264a8a6f9c013254107b600981ec9bab004cb484dbd8026494a6cbc0132d85364e00996ba8c83004c3204d7d802656b26bcc013298534ce00992a49a47004ca4d41a38026068a647c013191d33de0098dd499db004c6cb4cb980264b8a649c01326a9317600992f69887004c8c14bfb80264bc25aec013254d28ce00992c8945b004c9254a2b802646fa483c013120d289600991649443004c8a74a1f8026450a50ec01321d5286600990ca942b004c8664a1180264302013c013004d16a600985a88e970f1ca5892630e95283e292946a8e9b214c4278841108a1d32506cf150155282e0b387b124bd137e35f853909bd280e38289fb84ce08dcb1e8e9493ef0f440aa49ef93da58ec4fe49e78d9a1d1a4f1c36f1373251c4dc85231379275e1129632870b0e14133963c93a71e4434e420b84163b924e8c23b046e5b4248cc5251231273e330905e933b16dc4ce49cd81de5c3a4e5c3a72e25104601b841093930f1c7bd409b8b36026a108c56b04211fa611687e89217531c48547d381421f4a3c0c5a70f0126ee71a808491c706ac47149b5807a43fa4d8c7b12b65)) (q (ReplayFast.packedGroup 6 0x1a86382820c8c5b1384961456b8ad636aa2b6c05b0ad115ae19c8d7e8ad309fc9e24567826a503a106c20d1af5141600e82ba88070e341f04269864e0ca413442719b3e328c6c28d9b009e16c471391591bd909a618482691a160caca218daa84d314141068dcf0e0a084e68b84c91a6e3392106c4030ace08346cf827100ed08362b3820d0e0609a4316420d8ace170c134840306ea0de41b387a10f26084c3c5820d0f321a8ca21950b06c20d8c35c8135285650fc7c185a9273a0e8c3818cf50556379c72082d3156d09a62b393fd06ce084c2b587990ada1a84134832f0d46510c6f1836309fa47346f042698ace4ff4350840304d20cc42b5856d0ad2473469284fd1a3d1a86201837506f215ac57045678ace1a8435486d7826a3862354c403066609d466544038806159c350813506660cbc6f581e3255a4e740ae8e4719fa012416895a51c091a8619083331b95100e20180770e0615ac2b683670f32084c36e8363239a0d8435c832f0d521a849fe856b0ed6379c6f08de309fa2e0a354c32f0ad615b41b3879904261b741b191cd06c2100c03b93fd05021aa43b58de71956378436b8de28dbb100c03b93fd0ad615b43518569239a22fc1988d271a4a347c64c86d789fa060c57745698662340a201c4030ad11aa635c86a18f161e645e487188ad30cc4685456786620ccc69a440386ce1e64109824506c61e2c2b3856927f61a8c190871313f24dec199832f1c7a372c7098e051bd6100c09a92f90bb616fc0f192ad06320e342ad8e470d4235c439e8613058a445a351c36710f2510c6ca468785d20b8c15583dc8c6318c41bc837515b918c6554837716f518b61988d268bb301040aa45058a0a37ac1938dca8baf179430544ff98d613fc57b45359a3e0ca46dc45338c3a1da416c865a8a0b0cac19c8db28a07040444d44ff8a463182202c40518dd132e1bb8b0a887f059ca36443b809e014469c44398c7e19242d444078c86194c6ea44058942128c63e43f9a91a383a1eac6e702de14520f4c1b30e724fcc1d08f85225621aa029c0b32621006600c967900a625a40f44019803208dc304890285db0db41bb82ec870725241b48946868f1b8c38a434183324c2200cc01912550a6e7db832b2021025e75f832b1da9006602980190022021c0f48097129a021411d80230472004414d91a328150a6e037832b067616f47c58ef902aa077c0db8ebf0586352c121409780e6025a0f4c23b00d9025e11b8e950be6099c092895512921984114809706ea0dfc387802513a2127425282012cbe254a05dc23b015f3f4c1958fac80a70a6c0294089843a02cc402405380320044029808913f61c1404b405380a602bc490897f0d8e02141d380bb131a1edc3d5967510a2231c878862b0e8a1c843918987080e25f205dc0850ed21d7c87840af817602141d3812504720a6c0f487690682262c490897f0f5e491405780ad2e090d0614d85970b3e182c4fd41e9853602ec092823b046e0d044fd8a030be626dc0f489c1124a270c33080dd0f4e1a1c47387eb29ce251a1a0c085074e04944c58921131a19841a089790c6659dc4bf43419242262c057897e853308dc14c429b803208dc008808705330a243828284820f08ac08342978f5a1a1a06bc52523b102ee05d85a70b2e154c36a40bb893a014c05d8f3b140224ac25289fc817708ec11b80bb01ae27ec38286f106be07a44e08925094a26f20f4c125046e4b6206bc98b124212944c440bb893a014c11b80110cd21edc34e87052cda381c4c04097846e381a029c05313b101b69828e6e80a701b4500809700a624ac2aa89ed094227f204bc09712c6014c32889f1093a008c008814f02ba08ec77c869906420cac77d87052815025e4958053010a007c00883e301ae025c4b384a10aa625ca04bc239047602141f183d92d32064401180110aa61dac0ae80971342286c059814f1d55025e04283a709421ec47d2899880db014c49584a313d9014e04283a7024a01b43308053053202ec06e807b012e59dc626920b052e215c42788550fd6452c46e88ab22e6273c30982cb0b5a1754139863b2782235203dc22b01ba1eb42af8661110a21f4943883d0fda237c8b982f50212041c9ba8687009e00ac30985ad04e618ec46988d921c643643ea87df1aca34b403d8d3b032e419a04bc06d053202ec4ef805304560494330920310b207a414d91f1024a0d0421c843b080203748b58f61190e13fc456802b00a216b42e988a30c76445c4698725012e132c2994341887608ac06e87ad0cc245cc858883b229622d43f588df242a04249ba8687005616b49f3429b80a602ec115806d0f5a0d0409241e9817601b414c89df2406014c11581250f5a19840f4883b11ce45cc9ba86870b5a0a6c1a0d2970aed0a6e6ee90db275107a611587ad03d102ee05d8928853301b40298085074e0a644b789288533014c115806d024a02ec14c866123e10a6614c86330c56049464380ad01ba3d840348661280e17cc11587ad208244fc11b956d1f450a6609286610f5a277c14c9217024a0374330822b053220ec17a91730c5a18c431987ad0abe08dc2f98341110a1fb4084810700d209cc027829b051224321a0c12501ba198414c883b05ea45cc31686310c661eb42af920310b2100402a83410536321a1a0c12505df) (q (ReplayFast.packedGroup 6 0x352e3d983e29a9311b4b2f4d478ca634c26a2d609060134ee23691dc9a7300740bb4d358eda0f8a698c2eb024a0fc430e82f9199534ae175812507e20aec50a8b5a9a4f0e4c053944096b70e4c10b427184e230aa3b1cb5b2dca2bb23abc7570ec61e4a692c6fb0e1a1e4a68fc6c10e75345e5f7836d15b9342e0b28d309a07081410a812299fb284464980aa99eb1e343cf869699df021469183a2987f033c4864c3b9baa1c4a609c0b316692fd661f8c1317ea1d0c61d4ce5a7a24ef266fcf4326d1336e2f692c09997316c32d4cbf8f661dba1e5c3cb171532ae3d881c8911716dc44588e496bb1e3c3c28712921b2e5c1e283c3169d216e269855a8d9302140768f170cd64824962880f2311031e07683f1018e069c8d0882d16ba249450a89f0800f13bc0bf8e270d92219c00387d71bd901f60bf885b22b201f204ec66b013a00fc70a83f1010a462448681ab143204e445f83a10f0a1a72654c6e50d61329e02e96b52e2132562e0861d1929328e3c88085007e044c0408d231afa0e8264cc177042d24562e0861d0d260a0448a9337057525868fd896110bd325632d8c8187e20be42f28c5a98df0c4c2d449a1934241ea62dcdd50fc931362e98b0a97f722142d44b9787922cd25c7c50f085d2c2e2d893708bf316cc2fc9731119d2c0e1a793b89563013c2ea8ca8861b00fc02d8ddb0142166418682b492ab2554b5a4aaf92aa515a556c7f304c922669f587170b8e3752186c085004e09940d5830d1131290e09a8026946b12fc324863f1b26004a519c6130b6e591c31b4a318b965bba517ca2f029a053c51b4a2f948605245264a258b6616e47774a1da2fa4f1a50dc5a1062d0ace18682b3004d284e85d902493bf277c52d4a05abde403a501ca150a3527fe1028215024127f6b9e919c92d301644b4808693f31e1c3cb869a93e304e40bb49ed8d7235824f5c2e307260ba24efc9df176927a619d940a93cb57a47fe49df89422eea4eed3451fa127569d78cb6938f030c50849c5806a3a244e2438386663d3a176c2ed0705271601a90dc93870ccc78749c18dc653f24dfc333202109a63328268937b4c6415c955d0b32320c30549a38a462aa23edd3c716061f6a4d0c33b1e61267e41a83188a87188c229420b8a86082a164c6130591266652984a116fd264eae28a66932329fc62784a118d5141e1f685070f25263678483291f71262e23f90f4889b06b422680aa930f06bc013497d866e0ce47874979adda0cec194904892ef0ca4198902c92eb3d34194904292e7048478a8143192525be0d781ab004d25a6068951c92cf19a4a9a4963ad2a1a8a4b0c7c30b0512e625c90ee92af55bc820495588ca548a4a4c7b70c12474a4a3ce31073d24ee117882c92732e245298b870b565c0a49bc3e902ca50e249ad1b10c3a11ea497c1990f4e0f3c9839221238524ae15781af24e20c0a494c5c12cb1249e1c69108924b018c02f8216924705043618d288a0700c428149218b5e4352443d377110e523248fc0410d3d2476a4693b906fa441248dc6690962209c24b94ec922b179445f869117f616a437487929227029c10b4911843e0ddca5141cba04609e47404077822604340e5821680cb01dc03245ff80ee17fa0d8c077036120be03b882e921f01dcb57490d80ee4a7a482c0772de5150603b8540920701dcb83476180ee1d82480c0771dc923f603b8d2a91ef01dc89c463d80ee18f2477c0771c1504de03b8136863b01dc18e448f80ee123a470c0771901237e03b8cee91ab01dcb5348bd80ee32fa455c0772d51221603b969c910701dc855488180ee595a43fc0772d81212e03b8d44908f01dc6fd483b80ee37a241ac077251520b603b9332827f01dc09f482580ee28ca407c0772519201603b917e85fb01dc17e480180ee23ba3f9c07723491fb603b8904853f01dc14f47e580ee28923f1c07721e51f2603b90fa8f4701dc89847a180ee287234fc0770d3d1e6603b90e48f2701dc3d1421780ee085a3c5c2752c250fd610f83bf13ba0fd23c1c0772d5251623a2c7450f062e442918b8e8f0714945cb4745955a2abc28f8ab0839701dc0e5869e8e4f125c95f472580ee019421846e78f7214ac62d46dd8b361aec1b2959324551aa688d94328d47016c14092268d430f1c453456b806a4de2267c59b0b26182a264c8190f864fa221dd2bb0a3e14945774271984e148c56e42698c7e1a6a109cedf063501de109945500ee342c19d8daa841b15a40f190be80ef09c426786a100ee367c13685b304261daca21820d0e0e09a42e586d50d72370421d8ca684e31a8410687070992367c03b84cf04da09c229ac2d12b49133e2678d850426083438386a11b3e01dc13685b31a921daca2193fd04d2172ca1286d50bf61ae44648dbf1b8214d43df8a26899f08343838d9b081a1a8403b8d9f0b66132401c84cf082a217c3e187fc8a67171c29944c98426510c685421384d2084c3518d7f066e342c2648e19026a05640f08cde842715ac1068269042632ac6538337193204d49ce8c950e0a1322109c6a3042615ac10682690d52132468587071b8254cc67a46a98ad6083419b87071bcd084e3518d9f0ad601dc1398d4904d216cc21d81450426336c2fd88c911a2436440f8d2d223e0cf41678dc68877367c21d8d491a164f546f646a38ad6) (ReplayFast.packedGroup 6 0x545451a40138f6e592400985c70e2532664028c98a2e711dc666478b8f164d32755ceab07bd45bea2d811ea2db35e4ae6516582ce275a75ecaa91d7a059c5c151619daa0b0c7cf47a3937a1a4c3d1906788f2047a3d1c9bd0d161a442e082c1057e1e8c89b80cf0c7e0f84b1e88d59baa141a3d1c9bd0c7e44dc34989ff2a3a3c54300868b0d2217041d3862b05820afc99b8edf2c7a375421c87a30f26419c44286bf28821c7411795130aaa1c94412938111aa3c1c2968c251eb2353caf09268a2bb3fd41958fb0a2b33fe48058f6d1f322ca4801514f87da085a8a1d15d1ce944e676282c31f21349e4de82bf045e493c69351378c9a26f625f89bd0d3144360428e430edd4386022869e9ebf00f42ea8f5ea0bf4e143894f5f84da2c2a641c5b3005e320a558c2731561320e13c9460937b12fcb4a910d058203f47af89bd291a417c22f8c83213a44da82fc9bd0c0a548c8ca800b21ae26f4a919457097e5a54160948d1ebe03f489b4c83897e320a4decf5f20be26f4886867901fa3ff47ce87d908c6401a4dec4bf2d2a181415f82c1221a02844de505f9ebe12fc8074f5f897e5a5488682c101fa43843db90ef232a0054026800b28ae52341628605057e417c7358f5f04d6435cab18f90a1c3443423182c50b721edc15f910d097e19e407e869b2d2a54244f296052b963e54308847f019e438439e83e2a26f3fcc73f8f71226316fc135948a8fb311fc25587d9277d2ca630a8b28a1c359142554b29813211fc87094328c8f013c135956287730edc3238b2907722d0288bc3ef0b521bb441a95209dbb0b3476e510f859e0b4476d510d897e0b0415f811f217a1814b4a93371379441e5bd95d5170d3e4e5bd80e5170d3af65bd89d715513ac67e082cf1fa12dde5bb8b7a9b430e646924b8f80ca2e3c10b4cd799ae0b446d0439381164cdc40283930569387e70f94be858f0b1c75e4e6dabd63fca60acfe11ce609e48834b339fc209e4739464787560f1459943b787860f3c1db8c14861b0c3461783b9181517e63da876e861b0f141d58c1c85833ac407e867904ce0afc18685f90c120a3c14494eb06fa39b488382c1258a5974b5f89d32a1217a41d1822f17450b0633c80fd220e091464887b7010a1a3408b84770582508c30e91891e8a028406386469cdb4ee4b5e96be85830b04aff8e6d1f2639ac2d99460a20f3f847398fd70b6600bca304df5859e4072323c2bf1746508c39786470fe6316a2fcd51b061b3ac4042867904ce0afc04086090f6e17e40898115021a590c9308f3b2cba274c23b8f450f2e199c30b95ff19de441c13e8f69061a2e8ca118e430d62155c6fa51078c120454b2e879f13a61edc0899261021a02041438aad11be271a2fcc60901063ac415f9089068a18742fc837d04fa471ca76931924da007405384bf13a604841d0822f289a0c6435c90ff0c9a24322fcceb1211218240408085050e12fcb2e96bf2a3a3d0caac8ce90b8e1ae4009430d8bf23f5204ec09d061943fe7f2833b1df943ee2398fd4868b4c8c1668344a1d70afc6ab90eaa18b3f041668ec0a113536476182d11fc53ac615f90890c123ac2844d51b218a43cc30482bf010612fc4e9965d0cce185ca77864d07b60f8c4dd90891aa9431687982bf097e5474b2e890b045e4312879c60929d53ac60678eb09a03185468050eba7be357a872c5b10b5a3fca7b4c5cf0baa174c2188f68a1bb3e347e882cb1d813a462dc8e90a1b72bdc56e8a9713922bc2821c11320850e0e1988382a1ab088c52750d188424462866c61b104d432e41a8d92a18b1934b8550c1841e18e418250bb8c0a1edc30086f90fca141c1ed50b185765a942f296aa82bf4c2c0af50ab8a8e48d284fc47b2137151ca105097871a0c5c2d087f4a05f40bc142508d814e0aea844c5a9247e324a83dc5c11e9d41d640294f4a0cf180428387e507bd417e6ed85911379410e0868799142136e61d287331b7140be2f28882a05b11b408f4fa585f20a12497c633125d3e8ea948e258f2e1e2438a4de39c4a333409f47378e661cdc6b04b5b8bc65ac23d1c3ed0f261e8c6f148ef96b623ba693d3191a4e355c07482169f4337543884df58f6e1a743cf80bf1bea14b27c1c4bd295d3d563b485c71e9f241432d4eef8c4a3bba7a6c0c314291ce639c948e9e63385443f4d39802a34e2795d10525b53bbe1ca82b69dd722ac8cf4ee58896209a75bc7b71ea93ac625f94510d31274e3c289d29d5b56f487c4eab8a9e1cea744c92504b9391e3c7839106c939063f988829c7b4f2c18c47658eb21d92718d3b7040638c2719c117021e085a718d4ed0b32220a70ac78f07220d824a3c3db061e251a709c05f04c5382e032842e9c0b012c0134d7b9af63caa6fdc7b310fd37b633582eb024a0fc43db8dd50f2537ae3f9826287ab44ac1ea4de98286009a6f3c6191bc71ccc2d446eba4ca1bac2d44de195ee0db46004ddd8b420aea6e7cd5507c5372eb5c852c9b8f089c51e4dc19c863d0a6dfd23f074a36e639b85a895032a0424f8a849b6714dca104dab89d213cc7754c35827e467a602cead1d6e139c75847658eca1e4a580cc3516020dc46024d9f836210c26cdd57716711bb637686e90b5136563d982eb024a1bd42478e429b0b188c3c94d7f8ab20f6a6bdc329205d35c637a87010f25)))) (q (q (ReplayFast.packedGroup 6 0xd0a5b8c6e32dc127ee12791c68fe74fc43da8cf513f50d0e3f98343013a12fc3268b7093f74d6c6628cdf1002390a3f9c4bf0fe6471c33587b72d2a5afc34e89fb1aa90d7625f811f2a3a1a8c1b1835d0f0e1e5c2f089f90476431c8d64b6dab4a416a58bd19528ae49023f9cb170fe526ee08c8111042d1fce25f87f316da091404e8f3b15722e6c5d48bb5177e47a48a693348fe72db44dd84bf048a324411b87b71c361a644e9964900261fcc38986b92a412dc66b48b6896db26ec1a1809d162e0a1c5b44b6b96ce2a945b88b6b16da5b6c5b749bb897e26ea3eccba91a861f62375c6eb0f2534460f6829e9a071edc66249bb937646c413f869904fa419a4ddc9bb162f18248d84b11828a27a251acb1716222eca4ddc9bb051246c24ddc9bb0466046411786990c9a0d9c04e91a31a0526ee25f8699238e46c404180811e76597423c86650d320d9c04e812101d253b432689bb26be155468849bb93a61a6432689bb004e28d46d7809d068603f455d852d2bb946fe94189b4a36302741a18b68a35b0fbc348863f08721bb441a8364922f245c7b251a5977603945d4510d8cd6204261fcdd51f421d3c3c94ab587220c5a4a3c92504c1250e1b28e4711790d0e55a83ef04ce1edc37289430c0a180461f8801128e0d0c3c8866b0d161a3cb16910d258a547ca8489d1145607941ec830f2d310d0e55a86e507de30fc40089430c0218146fd8c5b010a1d4c1a149478dca0fbc40086010c0a1edc99b963d128e316c0f68a2b221a19ac7be955d2a2a45be2ac83d8987f12fc61f4a2394463f3261fc7b704ce2ad44a189fb09721804372809d0d364494332916f023e547c4e88d93187e5ad48ed9227019e08cc065801712b60f8c8d295210d7251348d4d0b31f82469e1988efca34b1c3c1a781551a9b35347ef4c3f9286099c55a89fb0f6e1a6c332916f2a3e27446c99125023e542425c86e506ca5cf4a8a86c30e1e0f6caf1935f187d45be1338ab5128627ec3db869b0cca449437293372c7a3df4b7a955d1b2654541ed8c3f26be1c3c1b1964d1b7930fe4a18ab50dca02744ad8c3f06c635e4a8e4c3f8e1e1c1480f83391fbd27ee3499067128f1edc37283ef120a1a2c34986010c0a4cdcb1e8d9311aa20d4a20948524120984a7a95a092872ad437287b707de02744a3880113f61a6434b9661093a13043338943221a3d0c3f883a706ce14743ec49fb8c9a251e25f894692770f8c49d83da92b714747078aba928f251c3db869d0cd202748ef811f1d2a09140678ba91a8630fa4a3c7b70d3a027455a869923be274c13393372c7a3df498c8a352a2a251cb17494393f6390a1c2cf630e1e3db21a1c023013a00444a1838512b605541a14ab5956a02745d44ab5897e099c6aa91a5013a0dbc8b7837f1f9a1c0c55a8fd302b20cec77d4ab58ab22ad28d2c26706fe592a8b7c51d26be4692688c51d0f452ad6688809d06de2ad4858cb171ab30f8c7e04d558f6e08dc70d92090cd65a54b6f91df218e23548584ab5897e2ad41d3822f04ce3554067820901d645bc08f4bcf9dbe209255ac555013a0dbc8d29463157e2e7c5e78bc3044a05943d5814d1ab10dbe1bd836f1569469604e91a3976e54f45dd4d43877e2c4a1ddc3bb17410eb61d68d42a26f56a436e84dc962f0f041df8b16a1f713cc275906c9fb31eac6634d0395722efc5dd873f162526ce4d983e2987f2ea45cd8ab9176a0dd411291e9229a0fca60ac6b914552d965b38aa506e22d92558cba92baa2eea557c24504be26f664887f2922b52342f194f308651f665d4928117751e8e5df8ab917522c4c364d1f7176d12ae5d4943d177511de5df8ba9162627245dc43f987f252fa160c7392aaa136204ec9bd0c9a12ac3d189bd122a027423b8f4528460b0223bc6910b821a4c8e385e50d910b063d1809d095626f423b8fd5122a1a4c7ed82c10cf203f49048f8f0fb216fc7398d0301fa178ca4695fd1eca08cc135804f16f62e1c554932d27b10ee61358f64813b26f448a868b0d22170425587a3010a027431f80cf11aa0ee204ec09d24121a8c25589bd0d261e8c557846512a92abe4de8aaf095525567c78fdb1eca3f5c5948fd8922b12ac4de891515623d14a1191c709561e8c4de867901fa255460a4ab1922a1e8c160867901fa4824aff94231ce630542d9802f291a2ac47b24915895630fc25589bd013a11dc3d1803f058219e47ea9401234657fa04ec4ab022a044c3d189bd057e3d1404e91c68fb311947eb87d91fb112aea8d9137284612aa444c30f06fd12ae4de87a3068a18748758085057e192425586910d16245446a960889571e8c4de84bf1fb619e407e91a51fae43ec6b1885f111212ac23f84611fb146963d189bd097e19e407e8fe11fb643ec6b18f5f10be3d94444930f2d69468e7af8f649a3b00dc68e8410a323136c2d25189874606ac4cf839ea3070fbc50c8027042e04f41b24d399a72085a8b7d19703cd373e39c855a9a4f54744b947a38f4626f432684bf057e45ba3d1c9bd0c9218fc32687b70f460b0415f8d271b9e58f461d83e307b6069c8c0d1751c21373e3db84bf23be26f431f864d057e53b46e7517fac921c62693c9bd0c9a0afca2d8d26a2fb05944eb4d278f461edc25f91df137a193416082bf13a61a74a8e8f7d07c60f6c4dd837f1a4e) (q (ReplayFast.packedGroup 6 0x2dc05a82bf036e4d0c7ac82cd0a6648c438b8d4b248d3dde79a8f770bca4a443054f779eee0234a8e807f2b0e3cd4a008029008211ec3158745046e03f4138823d1576196405e9297201a3b2c7f59001012a4b54b275297abc227fcaa18149029a484c5e7854f074e353c94ad26718a502f677f8ea91e0616fc05e52938da61f92843d5a5210d4a462e0847a8d53402c7f78ff920063db43548d62a51f125424993270406083c3ce528da0b60c6a945c7fb12594a1e31286211ae149c682d941ca4df21fc1bf526d9e0a498e19d9010a4c325dc78444e589ca3bfa92fc37915d949567808f0328663bca929cf0b0676408a928c3ef0dca2412588cfeb1e0a569419883292c623f248a98fb685cf2c44173524f966e4a3c58c524b80fe2aea7f6c20309350dbe1b7887f1c1e1ee455d44e589ca3fb2923ccdb2caa1e4a5b2d64b233a491a1b7c36f16c912fe2cc8591097d491e7e88ec11f923f3c5438fc4a48b16642c8860a99e701746538cf3085d490e4b184ef1269490677680e921550dce7e88fc90cf63f3a1b7c36f173a0dcc55b5235897a1e7c22b855b246a53a291ec7932a525bda91cc49d127148de0d38f3aa46b142c29d89baa46701749b544df89be3c1a918c78f0f0a1c42910c67b2c814866767901d20363fe48059635150d446e3c886c5191d108e88d8422a42f3e1485e4db39b6611ea1a1c343170148562e48418904b08bc41244dfa75a06c428484dea4274d2c5a549e39f863bec2748fca935726ac4e889e31281483e36f8e3a987f1ecc61f4d8b9c761e443654d87847205049cc82a9004d2d565ac8b550a462a6a594cd5f1b0e2ca46c552038b26196a8e3d1c71fe147ee6478498a3df310c18251cd9d8a00cc77f51c784da3d9a8ddcfc91ec63f147c68b291f8d40e6259836a87f343e4ad483f8859b3b3c1668fde9e6b02740464f1d9e6a0cdc1938f1c9e6b40e41948f34a25f3c2c1948fbaa12f08040f345078f6e141a159c239056510fe291843e93cf0f344f34a0f844e283a78bd0cb1e2d3aee8658eba905308944144cd3810a334a51ac90d146938c616b90969c570bdc71846dd8d861b7203dc4a500f531762c88e2a956b432c62e4907a196241a495c6c1156903c6078892a9aab12ec89744399aaa10e2894c4a3240535566aa8018a19751f400c49bd848a26f20dcc22303711a162518684913700c444d4445879a111283ac1a7225120a633088289e4f027492a4f2385964f6a657c2d1195d37d637794969103185c4404d33847634ca6a1cefb06763f4a161cef705863aa2680cec11f863f147e48f8d1f8e024c6804cdf9f820cdc77d4b5f9bea3f7a4cececf1fde40748058ff9133a400a4b1cff305a23b1249acf0d05a23aa23a3c1ab0e8d14c62988f2309ca4162400cf711ffa289c80b464f9dfe0ca47d8453189c213bc79344c19e120cec80f44bf8b4224d225ccff506763bfa1c1c38326c90d0e5ef8c2516be2fe204ec09d09820d0c92483430ca2337c1a1938101a20d0c04e84c10f7612e48f7853101d257242a38da4813b0d0c25f809d23f50d760cb9308813b337c3028601013a1b941f784bf10020d0c32790cb06ba5214a7a963d266e316c72182e30cd646ecabf44bf86861944a758d43097e02741ae83ef12c6081c100951f20ea54724b1c09d0dca432c30096950f6e1a6c908834306ca471c4b181ff045e047c3e9954905c146b6ab991aca38f432c1ae809d13f2552a8d8c3612a1628628d6d243185d28360138c931419432e25f90caa1e70b8c82d82bca1970d0c11d809d0f6e350c34d86990c0a28ac18786652d2a0d74068811f05c64cdc15e505b85c60e341744dbd8f6e08ec34590ca979f08bc78a811f277a4cdc5e74d7b87ba324c8c54c6f8d8652f4884435d868619441ae94ea973700d49f7435da35a0d0c328835c93f7542c6de435d8686034404e94eb13f60d725c1c8ab0a2d2db6961905a8fe7182432787f2813b43cc04e4acf86ee0da45674a2386d20ddc56549a386e2300a46ccbfd15e60dc4615409d8686034404e8cde8fb70f4c15e409d91b222fc8e38343013a193c9c087db05c60f4c8e648d9868647ec04e47db8c9e0ba23a3c08518de0e8a31bc13d042d027604e80d10685027666f8343013a350c174412d825a1f6a04ed19d17364e041a18d4305c62e6c45f91c72b3e4f0c1c683d10c4e02a425f951d13f255b43db860511aa12e4b7a8da50a6e146c67b86c70e0646c404e8637170e2e0c4d18b6c8c6f46c404e86791f86288c1d38fa928aa09c46a78d7b0f560fdc2db8851118e1d1c38f86372e6223624f4c9e91df548265868b8b078e2dea4bdc97b06d225fa902c7b70e252cc659883bf07663042598cb3d07522cc28fdc4bf2d2547a60d58a2c991708941e08c8a9fb331ac5798c2b1fb22d2a8efc3151b5e0c5a475cc6b18aa30ac60c95e10e461b344754c8b8f56322a8d8d1b106fd47566358b4b18564c7c8ea48eb8f56505c47551d5969649bc60c51cda786567a637c2ab18de0e828e5d57328c5470e50a8516a1e7350c87951b1973646b61418cdea29b020c5088a15027e146a863cb7b17aa091c5f74cc58f6a331434b86651c861fc279dc0a7057935561a180d12b85337e25f8cde9a8719441a14b9b897e2e6a481c13f120533d6b7b82e299bf55ac1a14b9ba492) (ReplayFast.packedGroup 6 0x3f0c7608fd1006e45a443394af0fc22fdeaa18ec113ba53dc05c82e90292515477d4b1188c2022a49ccf8d29c64f1a36dcfcd1f86188e2778efa88473f0c7e28f630846358a30fcefb06523eb226fc9ab1a85114e36a844faa4e2212212c61f1b09058e0b1837f011a4cdc372963d1dbe3c54a8e86dd084a1c3c38293810c451096229808b02c60dfc1f7808d266e1b6c223951d1e2a1b94b1e8edf0dba10942278ca90a59113e383870d1dbe0dfc1f7933909be2e02212c08b08a63cd40b1837f07de023499b86db2a3a03f4b1e86e5084a24e470793270ce21fc491583650e8a1ae42279218884b02341bf951d1e2a1b94b1e93371dbe1b74045816326721094311d6171701114e1bf808d266e022c1f786db02c60d9c79a806908a60d9c28e862317ed114e04680fd266e022c79a806908a624e4707861f0e8a2fda229c08d2a3a4cdc045805d08624fdc2cc96cf0a6e114a0b1c37f0dca0234b1e93371dbe3c54a8e86dd02c61c3ca57870516224e0470796170982038e0718aec9623023404581630e1e0dfc3728edf2a3a1c2c1f7858b213a2c42698c2bf242d340656f8f0882c7058c4a1c45b0115058e045837f07de023499b86db0dca58f476f8f152a3a1b7479a894302c632f41178447084a16ac6cb855a8a831ae470844258e021c1c37283ef213a35c4442854121f24b6c9d583650b1e507439786d482c71c0438386e507de0d9c03495d72a8608946808d310a9e484c1df814907e63c2c77f8f0110a6358c2e987fb10ba06143df816702c61092698c5431b4a21fa680c05d1ad64fdc588c5412d9d1b6ea5795970c461b6a4a1c37f0dca0234b1e93371dbe3c54a8e86dd07de0d9c0458f3500d22c4428e870d0c462fdc07784470a5a13444a18ca9a64e44dc28d4943ac7a42744a18c5b0ca6173239fcfd9287a30bc56e873f16692fdeaeb84530a9e3ea490983bf07e6214c3fd9543179f05240c546dd87de1b725b2c4470ab52c4679a808b06fe1184b0b82e724a60d3c9108c568c47187c3118d24954b473450ec03b006e3aa24dcc613143926ae19889c292f70cec7814973a9062a924a0c22f239d190e76f89730119084e0c5822723ad02f63fe85b32679022e31882130116023407e870f1f923b047e38035017a27747e890f508fa11fca2b8fc4817b084c045870f1f8e3f2479a8703011a547428e80690b82580cb2c860b06d63f142f2847f2e7a2bac6118bf7216645f2045c0bd01160d9c046951d0c864ce402194012e7a2d923f6c3311e09022e0468edf13fe3c54a8e8973017a0234a8e8f1513fe3b7cb1e82130c864ce402190d7270a022c649859310963bb46a1837f0df6521418d905b0086435c2c9851d0a5a346426e84ab0a9a0f8c844464388f602f623980bd0f6625041b387671e862d746fd87ed0c86194c7b7897b18752506046951d1e2a27fc4a08edf12e7465c42585d8928302f410989410e0e1da466f49419dbe023478a80bd2d161ecc4ff82131e6a49b42a9851d0622137c3b695872a86484caeb814d104b0efc77e4311984a50f462a40bd8c620234a8e8f1513fe03f410983110df60dfc4e880bd266e3b7c36ed437104a0d9205ec08d01fa0c441bf82130e0e547428e8069017a3bb42958edf01da250478386dd233d250662c8c2518a22bb41e09164817b023407e821306221c1c936870d13fe147479a89432b0e575caa184b9007a25040a6943d017a08f45c34941928231624a1c51d1dbe137c62c8c251283538462a4933a7ee4eac338836a8d530cec78242fd891e51fc17e43119f863b047e3803d012a358c43387e1016e02d415f94b32189084e10994af01190b366fd837e84271aa4166938104261ecc18882e90d461dac38b87f124dd1a8e3a9923086230b3499c938104261aa4046951d00fe363c4998abb0e8a4224b25876b19520dfa123c87f1bd5084e354808d2a3a0b3499c807f2702091c351893304260dfcb25874484270ba4ab680432a3a1b941b2831120b6084a49dc2a307b9091e354808d2a3a0b3499c807f00864e043518933048e2aec85e908912760f8c1ed81e3040603b4a76854f071a168426b89729267402c8018f6d20363fe4a1990e70ff9091e09289d1135625044dc824706fe3d8a188c365061e0c446bd46a988e60b32351cd8f059911062e085d6859b0b3435186a908f611042e08f35248a02344ff96032c7a37543b0865b059a54a4351951d00fe3b7c99b82710c62250cb5b8bcf0bb224cc3828cde9267585c0c68b5512662bb24a1d51d13fe0b7c680870b06fe250c14f47578fca1d5c04246a388823cd4948965888830b342208fef1d9e3db480d80370baa16c4209885f0f8658d42fd4441859a0234a8e844100fe1d1423d91c7007a16fc209885d0f7e023479a951d00fe1d14b18964b0c563b7c99b963d1e2a27fc1bf82710dca0d9441286a30ece1ac2412c041104a5132351d587252e4952220c47b011a0174220951d13fe3cd4b1e808b00520104588836b0ec21a8a588c5e70fe24eac4cecdd12d9d1a8e31584310d460afcb3746a381fa02f458892972bad11063cb836b2da50b3604689ff01fa3cd47bb900b1fde3b3c8018037012a0b3435185e5092e515c7fc899d1ac611fc2e0886708821f8430a80b71f320afc69842cd9fde3b3c01b805b203616c420988670fc2))) (q (ReplayFast.packedGroup 6 0x44668bc8aa8a21f12f488c50e78aa6431e2aa83e2a18b294c0598b0ca167189439d50b18c6631624a3c9bd128d10b6b5a842ca12f18dc18c502b8e2e384493e889918810476236811c9efb3df48154d8fadd6363a4ccc999170d420e2e0861d285a37543d987150956211c721508184723cd2836c61d0f6e18143008e351e6a1c52835d08913c60f626c2d0b31b0a0ccc7f2417d9f9a05f47844dd3884a11ea216d4bb085a374c2f58362860f19d418350658202294a183c0f9060d418e2f2935ca0a34e1c23d4c07830606047274beb8b8a175a592d521232523fe6038b2511fe2faa76ec6210c4a1f8a682d10f1dba3412801caf50c662bda7ecc6330f4e599a7dcc23d000d3ebe83182791d1d3e6619c904e979b17545e64f7d865641927bbc925244d3dbe89a8851118e0f1493b4f6d9046519403f4f358dfa1bc43f2888517913b7e76f8b691e6a3b7c5dd8ab906f250f45d44f35a3463b7e3188fcd047a37f65548b870a4a2e022f6d0f91046144c28a85ed28c9376625985aa9b7f19848fc4db38b8a59626d2c0ed29d9366e09e83a29b1f414419c906a962318dc18d4973962225ca6c2d0b31f81341676d82d120a533ce18c912b2db13326647849298df55cc8634c39987230bc1e68b34925f2bb456f8d9a8a87131c497453d88f614f42a14c418b42480a61ecb8b16f60ebc5bc4c3987825592608cc5518ae309461c8c44876b30441da8c40831b06346124a89a106420433d907695070ce4adb4a0b94162a0c54484a318e92a0e24f84a5150530e624f88fa97e75664013493b97e630f461c874318211e8e5d588fb178514ee24f92228a470ce4193903e89b341c41c9c4ed09c641b20eec6752b150646103909680ef07740ea821680b301641f78077011746746bb4077a6fa016604594f500b2023401f807703210dce8ce83731711074e49d8fce8323064423a808a8323022c04681150a4652bc664808b011a044ca7a88050a4604540e994af0a3a064402c803f280202b403483932e7a592c8ce8aa9161a47f45c04393811a022c068808b29ea023408a8523295e1c1c1b38113100a074c28e852b013a00fca008edf00d2154c23c87a30a8e243426c90ff1d7a3c1ca3983932c6231bc62b45238116023406885230a76332638789d78e06137a29dc08b29ea023401f940100b2033c29d973d233a332229dc523011600fc0468edf280253d402e80590226201429686fb0a3614ec26e950306fd148e045808d022a0274a7a8113100a064402c805d021a00fca00807f0a465cf48ce8fc91f9a033c55d8cf304e1148e04594f500ba016403f808d00d234141b387052c2e033c62a8c25176e31445a28aed0a46059c1e189d69a0b022c046803f2802033c682963529263c22682c08b007e023404e8115021a53d402e8113100a0644a00805900fe033c55d82710e8a58c4679c0ad08c6125490983c318e23414665c7af18d1332677d964b292532164828f4f2a82332a63bd2291ee131be91095ec97ef1b948c141ab835636fa3c6c67b1e19076e3cd878d0e2107460ed81d1042d2a2e1f786372601282e5458c85094231da4e8ccc90c6f04e431b493b8cf63f42481c7b91bf9221e1bf87b90dca1c422fec65905c512ae2e389050e9e196a1b7c5b32509082e171893b05d1022e04580411dbe056a045c08b08ce022c046820b097a3b7c1b787070a5a12ac6c2436f811a022c76f84b3097a082c5fb8111110e361476f8f3507de1b94679836f0b861bf4a9a87e30bfa22141af8bc90e5e0c6a443c08d011612cc25e820b17ee0d9c382837f093a01a46c793f7141610ec4e844ab87de05d4a5d9105137650746378397110e3462105c4df011a022c25e8bf709660dfc04583ef120614b40ba89bb041652ec88296b5073731bc68c420b87de022c481852d02ea26ec28e86e5023204441b3870d073652fcb5a8d190416595417190bd09550e6e1f78c6f292a34649b5839b1b3d240e0458d8f09be585c045849d00d20d9c4814a0b9c1e240e6288aed18aa282c612420b8416240a6c7c3ef02ea43e470f8c6f1375361631895890c3d337eac486b9195304f409c914f062d2fde236808a96d70cdc4a149d19d9e3fbc80e8f0906620ca429a89d11f990dbe38b8e0f06de49c430f92610e8a0dd4138436fadae45dc6fd8e0f17ee32a41b7933f16d532a69a1924324be1d125fbcfcd13ba2aea588c37906ea2ada4f1d0bd071a42224e8d635069e3ee24a1c3291f5d1b7680d8fef1ff216fc6ec4643a5863f52045c9430115058e3d98712811718c40458fc906fe1b94046951d13a23c540b1870520224cdc76f86dd0d51058e0458fc9011640341bf8feb1ac6217c3e187fd1ed60d3c7db943706523c12045c9431622022c04689ff1e2a5474321870302c6137a44fc65905c60ba41e993c288471ae436a408b8c6202344ff951d1e2a022c65e822f1622058c7e18fcf0b7e00f4209885f0f86108ca188efb0ffa3d8c44f89e312732bb40a48b44884711f499385ab1efa108a045c631011a03f40b1808b1e6a3f0c2df803d0826219c3f0893908c2189c9208bf6927324e47604b11811a27fca8e8f15195232f41178163162218c476f85d91df6277456f8cdf0c3e137c3b59271216135ee721855a9a970ddcaa14d439b660b8a654c6311622023407e81631e6a) (q (ReplayFast.packedGroup 6 0x18ac8f58ed791ea130c53a8ea7a01a09e473c4a09846e2822734ce691d4d2d8e5b18c2c9d4f0ce4753826b1f1139a619c827904da39a256dcee907520f0456d489b812a226a749d0791d2622448394dc1a91a0974408805f093532a676b8dc1006e3b5c6e0841110ce1f8405b93c719513c465298b89094a2e1a77ac279064e411a773c4271c1d03ce0798f809dc7017c24c4b2b87522caa68bcd172b4a370276fc4af089d148e375851689b3569460a852309b13a3e63790349d1707640e782169a8b52fc6a290f89be30cdc19c8f4099ff003467f459d968a30941888c59031a087c2a39294875f0ebc2ce47e998aa309462b87e914ed3706819832b20e136ae97c90c30d824cc26cfc3171e3d30f62df85bd0b66424a610c32706723a2c13c904a95c730f447a4ae18a5610ba1dac3b507820ea461046bf95da2e040398a76873f4fccad4839f073a1afca5e4ac995922b4c571874315c1366611286612c3d35de22c97148a7314e48d74d45ab524fcc8844d17864e0ce4ad2903e98ff135ca938ab298f33c7463c8c7e995302547d34c79865240cc63c8f7498ff3bd47978c7984da5692637c3392089305660a8339064e412260ad085065640da375c78f0f2e1e6c3754c1399520c62603d32710460c1a602cc5714ee129462a4a83980a31fa4d0ca83134130166018c79183e4bcc63d4b839eba422c7a984e71e7d141631283990a0a0c725bfca3316fd15162ee854496ff30146d58ee31dcd2dbe00a944096872d2c2508b4280a708ac0294a33a18a2da219ac46f2a550c965198335064a3c42519ca331e6d2d9600b939094670c8c81d49139fa23f0c29a8ec091df287c3b748d59d863f6c0808e728c83029448943df801e51721c2cb6508f5097ea7688ee825b04d445e408b84be192404e8019025a022c3dd863f187619341c28541136d0e160968b6e85830a348ce425f825a536c045412d850a097c160868b013a006431f8e3502590b06045825f0c02170434587bb013a00642aa864d0ca218fc10288d50a3a35141ef91170709097e304863104bd04b6304919d07de26dcb9e816d0259097e04584bb011618243208b7f0116182412f87030c821eec34d85530aaa0afc295860502b22e0c16b8a331be2136c16083dc946719e45194b838116154c4c9c5551325190604e8e710aaa154c1f1864096ff1eec877909f05c52dde2968d9f0a35022e0458b7729761edc37296fc96ef022c5b7c28d233a19e47e78fc31ebe3d8a567d5d5159d2d9e5118d1694731d4c41749f9813a006433286671b810f2e1e5943516cd1d5e6098a668bf3209c66480f70865105e1cc90b286872dbc0728b668117022c1f789b70dca5cf40b6812d0d1e1a2c3db86090c6217e2096c7b7013a006428388bc811718240458609233a105c30286010f6e0d0c04e80191f9a1bdc4fc86930d161d5c482850707b6364c15f82d905ba04b24fcc3430c1246743db85f9093a27e22fcc09d21de3f24b058998882f18241a1919d082e1a2c3028601013a00647e68fc10dee1d5c283963e882f182412f86f7233a105c30286010f6e027400c8fc10bf21a3c28387e52c7d17e67e88fd31f821d04738809d1f92484487785f92d662662320ceb12989105e30086090f6e027400c870304be081434588850c810e167e08c6f07090a5614a841693f3582c7c9499398723f022f0c99318550ff61158221146d0a56885829486870a141a1851d0ca23b7a096cfc31aee39c47b18fc91d823e341fe88ab106a00c4027917b1f9604b47d643438a3a0a1412fc25f26b64faa12fc6310686097c30290d7001611d43dd8205057e0b8c25d90f1232a426c2f04343868628e425d825e8687097c25d825f0f765a542c0906113f208041b1834302b21b6a5add2c31f8504ee5ad85a902762e0a559c8ab09ad28ce7e88fc314663e32555d08520de139c83e425f813a00641028d0304be2aac3db8ab32e5638945bf4ab39556181404e8019156628ac35c89b723392ace5bb8d9915652dfe43f919c96ef2aac703874529764672555c09d0032340c1028aab04bf28e43478b7704bd28e6302809d0032340c3db969513f21a6c8c99521182a1c5212fc7b7013a0064b95871510fe38d451c825e96ef1a3c1228c911567181404e80191a063cd2555cfcd1c0e37f2553c0d3009528e6153906293170054879443b94ee31542508c4481c710ec0714981841e5b3a030c0610335081676f8205097a262a102cedf040a52bc4c0498b840a2606a6289731ce117867e88e711f923f147608fc722f600bc4c543739d1e05fc792420586e63b7c3dc820512061c5c38c85c70bc21e2c4c08dd50c3a4674a7145e18bc211c41b945e19dbe0dcc1028717295e00643b3902a840b0dcc76f85e10d2608122f0c4792c06170430585e12cde4d5c3a790eb0fc5081676f837308f2580ca57965f2dba00641028a3920da420a51ccd3506890dce76f8a39120646743dc96d70d2e1e2c5bb89dd2e5244641b980a1221d28e676f8a3926ae1b94553919d13b92a9e2378b7e9473301c2e1860b0bca44dc5bf8e07147218c44ee4a39815a0e9c76f8555097a12bc868817d15662a9c51c8f2d155544de5bf846f2111301e5bf84bb1dbd2dfe76f96dd0c6207ac7584b778f162ddc758417da2f2301c0be48f594a62dec5bf88f51711) (ReplayFast.packedGroup 6 0x9fc2eb4259a3d6096207ad57501ea03e42174259920e5ad42c7949e82c3096438781610aaa05848ff865902c209642e082bf07720b7416c87b90c8a0e4cb0185d707ba0dfc43f8e47040235221c9c70500321704133827f0c0635841ee838107da379c91f829f141219dc796847d08c251544a683930f9625ea504c59d28aa012a1dcc65904b2170415f87051412175c61c83b89413058412c86590e0a0afc1338c0d18de3082272d5d92b4a13924d7ce9906563a0a4c3cf7304d63a020b0c47902c125669df8e6a8c53569425c4441a7864a3a0b0c2590e1e40b412c816106fe18a41d384411252383c4758b7c929b5154b0b4629888205841bf82590e0a196415f836705be0a441dc963f12520a8c707862911d7038cb0343b99ce60ee44ac444184b211040b0c2590e0a40b40b04829824a28044ec894d105226ba0b0c16104b2099c32c85f3057e18ac1b3898707a257641d388eb1aa2078c706961718ad261e23681592c2e3014936493181c657620b0c2590cb20b7c30e808504ce170415f83670e0a180c6d095d912b258fc6f381a7074253e461080e31a9e5b3c1e081611856509c56e48e39fb60ce4808480f91060a222cec93105fd14fe9e8888287274b0c7c8438f872640f2182d155060909661c7853f05ba557c1c786590b3a14fc504864505ba0afc315836704b2238c62d880f1d2a5692407c37f07de1bd43dc948d0b8e385c70882610f423b7c230880e91eb3fe480d88911cf5238e1c786590b3a096414482451922385c3dc8e1106fa3d0476f844f08c20994407c05f092909661c786590b3a14fc50485c705b20b741d3862b23d6203c1bf88f50aaa3a541ee834f04b609646dc8de711c606bc0ac8e04901f0b6416e828904a2094c71d855507ba05648ba923f0096261a2cec53f05ba0e3caaf853f05ba0e9c1c7862b06ce2fcc2ce950706fe221c28e852b1bea3a54529880f179a3af262dcf3f1cea3b145298101101d167632286570cb228241c7862b1dd20d9c1be8c5b0a3a15542ce8f071e6f44ac1734ee9a8aa14fa5f9c53f05b20e9c1c7862b23d62fcc47a8e9506fe0d3ca8382e697e714fc1c782dd0cb22824144825104a638eca2a804b05b20b742aa846107ba48fc4988bf295c7078c173453f871e47fc29f865915c60a2474a80d524123ba2571c6590c5614fc5714ef58d6e1ae4ac64ae386ce0a2416f8e95052218a497a82df1d2a0a8c5714ed7a5a638a229fc38f0aaa196429f8ed7291a0afc61c8fd71ce622447f04ed78cb20e3c2aa82bf04ce30e4749d5a51fa920b641682bc9b4330e47f2833b1b33056477e4c6f82b213c262dc7b91f4130362aa8c3892b33f547f2864309da3f7a29fc9590a7e09146488659071e0be43dc88851c21272e119962a8a7f30344e5838f0afa15fc37d837f06aa0d3c4ac8f1f048a324415182a505f20bdc3c98e8b042e1e6429f4c0d9396221c1c749cb848a3244504838f04a61ee44e58e3b110a0be44ac49cb871e093c3dc8251139614ac2bf8c0d12b1308662c8c250782190a606c24519220a8c17c82f7121e3c7c0ac81cf11f9272e3dc82531412483c388480f95522dec5c48d9916e514e616d902c871f0e3c16d902d0a71195611c825305f2316a29cc38f05b2195429c8367052218a46508e95101e1c1c4e5834f1e4a20446d049cb98421652407ce95291a3a541bf834f1c1e038c7ef8ef51cf518a65bd8b8914a64c545b94539857e0e3c16c82db0caa0a2432c86570c3a08e476b837d1e823754383852d1e6e11b429c8e9308fa303229cc245192230e40d385390f22560c1d089230a3514e6383870d1a4a203c1cc89cb18de14e43148a749daf0afc1c782d905b61954144865904ce57641be8f4101c601fc3bf820712465bc491883a11e6d19561c782a30caa1964315846d2c7e38dc76b4655871e0a8c1f882d9057e0a2412982f90caa58fc2368e371d2729d4b5a8e928cab187411c865518b53d06144837d27713cfe7f882791ce93cde9eb93cd19fe3c7a792c34f27990e3e23c838e9b134b6c87c93b8981b3f847398fd71b12447a497d281125d1fa660683b316710e3e81687e90e0e0e3a07bc495092603dc82e47e9871e0afc792846d24da1fa4133828905ce12e44918f0725851fa628e836705ce1fa47888f0712463a52796d5a51fe9241e8f596b5120e59c417f4bcd82023ae47688bcd1d893ba67f08e731faa2f347b24df5869e0b9a5c8c26506fa098252ac2090406079a1c7c65905be0e3c1e88f2517223ba470b96f11aba1ae46fa828906fa09949dc80630a2a29526fac37f1bea2952774c2e709823ba42cd8f2d05120df4b6682649e5b0dfc6fa834f1d2a1d12774d1091ade0c5c74a828921f21d125c8cf250cb20b7c1c791eb2e6a2e4470b96f10dea357435c84c329fa25d60718a7512e92e46b9a91eb009628243f88301060624c4774825308da38ec6d780e317213c96a2a82de9b9f0a241be8882871f196416f83dd071e5bc46ae91750d72081cb67815914ab038c4c6438f82b20afc1c782670972585c961438f85be19641ee815906fe373c1a7838f1d2a40b452a4dcf85be373c1ee4b95a50230925c9c46109252e4653a909896fb1d147889106961f1184236849294ab0f7452a961722ea357252acb9517222e4c52a8b7d2d8e2c3a774c2df074e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2314802499f9352267a74fc9a91d3e088c5384eaf841e050c0794e9f9352267c57241b980e606e274ccc411c2137ce7f58df320153a3e2df85b31fe10f5670783d49c0b1edc7024e57864e3be2723c76d218d38ae727833b1d01371e60a90c312650cb67548ed5065a3afa4cfc22b1b8d0846108899e9c272e947314e0d839a0552180d1ed1c260c02705ce7502023b12702d55b0d3936465d5928117852ca66488b291b21326e64d8a949be713bc7824de9a01a09dc7e44de388d204da6e0d17507b93686335905c9b3f194409b448f9c8637542474d9d937a09926cdcfdb066e3c123a3c01d0e8e0af26c5cdf31bd1359e37585169a730af479d80a51a71322e0ad938d191535467d7827504ee3a7a607cb3b0766303a50bd1a9285240c24baca1712e9353e86591ee8357008c0d5430d861a2e9a062c0c5264935263d59696928303344a04cd7a1d6335a69ec2091c55340e2cf8d0298bb432c62e42fb8c420bea521c23b1485280600c809d140134ae3d6973699fb008c6f14cf19a560ae2640c2371901031e05f80c69947020c67e490187de2402009c0130d3127b611d89ec95030434651478186e245f238dc78104ae38ea202c71b080a2a025f8d1d917e12bee8d490c320612b5657d874315a910162528404997b186c55e4c8d8632366c18b4c8b8262146a5cfcb9d01ca2e7a282c5050f2531e60c081831ca92e0e5c182791cad25364a68f7287fb089c1fe4c7586320c5c09e918e85f70beca764c6f849e52ea374c59b0dd25482375c7870dd5316e62d83332e2d316e7cc97169843379c1d14325864a4152606c3190e8e0c5a4a8c637062924ce4a88932980b1ebc1fd88a910a607dc9454215842a1e7c41341a5834a02aa499c9331e6524ee49d8c3297e7209c24a867108652f3674a82891e212ab600b8aac96fb0be49134a5586fa0a2417c9558933b208c50b8dc081ef125ca4680f692eb124c24a805f2ab1253619d8ef2928700e401a8eae905311cc09b46cba47e0f722ced6b5092e36222a0c32b1f75058665c8264826f058409b842f8506016209bc161026e01620c8c9431df904de09b81910cb210bc06685412a26058413e82d9288a1c0423689ff089e38422a0c22f019a0584040808319a6386400e846d1c224f74380951323ba113a09bc191085e19642a082dd05b20f7409b8f15230104de32c842f0a820f74322819102c209f416c944505ba04dc315849d0232044422c84b32b3216741be88288b3b0f741f685c704fa284438086f52b361b2c3d04541885e19640b0827d057e30e40ac854118f106460b0842f0b3a1cfc13382bf03220f44a0e8e1909c906462ce80d502c21cfc2ce846d085e04dc383837d2dba562470c819114aa118403f849512e916760b090a7085e099c15f873f06fa5624272d5a50c9d10be09b82bf085e099c1be8b7d22561392217c42f03c616722f8c5d30bcd10be217846d0b3a0b7478a82d902c2020c13e81370cb20f740aa944d074a48fc0118d8a8b3b02140b0842f010611b42ce827d026e2534066918b034603a46498a5527ae04d41d0878f0f221ccc2f8494d8cb23682217c37d02c20afc5e6894d07a210bc39f831505cd10be133842f133925365e6846d0b3a058409b865917d2440c06a926d129a2954ad18a7497d30104a5b4bcd82c20afc13390a70c512df66788d3d1a2646fc9ca4ae18dc653c24ced303120f075c0e688048be317c471d459d82c209f42ce82d9288a0bfc02b930304ce0afc314459d82c209f4483803f05b61674a22873e920f058432c82df054611b4483922d06fa1cfc18a8e191e3d241e148827d25ea0d9c483952901da3bb48ea87f10a3a0d9c0ac91cb2bae2682499c33b2109241e853837d0e7e0c5478f473f801e52d22f3c5b11acd1426079849889233cbc19d907087734b0c7f8413782c2142491981372c720ee425384910a3a196403483672b221cfa284c1370e0e0ee40b0813700ba1424b808ae08a13058409b80592df209f41dc952901061964034862b01a211b44ff8d25139a4e6c2cd85090e3a034428e83670a9e20cc4a083d1028a4af416f82911d1e550caeb818b19161fdc3fd914b11623d445f4928918e9142638681590a1244b42ad450986fa0f746cf43b982c204dc02c826700ba0afc04380410e0e0df41dc850909cb3c1c5be43b980ba021c020800f2756166c18c82e684230fb418a4137826e0584108890724661e5c02c808312d2145c6e887f1026d084609b85e702c258e42488907213a006491986170f3e1e2402e8659057e18ac02c957d010e099c02086571c761fc435b8523040e080464685811af61f2c1d395d909ca30946a78c531352499a0edc2a50b3904de0b0821100b2020c09b846d12d226742308932826f08440b0805908da1964133808306fa034478a89690c8a195ca5781db026e0ee479b96ce8773034478a80fd12660ee49fb93ab088e08bc2cd84d70b4a038c0c68fdf05b2577209bc159271a38641178023077204dc3c385229413009c0798ee48423058402e865900b2099c1be8a090e02385c70882110865282602e808700820afc5048b7da58612e2504cf370b4925ee107970c929b4f5c6d081a70462079a483c5e727551f2e47081e6885f32446c08d9d1b4e46fc49043b9997a382a03ac02f00e9096612c93b88727) (ReplayFast.packedGroup 6 0x2c1c3a18ad0901f0dc4112926918111d263d5874885db5cf43e08c9305da02ea3e0c023028620d46b04637818618da3a3c52b295d18de02c8637142202140688553293118de06894af0e0615540868233015a11d42a98159199a18dca4c8f1e814308cc02c8281047202843a3810d0f820fc4a948637027e1e5c3c487910c4255ec38186c51ac11f063a380590472028400e80d12aba356c447863d295d1d1e02c823901421f041199171003a170498c96b727ae180c30e801d2d6e4c6411c8de70e8d1f06acb9381213d02860418c931422028477647a3811a08123cec7a30f3a50dcb1a95d88f4710bcaec96070e0a407c19c972d041a3f7a3ced5fb2bb11cee01a82428cff0b643b6861d123650b2323d3b91dc609922f4cbbd14b612945dd40fb80ae03ea29fcfbb04f239ba278c2091d5d136672582791da10f5e4928cda86af0d5c68740218042419c236802186fa008404e84f10c8e0f5c11785012c561364387870b253a42247c191a31b8e3054a93813504211366278811f07ae1564323929d09e20f5c117962b06fa008413380fd27a24d0414490890a7e34f423385e90b32166c22b854f235e36ac1ce873b174e349426c8ca88c8f00840f183d68bcf529c686450598be311a278c0cf07af0564010404d8c4a0ae2010c02104fe013430186070e1e1be43858f8307ae047c672850508da1274042836711de422451a846709e2468c58a4505813a378c17443d7810a02740688c85019e034404288ef146a11d41eb440788f240b21ebc0fd1fc63f547b286471ce50136026802106ce180c303870f0df21c2c1eb876d0aa61c3c1b38407023e12742ac846707b20b9cb0b89e30f45101e2a9870f015a033c23a961715da309462a8cab16890f5e1d3809d07c60f6c7a7822f019e15542a78501034e58ac08f94670e4a119c24e890b00fe42f463f8abb0b4a3642026c02101a20274ab58de305c655b4259849d28ce4f448ff83a704fe17cc133836701fa180c303870f06fa1be43858505080e0f5c3f2854d1f52197431084670cee03b42f3879d114e30b4138867f00fe477cb888d13276a0134ab1479d9f522d2c3e0879d18651f065fe8c1925d2318a3cec09d18f6300c60f8c7d15fe06640b2830b0e9a56522f3c09d12f244ac8ef85a52912342c497893a8a0b0b8c04e905b05520a8c9d986772479101e171946707ba08bc9a097350f3a33d414f4349810a1ac49188407197d00861a48021023d07a637d870d16ed008606781e90f660df401080d10512550423a85051e3e3c94108872f155914163d9809d04a648346a38f92804307a406883d90e5e1ecc1be8289137a14147188021132e1fc418c920d279500861be85051c620a24491834903d203441ec872f0f6626f4407951f0df60964010450586920df40f480d107b21cbc3d98289137a203c96283672d320284afb8d250f26265c371854d08ea135c0718f5c83d3304c610834903d20a24a8f89232d9e52bc071893283d31bec386837d01a228d46098c21015a0d2404e8289258a179c23a8505279a07a461a89a1173e42bc47a4505987a0a248958267013a03f428282f90cea1e446468fdb1ce63c1cb5a94f718821f022f3cc2106fa44ac0688a3518260d24133880f08ea173c7ea8f070bce3f8261ac58f0b2638f2610cf1f182703441f14bb398560f0c5a54bb187862d12407c2332282203a5cfd66f285a3082282c505241929562e4813693e32eeca318ba892173bbc485879291eb30b45a68c65139231b21a4c46d0691210e1a78c128a7f14fc144483f86a23cfc10b47d987aa27c23e0cf2f1cd91b2e16b86ca869311bc25e834921120a2417493d1277a519c3e0825104a61f649a4883e8fb312741b3851d0fb11f067a087c1107f01fc55d89328f8312741b3851d23490d261d38289048a12741b382e706120d3c52a88f501da58ac9a0821904660f644f1838d241a1f043f8851d173e0d24421883f116a213c2b983f3176123d61738289069e24ac9e888f504661ee472048f585120b9c4918a551e4a3d044f1946711ea1bec01048f58a2a2aec47a4a5585120b8c5d9905b07ba5b346b787b314aa20d25d9d3d1045e4d04b9a80e91f4216646e74ba187660efc5d04ab78a1630d220bc835082e1e4a1ddc3bb17651f0655b88a7157d0ffe1ff80510f8109362ea824c9f5f01fc0714fad81c62e52685d2810f5e300c57f8d0b16b13e9e05691729f432504917480fa58a203a684c7890f221dba4d7d5a5135d14c62988d089f331c5cb7086d497f7172c380928717f506c60d884329e77309447d8c54886b52fc9a9843499eb03a467a4b2b9e760efc5954f93810a17344774f898e5e32fa7c0c0952d95377e1a78ddf1a512e565ca8c5489d33bf47ee84e91fa937be6f791049eeb40bc1474f5f87c6572a5d5d4f70fb12c566c88bab077e2c527aecf0706213d4e2df915e984302146104f5193660e725e1cbc32baa2eaa1cdc39b22093cfe05383971bba2c42375c6eb0a353ba631b8ee89a1f4fe43c945af9a1e16bc84985b5212116be2d685af21293ceeace8b3499971ec46654f33972e54645894b97877a2e5a797d47713c93b6e829904d0a6a3b6a774d0972a4e0842772c13705c53b7e9e889b289571e3c3c284aa9d7b0d3c8c94a1ba0b6286c87949a9945a519a462d0151ff6)) (q (ReplayFast.packedGroup 6 0x4ee6ab84611651018603085e3087101862f1868b013a006432882050df2141c34885a10ff20adc030813b19422da45bc8b730526357a09dc5a10d16027400c86f90d261a442e088ab027625eca7e40618d16178c349846100c11fe61f887f901ea22ac2f64acb91ea17947034ac988da0b92563c27f17d52b162e396632a1a35c255fc73f0a112ab61758f84953f0a0402c44c98b6609e4264911e953b16cc264818e95371b940b14a0f8fbe4472504c0230119280e13e80588bef32dc65788190b0e17da4ecd1091a32477a4e7c97d21fd271e23689b180b2419a4d0c0cf055925e604a90ed11b649fa4a9c8f5211d23be04287b30c06181c477493b8f0e5c92248cdf1092124de046808a925f07b4b304925850e0162485c03527461cea47fc035005e392a47ac26700b21e2a474d1a31785054e02c8153050d223e2c9858f1c5922061478204901f027400c90ba8ff34bd4b5047f7833247d23e0c245192208dc94947958dca4b7a3a4c16506da283a3a1c37b07f51ab602c82048cff31a4a1e8c2c8bcf0f4491743ef857226ca156c059023d0a0e02c812284270c5418b801d1bb9061601195970dce4fda06cd50b06be1ae42d440a191022af2011d3810d5a01641098283050226dc460802302220204041811917ee045433f82e3055a358435c8f532976428c06c86030c0e53e415282bf030a028413886e507de099c04e80fd0966549c3f2863d0c6e06dc2f38c248cff02840c2805905020a0ca5d8023136e0fbc10981190222045402c80830cfe2ea484489e307b519fe13885590d3e14b468041858e86084c0c280230232044408a849d00b2028414085f3013a1e543fc8953161219fc3a48abf05c6428c3fb83a70f822b1a3fcc37703091fde0408083054a2fdc46c47c1ab9e273a3cac1850be6016414080a10046084c3a187c10d5a23040888081010604645fb8377022a127404e8af50f2a19fc5618749288a0a9455c4795822a12744e786610f2a239c3a483a7116a428c55d89b08f830164140828329761d0c0c28023014217cc46c8377013a2ffc24e867f1ef11e564e788e924151d263d794d91c111d0e05095e10e8602846154743845a089c56e46cb85b250b2356cb67030919fe32e86610cbe54a42598ac48b4f0ddc584418580b20a0c011818503410bb68d492bd2061084e2368022830b045423689dc81770274aeb809d1a95008e02c8283050202eca8e973d0046515c05081850e0601fc0d5cb6701c63f320c2c06900b20a0c14080a1004602eca8e973d010602745b381ab2a86575cb06814d042608945fe8c6902ca1ebc0c287fb10a64cd4a988c6b0ab2484a109c09d2a860534aeb87b10a4a084a0d5c383257a3df205dc02300b2181c04e80ad019e02ec0ac8ccd0356169c04290cb2b1e1f8c3a986d48357016405682810142033c05d86f102b2333437e87030046515c30386031e6a06ac3688e4319da109476e86ad05c2572c8d19158835702b4666810d00b20204041809d0daa113ca38802703562a04068925a83571b2c1f140bb819e008c02c80a10506016404e82ed0cfe550caeb80d101860ddc1ec80bb07da06aa33fc2ed022604341c1862f123e38bc1958dba85db030c0428059013a316caa195d724260ddc1df91a91b9a410a0abc6e31405008e02c86070102020c07782ed015a044c0ab87030de219fc00e802319fa470c2c584990f3e1e64067802301de47ec35c86d101a21b1651a83e3032119fe1768059138e0bb406782ed014219fa356c0d10ed60f8a33fc0d12391055e02c82830cfe020ca89815709bd19fe176811301de274402c80ef01020bb4089801d015a33f40418607004619fc2d5858b142a5be41b580cf00b2020c040860701de044c00e8023015a33f433f860301421ab43ca86c50e851ab608980230fca1ab42ad467f8f2e35f488d42ed81de0164303860301420a0c78a951d13fe048411782ed0cfe1d247128023191e1e5c00e80ef024208bc78a80590102020c296911309aa427488d8545148611ec2ad876d23511d2602c8f152a3a27fc0778121045e0bb401185ab0b161d242d084d52db21c240ac87c08e930dac3a1c4491ac119fe01186070de21bf433f836b110a10946b0467f80463bd4647463785c6594c15483dc8b470f8c8d442ed80b2181c301808101060bb401382390b46169c31b82e3217a54ea31bc05901060204176802701de048410c85f30c5627645008085074e049433095d085db03bc090822f2a3a3c5402c86070102020c141801f08a23874225921f141237542c5847b05da1c0c0ab867f23510bb63c487151ba2145a0d5d04309bd0686133908e814312f405040d98f221e541ca86c12a5226dc69c40a180b20a0c140808300d2028431b95971dda27fc9c0945701d252bc3dc86f701b2374c85540d9813a1ee44ff94af0a56565ca228eed0c06181c37b854718fe15542a987030a3a5474b9e80d91e2a08cc2f9862b120a118455e8f2705be18f41d3871d05da0514a268157035646ec40781a10f5e1d2456587f70ff22a6c54e8a9f0e862a4a3fcc65f043e57423fbcaf915aa2bf23a4c371044a23fc11283e50ac6059c0c387f70ff21fbc4638bed0e922c9a0d0cc2515922fbc6148c0b0ac206843a1893704362cea407c09d1602223c5fa809d101d223e04e8ad9160a) (q (ReplayFast.packedGroup 6 0x11b402c80810106008c32b82db05b2062c282861d0472547426a86ed2b2634cc88490f908e604dc27a94d518b64b6c9e19587030d135616d951d0046195c16c818b0a0a18743778a0300b2032402d8c5b030e03bc26a9559277216aa26ac23916de2ad417c8cb90d2213546b3418b8316533c361425f8a1a03d20c5c6c304be1414236847908c2047c24b818b02b249b2361c6c30ffe11b430e82b9003a31047a2825f0a0a0ab4404837d02b234d418c8f1e90131ffc12f850502b234d48d447ff8a0a097c16c8473026e05648d447a5a15a16a412b83188d87196430e82b90eda097c2828421139d097e69d8f45205a15543d2861d0a5a1b0c12f47a58c3a0034020931912820af2361c22f002a03ac0b9882c84bf14b47a2822f0d86142c12f938d19a5097e30e82d91912097a361d42f0a5a371423680231e8a08bc30e95132a3a048428d94ed2d6a13d2282c6c30a091d8635a86d48a0b171c3b3942d0a0a008c377c47309e91b0e92c85330a0a01641228c910b8e1d9ca16808304721adc35986c305460a948f182f9110a1bfc8e180f51bb208640718d3b235a11b483b46c38d661ae42cd850500b2171c3b3942d0102020c132959308da25a2338c2b9003a0c62282c5c70a721d9ca1644fb81da353a27ac13712490bc68a582f08433141402c8081093a027404189ef04321b0c201818b030e53dc27a86ef015a030c0898027021a33f427d851d019e484c1b3954300d2575c33888530ff62f3a377cd3108f5062e361805906fa0274aa195d70d860d9c33888530ff6061c04e849d0a0a016404189ef04321b0c04083672a86008c03486ef086235ac2c785992cde062c27d8c3f271a3e9c4ff418b8a3a062c0a6960c8ddf1b8c28c851b0e0e4e3479b46c38806141404e9543093a008c03486e300b24fc413380832bae02ec10c86c30a3214747e78fc30ce23f142d88853272a1fec467818b10ca5a8a361c0230d85100e3b086ef0832163c9cd8597270a010c0c38505093a008c37181630a361e941b094bb1bde050402d940119262844061844d1202108420147a5813a141437180230dde417caeb93850e2e14743d284190b1e550c24e806900b22494040826523ba331c90947618832165c0218505093a0862377c4190b2e010c282849d0432141437184190b1e4e6c9c280430a0a146c9c6805906fa3cda361d6b5124908667a6951c83d303b455a418780b2141437181e9030e020c04080d1093a54749c28419285e163c171939b0a36322c6c382e683d3016404080d1093a54744ff8505043213ec3618d9f05c65724054853d03d11b0e28280d1093a547402c8081043213ec0118dc50a361456b5a828689f7145cb6985148433016404180d1093a086405d809d2a8658349c6814d1df513d624e850501da329c27d42199b3e350a0c3c059030e0df42164187813a034424e951d0a0a1bbc02c95930476020c040954300d2383c68c851d098a05043618c9302422404aeb821924261d84206942f05d20e9cb06814b09ea225c40487ff038607c40c347619a8604dc71d82572975141605d809d2a8601a428295d701c6089491287fb10a619c6665822507f5178e11283bf236a244227dc05901da432c1f8867109f6044c371914c89f74c9c86580590ce228446d784fb0bc631bc8ee80ed05d6099c01180bb1f9e3f14760949d1ec6094c5438fd11e2e3aec71d865307c62bea338c05909f6178c99391dd04ce008c07e80c301763f3c76094a91f1a0a941578ba307b23f022f1c09d264e141402c91dd21960bac133827d2a5251143cb85e3054a0abc1ec8ba31eca52747eb45e380b2020c50894f1142a1c1c28d814121a60b9a215ce7d0202403213bcfc104ee3f8210ac2150ce2209c1018493084e178c2f7965f08563e1c1448745201510ae33888270406597c10a8493084e10ac2f185ef06d61d825cfc67b19592de657995af147d1d867028bcc8bd730ac2528c2c842b19c4249842b06d6375c5d38b9f0b1e1664338821506d6124c2f58761026e2de23b0c7610cb52e9e3388493084e10ac2f18e04973f19c4249842b06d655f4a9b4b7996f202323edc2e90fb60b8a5bcc5ef0bc60a1a5bbce9505122da25b7d2f50bde4c9a59dc2d1258509be9cb919904dd09ee13d818323352ca631e829f04092c9e2d9867b21d232ba58ac26700b12c261908fbe960f04048934b058a5601fa41dc669107524762e380670bde10cc2868431277608dc37f89050b521ad435c92650cea2472580c4af17e50b262db82c895fb1edc38a4af984ce01646504ad9944609c2410c273104234b23fad57d00b624923cfc79f0f121e5c345907a89b702748018ab887ab0f5426d428381da0a0a0f3c7f5211a079a542c33106423c4c2708f18814b2a149038a6a809b029417d804d053d2b5624982fb09292b4638486f720f504ce0998e0c93ef0084147497b835a13721f4c3e907ca2e723fcc03505a24de465b4403880646a23e4c26d01791cce09a89f725f108463c3835304211a260b3821b0fee052c3444247a2ee5b5c1234691a5b60a4e993864680c31824328809d011a018404e80190c7e364a030c20500c218fc149864d0d221a2c41a88850e6658fc40785948527027400c8e350f9104eeb4f8b6f20c5018632886930c12180409d806108c20852030d39b00c1) (ReplayFast.packedGroup 6 0x61e0c384611ced061e14a8e7918ae11e408f8a77094a31542a382b51c9618ac2398e750822154c2aa885d18b221a43d393bf030e39ac09b82d91ce60cbc73842d3852a19f462c8e791cfe1f4462b879b05a631523e8c295013a39fc73c87b721e20b4c21d479b894a18cc53b80d1176d103e14a811f14ee18ac73c82d318aa10ec2528c570f6e43ba169c29515da18ac2aa8b4505a6392c08f8a7701662edc174814928aa393a169c555168a151c629855318b202b44e48c24852b0a54207846d036e39fc169846708de115c2ad8e751c9639dc2978411012a1844b0842d3881e0a5462c849d097a12bc53b8c45043a44ec867885521ee309214ac55318aa0a542378e4a852b11b473f840f0e7a127423384570a9a39d473b8c53006e18440cc8909052a2bb416987ad145119f673c879b168a155c067867c8f3739e42a986ab815a315433e80d1176e1534629819918e2309233ecc5514ee10ec2528c570c9a1ed4877440f88da2d142aa8e7f168a127462a846708de115c2ac8e752192392c73b8c59081e025442e8d1d10d208ac6d6920124e918d63b583e3054636c2306c26700b23a522edcaf90b821bf43788603120a390c7a74583a64e3e1456a44ad964e4a0c65b426d84da176c240c03d26350ffe1628ce08607008c08f42b995f20ae204cc2a306060bfc1288791013247a41d142b58946315a159caf9026e2b12093c46f1591032e2ea882081330a8c16f404d95f2027409382bf01323694076810d248a013404e82bf013236940939245041e34f413f8ce901da0afc04c8da501d234f415a80eb0195013602682848197032c159412783be03a4076810d01d60afc04c85831b4a18347c282b50522043c4c280ef013a03f40938c9f1cfe39f473c8e77059e19ec2008e73071a1e6c73782891cbe2dd45c685d526c24a2424088c9119e233441e8813111a235c35786ab095a18d43d488c283bf16e42d99020824f2be415f80991b4a166408680ed021e080c10483ff03be049c027867d1ee1049e087809907fe077c807802f01d203b408680eb057e160c07e8079024e1f420efc0ed057e03a415a810d021e0b3c44b8fdb071a3edc19481df1e09225e33d80e901da03ac15f8583013a1e6c1448b888f372be46d2859901da080c104867d912e1e6a1ffc0e901da0afc04c82b520420b3c7f0838d07fd160e13393831d290ffe89781df83be0562093c7bf005e0afc04c8da50b3203b47c280ef01fa09e403c87d711a2049c8038ca52ac23ff2093c2790cf6160a04cc10d01da043c07e80ad2c0a583c04c81272bda0ffca4689e500a200bc13c85b3190601e433e867b0fa232cc3df8ca5200e358c22f8e6c87ff0434b0781272bda3a5463b804f0baa03f401785b327aa01e2093caf901320434b07810f2c0a03bc0768203041203f47bb8c77009e049c58b89e508be00bc13580790fa21efca198f95058a401a093caf9021a583c04c80ed040608247bb810f2b9603ac07780fd1cda268409383ff0e1e586a1ffcaf901da080c1048f77057e03f460983ff0c5e26ca609c23d00f90ffe8988ef2824f381c8ca95f318250266133810d2c1e043cb0295cb057e03b410480fd0196033c60a95ed051208dc6498127183e27940288c131cda117c01785b307fe518433d8f9d0132401a60fc28f183e0a2260ac10d2c1e03ac07780fd182a11d47364c1f960626ca60ac267182601448ca89e4982716fca294bf59b4632c20c5c18b2b6a326a57ccbf515f2304c6d34af9a7422be2609ccd127a5302670b96fa94cb0ecc5324bf79b3e0ba257ccaf917eb341c66183291ae52be657c8d3719ae56946c04937813a24da0d4c20903521e0a592c5e516492fb611b8a2b0cd61ba48864beb8f5e54c25e7ced30202403a5e6c6b925d52f0e02796c92332248244dc5b711352486139892091b70b4c308809521be236c65d4ba7a1f646da5b7d65b16d71c3c0304afbad5a292a531c3551d1127fe1be892b1a4927ce4ff8e4f270227ca4ffc9ff0b8a27ca4ffc9ff13e727cc7854a5581ee29d24ffc26713fe175c8a449ff88e6099c8a482751df61c143db8467224a37d470d40018ba632741b788c9000251d24f9c26704f2016472749ef8832163c9d6499f8d725cca4b4d6d921f20c62226c01f089922660308898818f08bc063479b8506476a3a1c2250e850f5e3cd83d684231e5c108491186fa0162480ce9f0ade267a325c64b14a9047604e811c912f373c147482da46648d2404c22b1a5517e664785f88fff170c79a4655857e41aa1f8c3f10ca91bbe7a0828e87db0fb48c4444d802a1132063c237018d1bb611c8c9486f30de44f946c3874e2daa34ec5c321011a4622390388a73027429c82e88ce310b47074539823a0b7a282c1a327a113d6304869c89ab0da453142b98c820ae20c7d121031d101e02490d286931e9c5b491672cce2e1c176c5471709062e10d821d043e28f20c3ca7718a62edc62c96671689047630e81870466062c1768da502390bb60c591ff030d062e0c5805901060b642828657083204dc176418b830e18746d294ca830f061c26a942d080e008c0c585050eda0d2226ac61d030e3694329846d09aa486c1f144d5830e062c2c984070046141426a805904fa18741be87f1246254a4b048671265d1356011871685b700841bf41878a72)))) (q (q (ReplayFast.packedGroup 6 0x3f443e090b083cf2edc62b87890ce619bc5648e4321623f42078c24f06fa0a1205fc0bf122203c205fc12b01da079c501952905fe04740f583a7176e0f0c1d594d9168a305c05f8a8083d7280ca94866f0f221e245db80690d8e027462b8bf915da1e0428e91e518aa36547b78c5883cf4e14011812b04ce02747e78fc30b622edc1de840f048a00f462b8bf915da1054a02816510be214c3e18841230e17441a6412b86ce0dc4127840e81e3008ca6a40c781322f7c6128125018e0c940f580f102560d9c0f383708257047c076812b25ea0bfc10c811d140a23a2095c303023e02745018fc91f9e08648f5811d13ba3f4433d8bc481e304946128bdf0132134c06380f1064a07ac2fe824f004204ac04e83712c1a3f22095cfa901fa47ac08e8371092e117c23e80ad07e63f247388fd11f86215c4458807168a31545db921d0d5618cc0958c668bfb008420744d3824a30945ef809903d60c9407880ed0102020c089869f09a64bd4a949471043235f46a044d3822617f407680f101061a7c50180c3142227441b889e883d70c9407880ed1dda450426981eb1406030c1198c13142227444f441eba28203b4776952929ae51c40f58a808bfb03b4127952928e21e5c63b44d381da08cc1928eed22820d9c0618a1106e2093c5454325897a0c921b8c37106d22b32192c0c701e21274076832506ce00840418a03022a0464a9482ff0cde0474474908907b20abc6788fac864b12741928b950a3a468c712920d023a277469b84de864b12740f392071345079e637824f0a5a3e8a078c1e701e235fa0f3c0f1045e03b463883252a520bfc33781e6864b08bc0768c7101e2031c127895123ba076c010832483b708bc0d181150f9503c60769449045e03b463880f11406137a078c22f01da0bfc078838d18e20b9a078c0ed05fe0abca948791034e08bc1d089d1142200847d240c7874e031c0ed81e8818f2e9406083a701e2031c0f4c3bd07822f1a063c22f01da031c8d0934113a22842060c3bf077a2c4a04ccbdf024a026406041db81da54a417f811d1a1102661d381db01322caa0edc0ed045e5cd406685050f9503065ef80ed184a04940ed824f03d208bcb9a80cd0a0a462c0418217093a03b423680c1142a288cac88fac83d32f7c0ed825104a603b409284d30046020c50181e901a214e42fe83dc83d3008c07681e902c61c5cac88dc48bfb48ec151896f1e860b8c8ba8e3a89a72f7c0ed8251049e094c076812509a6181c13f8ab50b4218d406889cb28ce4f4429c85fd07ba48ec1518db90cea35ac712912b0dd614b22fecc810bf918d60768607156a07a440980d127a2370429c44d397be27dc0f480d127a214e41ee82a322ea384417141db97be049454181db0512103c1be870505b5076e076959101da0bfca9481db01a218d20edd2f50432076c50895290ce64e6c041815901da0bfc151879718ba14b4a8091df13f6055c08c84d31af6350231ac0230fe218d429c4a8397be03b417f82a32a521e5c0ed8c25024a08bcb9a80cd0a0a462c10b808318ee127450a8559081e0d9c4538c790a9e2a0a63cd1e317bd103e0769529081e0bfa63bc0810106460a1b8c37117f1268e4d18afe98e32334020804502350d761d9835c98bf18cc8f84c5b82fa2ae2623c285040930fe46b9110987b52e41434389a2660e240cb8b5698432c4c10f821d14b12be61a7892a870f0e1c9c58a0483532be40d442db95f20b6a531caf914c527fe57c89fe983f2be4a68483b95f220ea4fbcaf913ed2b4657c8ad0920f2be4483464195f21902562caf91589028657c80a0848f2be4123480f95f2203a010caf9004106c657c81b0907f2be441f435795f20d5a60acaf91dd12ade57c8ab698272be48704bfb95f231fa20bcaf9082d2e3e57c8f74971b2be45fd495195f225423e5caf90f952dd657c8e8a825b2be40964a3995f228e2559caf91565251e57c894696532be47bb47ff95f21ffa593caf91dd52c4657c8b108d3b2be434e407795f201da58bcaf91e9d12ae57c84aa95ab2be494341d195f20742212caf90849113e57c844e95932be47aa4a2995f236f2510caf91a2127ee57c914c93772be44dd49e595f232624accaf9171d1d9657c8764923f2be4719491b95f237aa487caf91ae1242657c8d24920b2be448f478395f21e0a392caf90e49019657c80648bff2be42ff482f95f220ba47ecaf9121d23de57c890491c32be447e48cd95f223da31ecaf90c790c7657c831c91872be447048bd95f222f2455caf91155221657c888491072be4441484b95f2212a423caf9108d20d657c8834827f2be409f480595f2201214fcaf9053d1f9657c87e4912f2be451047e395f21f8a3d0caf90f411a7e57c869e8f332be43cc479395f21e4a10bcaf9042d22360cc8c70907b29dc5db80b3168920860398adc90272be417c85fe8fa33c0478588911c9d1e6e10795a6877731d48e043ad875a0eea33ecc791d391286167902088a72be45944411aa0e130a0edc00d03b5103e04e867527f23e94011828683d31b4c36881e8813303b4865809885a755f416f42b5849e4b7415289fa83b700740ed429595f2114a0c3c1871cfe0b4c2074187830e027453b82951cf2194431f8bb708f211cc2308e4b1cea39dc0598411168a21742aa886918aa10ec250891b12b1) (q (ReplayFast.packedGroup 6 0x1a0617190bd12b50c1604e80190c0218143db887f0bba1b943f286090c4a105c6c988ab21f2245496d83048937015c24d45098e7e0a84284467383c60ba2337c3dd20b60f8a0dac9eb036917f681282c51f3d13ee01795f0891f20d4946448ba6f6423a244c0412606241c0aa443d8a36122c3cd431da0b60c721d1c9dd16b50e5e1ef90a8813f00fc881809f116e10f21adc6d30da2310c6fd42098da61d44104435182922092104c3510e0e1d9c10482330ed6156402c80830226513484485390ab2468c2fe43518e0e0d443b3820904661dac2ac809d06ce1ae411d811f08ea56ac4878c8f182237ccaa180d1029a0b3ca7b435186a21d7410481ff040226ec48f87670ed6156404e823b211214e43828ad5121e0564546848f09121f421a8c20903fe080448f876704661dac35c8c752b960e8c172834f28560d6a104c7670d721dac1048cdf16220d443978217072e13ec677805889f7082466f8351042e53ec9e842098412034410482b98ed614e2104c6b904121dac15c918f285631d41a7866f0aa60d6a15cc20f0d7213ec56a82b88cdf1dac15f95cb0c6a2b546d24635907e337a27dc4fb01da210a1adc5590e0e2a346a28abb1e1104f635c942b063604f49de8b13151a2e8477e435386a60d6c14245fd951a3c222e8c449199116d65a18a4a8acb4b0c73a45638b86211c3054561937a09822afc09d003228aa092c2eb024a310a29bc20506ce57ec5af8342859f3c341678efc8a4f0a1c147805b1b3913d67de83291e19000e001880c89a7000c40541fd800607f2266c0030fdd12de00188ba895f1d7c3a987928953243c147443d900a55f2208c03d00723bfa0c8c1910d86395a207ca43236107ae32e89011e8638942f9851d098629d40f58fc8880319ac27a43ab8baa4b3a1a6c2e7069e137a192c92f10fd061e35f8186860742f44ca429d8a3a492a090c11f024203bc10c41f9819e544c10c811e83eb277c04e94f683df13847ee41bd8b8622142d4400380062612097cf2b04b10026017826b0485000e23783030012151c6b68003001226142b28561095e15545a94003801226140fc877d0aca15840fa81ef0eee000c3b584af088a31ca001c985001215ec14e800319b206f4690812f10d211b442e96151a5d06f60018cd9037a13bc6f240098ac2157c63188150012157c62a854d0efa07d40f787770abe1114635429d853a12a44c284af097a12ec208430388ae26120a3c70300c1000e00185650ac2051c25785471891051e40a855f028e0c0c3528d1a828f119c001c30319b2000c4c140098ac2157c5a585471691000e001803303f2159422d8473128a253c2008095025e21ec3f0881f270a25c41688cb7274e43d40a3806b00110c0e6c193a103f10a762a7815883f716c420a41f9853a119c14e81fb03f236a4237845719f6339c6758611087a21a442e88d321fa333c0fd81f919f636a43e6945519c50a760fd8da912ba0a74181893d064a260c27995e500050c960fd847512b90c0e2738302853b07ec4ae829d060711d44c1429d9b5207e44a785b503f6257401e841510ba21a421e8463128907ee0fd8da903f2253c1d5893d064a260c14e830312890a762da8565053a0d32192c45b064a2512181c32b06050c962b28dad10f61f841d5893d006a0b4419d93a7064a000a1d5c3ab1306103c22d8944881f15946d688770f8e0a7426643ab806e5b520fdc1fb0aca157c62a84af18890c960db8406853b16d416886a683f721cc0fd84571b5216d42b28d8d05a234520fdc1f903f6119c6ff41fb83f200dc14e8e3f03f636a214ec0371b5216ec0fc85610abe33042938e211c7215ec29b8c6283f713b40fd41f988e60c940fc8da90b76330414e41fb8ac6157c0fd434d825e21c48dc432588da260a0fdc1fb1c450c0e9f1895e8507153c6f7852c84b72bdc1bd8c2e845b569474641eb97fe532446c41e9845258620f3c531150a0c844bb8f1a82df29945244123899e1b7c57e40f19ac245da032c065232902fe0b78a2c8133048c05f809900b203c4612809d23c6034489e9467093a12cc1ba81e72a523a543cb95351c0e1534387968711d5079e62a96b501ca14747d74123817e02640788c2523c6315457687b101da0164abc874310ae22d462c8b452082127406882ac81e302645c040bf813202fc5c040c7809a048a05fc09d18ae309406380f106ea02fa078c22d044a2bfa05fcaed013a309404c95db10aa23740638bb7024a2f7c62a80f12c1a3114072865f106e147407188b90be61b8c62c86b100b202fa078cc552bb6214446388570cea03c462c86750d22314c0f385591761079e62a88070ab2107c5a240f1878a4cac3488c52818f2edc612809917be0dd406380f103ce089457641e795da079c25e874683cf576c42987fb18a2311432f812b244a154c62c863304f21a02095c51d1f0503c604e8c56818f12dc1198282817f1b443698c43040a1c1437a890f06fe1f94351872f04b6384a04ccc25024a2f7c04c80c7017e04ac36380ed013a315c5768bb71e8e214c4288841118e03c45fc8165249a079c3828707077a0a241228253069a1de44b28c59132e1b4c62187c083cf04ac076809d18ae2bb47a38853108202fc0788bf902ca49345db81eb0ce619bc0f38e4303d23f020f5c09d18ae4834a94811d04a6) (ReplayFast.packedGroup 6 0x498a3cdc7ed1f9119f67018ff689a7134c41c82f28bf3209c4c085f886e73a7433e83728f0335dc24c477d8c1a2954753476195be3bf23afc1590ebb3bec376c5df12711b060ac8adf1df514c6ac0840916790e0e3b3876d283246a2123ca351ab108de1958fbc83b704440ed422d942204344e841eb8d46175a0bbc7b9048d05060af922680ff07ac26f807f002e5a7c30482670bca099445f801d001e08dc38186f11026100ca788141057e176cb9441419df605dc9618b6d06522bbc82b902909fa050482c41eb89be170ca1d417796da3bec0bf92c31d1905b60bf822c80ff01fc77d81770b8a05b20bbc07f1df6003c86b816c80ff005c2e185e504ca003c031823702ee310c0f58703080614c437e87e300fe177455941eb8b86435a0bbc5c3001e1adc86b87030a6105b672e814113d104c62e1870302be182a031c16d050218240318639041e080410385e5046e04c41ac89d122560c6466f8315171e05dc36086bd03d6571c15191eb0dda53f42958159098629d41c146ed945a58aa0f5c16d026218e4103820105020d645c78063041e27440bb81eb0fb20c6435e831519be182412c9357071a1bb46c78eb1234507ae100820f13a2081c5c78cdf03d64e7426f41eb93a20c643608cdf0c12046c31e852b0cea07aa098c75d0e061d7431c87610c3e0afc0b682010bca099c31c82070262503c3af888302ea36dc3bbcfcd1f8618b47e5476182da1d7430486390ec2099c11b85db0c3e04c4a0789128ec318e43b081310c3d1d8631c939d0c3d1d7e38185c300c6083c1278ab502ee100c35b877e82db1794031826306b218e43af861f0bca0164031826302da489c31c939d0e06057c40982052c020b8a3afc5e500c6098c1ac875d8c7202ba0e6c1cd03ae085a1cfd0f91d5a0f441cf44699066211a228cf0d1e063aa42dc8d1488074ee44098258831f010c02e801f270a3b5419d8ea91486025a00fc2a100ba010c00e801f0eba1d7c0c784690ec1063e3ae8059054203a4a55827d00ba5c44769818f2c4e0afc844846724363b2c201842108a23aa4a6e83291d7d1d76233801f003a0a8402e80430eba11743b0c11d14191d761508059012203f413387610ad61d723b0c2a101d2016490d94ab04fa0174b8882bf217a2814844840308a21084a6e82d109e9063e048875d00b2099c1509381144a3b443af84671d9203a490d8ecb084244440c78ea88ebf03a4a5584550896100c765456b8ad632da3aec2a101fa016413393811da6077c5cd43918f260e4445e47439c9209e475a456185a2158234bc333161119560b689a888834c9c2204601a5b60a12182c96709250c06387815f8d2e0c04304837f0cd61a5c04e801906021be42838a2100c25a54237860900b2057c407830d21120a96a628e7282bf0c0434b86010c0a027400c866b053e177437c85070e0a288486080612d2a18243db8655054a0c140af874305ee2acc3ae8b7502b11d76304809d08ce1d7232ac69700c21954b4a475d8b4a0c9602c818686031a5c30280610f6e19ac04e801906021b94192887f0ec22bf2180c6970c0a1804304866b013a0c0434e972b1bda0a9c3d146978cd6596c3db86968e87383c7b646eb8b720b4448546e984f212b236fcca508fe21d443646c38c2a09e41628b9e8d7f12740fc46ab83c634d234bc46d23a51096378842503791a0623a905a8bbf0534aa34561820216e439d9127103a0014507401386ce177c04e80190f6e1584009859b0b42164c44c8c3b0d722d9c3558ce88027027400c83670bbe004c23685608cef0a1c9f2828e8ac30d9c2ef935b0ac219dc6a987b70d2e4fac34c936b0af60a0a33bc5df06ce1edc8e996610a4e15861b385df013a006402c87b70cee1a649ad96611a063adc8e9869708de467433295210d7228ac2e5808b0ac2005400b95710636278c4b9467786ce1edc2ef919d0dca494490285c708da1b94902809d0032274c0098ded0d721ba232ac46f05c5177e30486308b47059ca6945718ea21d743c9434997122e2c52983491619158e08e920c8a8b04d49cf429780921ae4a26855925d505ce2378098824f4fe41714099897a12cc236817301321c3c28e802328ce049c24e865d0f2e17cc04e829706c610b49fc828305c615140ac8d090b451516a2a89aa852f027446c8bff0ae20a5a0b9c46d01321c3c0938467004605cc7608e710056115c7e18ec11fa603f47e3854528aa05646828fc1036e1d044bc45459d8202547e98efb11b643f47e088670fc202dc05a82bf21ba06dca0889e882e711b404c870f1fa1026604e8023024e389401092450bbe519c2338797096619dc16d817301320d341b2409981da38941a782ff0132270449389ce81330bac8c8809882e7049c01185df013a008492284b30cee0b6c25e80ed2892133cb00836728ce119c3cb90bf26d605cc1b294290caa416c14e8baa82e70be485e86810f39049e0b98127027b506493e4127897a05cc011870324fa19b431086170b421e5c237876b0a9a4f4409392792b9657d4a668abb027a35320b9c023013a1e443c485630532170c25e85df0f2e16a435b817308ae11bca2493d10a8a35ea0b9c09d01de03b43d040bfa8ce05cc05f46aba90e155414146a78efe1adca66441797160f045bd415fa4f6105c0af46a38c122822348c6e5155d))) (q (ReplayFast.packedGroup 6 0x4c405741c59e5626da0abc045009200443188912828305040454011801e0714008960302ae1c0c38486f71b0a0e440574157aa0e004402081c500c224a42e085d71c0e2e24b0185f3170e07e40ab8b0d053715646fe8417220d07e6252923882af18ac34188e7116a410432c8b8a802300440e285c100820a1414d950704ce0afc0248045001e003400595d9211e2d9c0ab81f88537071438194551b0907e60ac839f01c507160248041057e254c1478630836b1884312829e83671844a3d40af8d2e02ba0c7c5a121e506160248d9e82af093c16c861d27ae1cdc3d283a102a7081c6744099823e02642b1412d8f1e3854096836082a318240464087ae5600cc8bb40438b1e166c3708f988067180c3ff4029806600a402180ef00af056411788cc808700cc01494b68067429450e91cd00664e14233845b27023d0c14d803302a6010c8528a1d239a021c02b938108ce4e147a18c97128609642be85550aa605449c28b5d1e8621fc12c81a9233a478c293415380723bea0a8d0a5143a473401993810052054a043ca1d239a00a48f080330a3a28748e690a5270a1c5a02bc0391d6500ce0198a1d08ce4732019c03300ae1a5450e91cd214a4e040148943270a10643f8858f0b2e054404394af06d61aa422596f923864eaa0a8c2590f723e0c388873f04220b9a043c0190a11010e50e8473239900ce50e91cd214a485402b8029143a47348528033220600641508157010e1cfc29685550aa6151c2bf81a9036a2012019ca1d239a119c4a190a5143a473402c86fb0e1a1c1c02b86950052106490a858f0b22165c0a880330aa608cc2aa81a91e4e349c4ff82e88067429450e91cd0832164490a8f152a3a250c700852d04b207e428d847d25ea156c019876f00864a743978ba280671cf48528a1d239a06141ec845b003e063c1f7803313c611420c2c01f0fb505462a6854f0a8e06a412c858905d1015e8528059214a054450e91cd0832164c4f787070d2a4e0401481850e7e021c8cf84dd00ae1b9c23389432ba629d20c2d0a5143a47340a884190b2e164c0148081030a0464088813f156e25ec10b4185a14a054450e91cd083216442c789ef0d2a250c0c28f270466096422d9586830b2424354852b135905468528695143a473401486a1270a054402e8087030a119c4a1825908b60daa0d4ca3507c6010a0a8ca1d239a42949c086a1270a48c40d486e302a106a650e91cd214a4e043509385246206a40a8c79308ce1ee426b90a5143a473435093850d2a00a44a186a900322afc2028a0b02a206ca0d4c4d70d421a5485280290f0e2c9c0d48943038a16aca578258838b429435087870e7e2c9a0d9c6cd1e1d06a639f89110232044402c8081027e27943c181b3035207140d646a98b56086226bd0a5143a47349c093850d621b8c4cb854d09ad1a8650e91cd214a4e049c287f08d2b28748e690a5270210642e484670d3119f6635943d185d17de57080e28bbf31646128b451392314a2d9c7630bbe28bc5468c53168a3f6462c401b82ce006a2d8cbbf17761a845d444f18f3234dc508811a89c7348c50a821689c31eac34a8faa894311cc6cf449b832e4bea24cc3291c9d12561a6894c845b08ec1164443a91a204424c440789423f8213bcfe104ee09e4a1b8e7287c330f4046422d8226030c11643878b7217da14dd0390542124a12cc21914e9083666484950d6e1ae4278404380864e04a17846708ea4c8434c908905d22ef20fdcefd06623c820f5c05d0935001e1068d9b0536404400385cb041a3c144cf87cc80770a040f54007841a1e6c003820d0f39001e106879b1fd61e846f98f05007640340fd885f0f86001c50187fd1ed5001e1068f051fd600ec3d08df3053640448058e7902fe0e1c80688f10b623a9c3cd8867000e4d641948d9b25861f5c0db8f6b1f6e1dac15f867d069e0f841c68258870f083414d90110e0a1e6a14dc6a9041b1f649d0820d0886101c14d8fc906660c84808943f1f6d0a6e106900d08861e847f5838719f2217c3e192c3057e101c3fe8f6b0b66402ca1b8e79193a3fdc27090110536238c4b081351a521db433c8c4089c31d9c6e882b302be3622221c26700b23a9a203cfeb070e4b0c95594551fb50e1e3d0900b070e3facaa684e12012110c3d083872a9a402c7f584e11ba240221c3c7a120160e1c80484e30f950e1e1c3938f1cf10e1e106900d0f42402c13c93a12022138c804845b200211cc106900d0b6657942038ecb140a06dc485420d8f42402c3d19009041a13843e3420d841a3f241998321065e40447db8fdb0b86267a106c705085e4dec7f58e790536238c0f18387041a3daa1c3c13519f2219c40f85bf00120afc8548421070d1fbe03385688f974e8480847a38f461f623e3d37b1fd51e8e3828fc91ba21e8c2218fea8f470a5c3e54443a4e64004807861126fe14bc6b1885d10d2110c04a95e51d951e863e387a30f411fb6381828e8f9b0ca47db47a18f421f1e3e38f048f431fb47e487a11fd6012419987cc8fdb1c1c3ecd01128aa0ce47ed47cda4d640423d1d37b0e1e3f243d189be8f8f1f1c936479d8f3a3c123e5c3211f6d1e8e38387030f451f1e0a287ed0e0e3f2233ec67d1cf11e8e7f587a18f3637a47e495a506420ccc1978fb720223f6c09a86b922463574502479d8e0a) (q (ReplayFast.packedGroup 6 0x28408f89cd043102860508553097a1554239847908c204dcb37811d0126565c08f827d273628d469a8954814311cc2a981370a8e1554a8383e3146a16cc77e40938126154c0ea8277158a075404987b904ee02841a486fb162e172437389c70aa211e42aa808d064a056415b4349910e024a14fc2791e1509de41481d58126271c328864d0aaa151c13b8059053e0a9451a8e6303a90a7e32880930aaa514213bc093097619442b1854708f2155432689c70c56016451a818b053e07541aa83fd0692515413b43fd97522efc9338bb886ab2cd45a7926716910d260c5834901661d5c53f926714f10d2686d814b0e8507560ea8b0c856f2e0c5bf429f907a177a0eacb8516f62e2c51989c8835f11b400340f78d1a001a049c46d000e0a7c049849d01ee192431f89d31bd903de04989c706922664306829f0c7e03dc0ea835529da0adc98c81af046a113410b435583aa271c1a480f713be0a7c326847905330f8c1a241d5869203dc4e389df053e18fc23c8299246e07541a242998126271c4cc860d053e12744e983fd05320d3c1aa8b7500ee06421fec60d04061edc17e4349893a024c205829f8126079e24e829e812712744e385c116d629d40f3845d012503de325849d138e367c328845d14ea3c4407b81e70c19051e5d1872f1469024e24e8093028e0a7e14f8f1114ea183423080f6853f12744d84147893a26c46cf85530aaa024c315834900b215546cf8553146a391c59940939b3e127405080931252154c08e858314e9024eb018093248a04dc55e8755053d024e3288693000e17cc0a3847901250e9620483fd21a90c1639587291ac22d7216fc7b311de5c9a16ec0212af2033493e80e92ae10a663db8e1a8503097402f8442841b053c58641e792520c12097cc8f1aee47ea06cc0610141034e011952e81331c142e186090bb6180c37886fd0e0623dc58b89ed01a6026400c8d610d6e04bc14080d9057e4e04133848903ce2d9c5ad41bd84ce24c2097c2670c12170c38285db0e061bc437e8b1701a6026430188f700320a144f686cb025e358435b851308da1ad40de829900320afc239846103c62a9c10680e314ea421a14cc6cb07ba006439c8d7a837b15542c083dd03fe0e9204cc6090b86176c37886fd162e034c16e88f70c06008cab58099053212cc22740d38c12170c2ed86f10dfa2c5c47b8603010a06f4069802302e655aa169d63f040f2d9c7e040d38bf2182437e86f111ee1c144f680d3098629d477040d38bb61bf437888f70e0a170c4f680d320ea05642f340d38e0a18242e185db0de21bf458b808511ee27b410382d301a60b7c236844081a711c406a846501a6056410642d38b161802103c0851ac21adc35a86fd0c0606f438185c30efe27048828523085219d42018207050a0e84adf82d28bf3176c37e86f111ee1c144f685552a0e179e61c81fa8bb7182432c8769010a176a2f1c45f08d6124a2d5c3770d9a4cd442888c710ae201c3d5874b29be279c38f8cae8b5306641e145a3843e3372285c50b21ed10beb0e8e7c880b16442d0861b19910c0617082a5813a00643878061060210bc15287b521e2277c003868f14410a96202870f00c20c04304809d146a0164152459b813a006437c8506885f1c3c0308301080a182404e80590aa6531451a8e72880b1c3c2ac8609013a0184180842f0e0a531473f8e731d021d045df4301ab96422415f84050602376a202c1b52b95051e2398767056611b40038461028e59246e8870716de102c33395e329fa10122cbd3850fd90e3e1c78aaa81e31cc439a80f083df3f7c0f78fd489131cfc24441eb9f0a55740f5458988fa4fb22bfc5b91ccd15f66a885d71cc907360e690be875f1c8c1d745638d162dba0e0c9e9066607022a8cc4123e5146e39084d48a1752b48a8450991da4b4417941f7894a24640fb8f608a0707dc48c43ff8fee1de41ff44f38ea2156a26ec9bb0a164e92215cea91daa13cc762423d933208f44ef409381262dac7f84093812616ec24e809d16de1a2c7688f9b09ba0234b28842b14b513769768867103e099c88040939fea027476a8f9f1d2e408c049860922c202342818e8087af0dec26e42fd87ae0bf227dc3392169126e1d9849a879b12743544341879a0d021ffc5210b45048624e8120876f16e41ff43ad876e0eb2226c20714c50036006844c845b08b402c403d807a13ea227c44f0b5113761128c0485fb0bf44a344d786ee178a26ac5210d11123e16589b888a308e45c641c19e1e3efc19189e880a7014c82081f30aa222ba0c4c8b1115e1fec8a2818903e207021e1d0f7078e4acc3ba4221879e08843198c5f0ef646aa063c0c7023d0b561e180b305a9085664782150bf110667648ed10dbe3b1a20bd16f07b51016462901a873f07e4961424f987e206a0fcc6231f99063e3e08162830b2fe41b48c2482d31354533415782d245aa091c4c3024504c68128ff51daa072c29a412394ea001a008c045002251541744011830a04c40208123050a0114008800f001a416c18a928d049e063a098c0410246011400882e305d2003409886211f4a179c0ac41318082048c1478285008a004417185ff015d048e02081570f16381c2f2800b008a00441718b7d244e003c09881f9091e4a343c2863d024507e602081570f16381c2f2800b244e) (ReplayFast.packedGroup 6 0x18cc13940b5a82611b4233800d01fa043c7e88fc31ce2091c7e080310b6e06dc11780cf07b60abc08d8ec10702219c076848f0fc23e3405a8f85012a3f1a087c46d097a12741cd83e303d60e8c08781171a6e0d7a1d1c3e308da42221cdc46d097a003424e80cf289203b41cd91a315610e6e84490bd282a53b493e8ae286bf572c0c88635139d0cb6049871a8607024c47a42ff801a0a3a15cc4b31e950abeb0a88e51c99099624e826484e712f424e96210cbe312a136c49d166a2ea4110c221185d09961e29206847318343879606841731a4292867e81733b5c05c41fb931203944bf41db82e63d0a0d6c42d02ea0e6c10b41a5813a1f3c0698020834709cc5e1416182e61fc209fc4bd15e504666df853b17ad0456b9a820a8223409419d8f0c81570ba45db40a78022290a048d12925fe45aa031c0930f6e166c8ab402780c60d7a006c46d004e045417180910a3a009c006811500461c5c04990bd097a468a048c059004e0034133811502220464011809d01fa0244501837d05fe12ccaee870d182a230c173409180b2020c0888119119a12f400680230e2e01649f880270102020c08a81110232372c3d980a70ab6115c04881ad13a2328a053c52d004e01640408083022a044408c81a3112e115c0554091801a070202bc09305c5009e233811d00b2099c08a80fd08ae009c02b8fe9012a258c2324057804e008c02c811d04ce015c0488b3b2041024608e802700ae024401b800d004616bc20a8867103e045402c80810966099c59d832b26361cec199833b1f7a3da484483a30a8a24d2048c00d00b2099c59d902480af044402c8083001a024405380571e0d029e11c80590222046409f84dd014e2842048c11100b2020c00680572c2d009e08a80271d8a003402c8083022a044408c842b1daa1a7c0e784ed09ce3b3c26e8ecc804f08e400680590102020c08a811102320584048802709e2274419641618046045402c80810966047413381a50862173c0b092af0902258a0d2c00d00b2099c08a802302c2284c95789631d8e3b4c199826d268a280c75c416181fa4b0c232400d8572016404181110232008c0d286ff0de61c1c9f88e17119a49f49d2857b001a076c6bd882d225a221458891ad03f500360d2857b274a0ae493e80590106044408c8e1700461c1c9f886f30dfe020408a809d0966113c4fd801d001a370c882828727f20994417888502c20abc75541a580b20694181847108fa020c0888119119a045415c846d0dea337c25e8239131a17dc07186a70a9e18dc362447d85723022238c0590572385c040934900b20c0c5b3808302220464466846700b2099c01186db1f863f3c2f88fc48607016404181110232233415c8e17034a08e4233808104ce0454011837d11be240c508864102ea2a9421980e30db906962368115034a55b418141a588e20ae493e80590106044408c88cd1c2e0454011847d06ce2d9c46f89031422003622b800d034a35ea23ec46708da045424e809d0db63b9485e84bd2c5111c624e8aed184a0ddc25e8f3a88cb3fcc2b58ec4840f0f7410342b98da2496415c445d96563bf215cc119022204542ac890505721dac8448a8d1e663bf2227c4b300b2020408881190862256425e859f00b20454282805d010606b42ad4207a35a081a226c0112719110e9cc96d9062910a6049828e881707bc5db440181260ba415243ef89be18bc05740d38e0a006406987ce86db0db454a836915210db61bb836d16410eae6cb87e486930534aab4345922e190a192cd7928cd0c4e00280b6860308a410f8a50856f024c18042b39ca60ca47414035806a275213bc5d71c0d073691381cd262e42fc26f41cd84fe489c8c9834f262e42fc173405f80be073211dc6e52325018e0318360842b182449b42119b2e12ba0dfc093070503fe07f81be841314b47e641d58456266a07bc1590ec63bea050c19706ee087c1df816506161d341fb87710ee6212424d4093814212842368b6f01ee024c04e81d50aaa2404304840b0ab218ac2a78df70bc2504c933899083ab028432880a10c9a11b40ea41eb8b622c4a0eac093014211cc23c83e3146a0df43db86090cf2099c2008fd51fc23b0c01b8b0b2cf6174c7b293b91fad04de1a7819081b314ccaa440a188e602841598767014311b40038461026e028453a81d5105211b424b80d90d560b9c1a68b0312e9036609b81d5012603642c985c105121cfc244972f05cd03660ea882901b21aac17340d983aa20a404981eb05121c3c3b680d883d704dc0508a7503aa20a423680190e7e08443b68d3518822c5c6ba870d0429075623980a1026e048c0508137105211b404980070bd2075413e92f5139e4c0c69b910303d60d120eac137014211b441480070bd2024c133820904fe273c74b81d51faa39cc7b28595291604d49ce88d4841304dc23680a11052001c2f4847d0126099c0ea8fe51faa3f8473985bb1c5221741d587bf1eca36d47eb84fb1c6e2c0a0eacb970ab2508a09bc46d08f2024c0ea864b026e047c04190d683ab001c78a811d0142047c10c921f0d7e024c041808103aa194c2e383e3146a273c521859483ab0284049811f04fa3c5408e8219243e1afca2281d52a1a185c10483ef1ea2021427d8ba31b2e3f92104c08304760824a268a11191e273c189841683ab))))) (q (q (q (ReplayFast.packedGroup 6 0x843cb878700fa11b4233800d019a55e4a33956d0a7203a407583d103c6012c6c586e511f9021e23684670b9a0084019807d097a003424e86e505b6467447a87170a3a07ec6ea80d30d0d019603e80d1006601f4236800d022a0194043800d00421b9416d87170dc64e92043c0210f1e1e1c25e800d0dca1b8c37b86f9010e2abc8ce8fcd1c0e1d12043c0210dca44ac37c86e308da01f4ab6800d27a21aec0198d612766081c01087970f0e153c5594065801a12f401980210d76010e3cb878f17921bd441786e50dc612a447a919d0169008600680d327a2519c087884b183e01f4b9a822f006612f404e854f00861e243c881732a4e559c6b586d500ca008417e82db06ca1c44ad492e680cb372c38c4043821e034c11784bd001a153c9e89467183e010c03280870e061c3c9738283028e56a408b40878086043c069800d0a9e01f4b9a846d2ada00cc04e80b90f26051c4a084691056182c16e80868173043c00680d327a2519c021807d2af203a442580330e1602e40088a4303c6103c85b82d28173010c38586fd001a034ca3380b906c2045a05cc00d01a64f44087822f097a010c3859467183e0194236807d2ada02fcb9a82bf08ce02e41b181bd165102e6087800d01a611b403e957901d25cd450d4043821e034c2a7807d08da04fc33980b92b52043c069822f001a4f44a33884b183e00cc0b096b50e4a10d470b82db0085058605c80d3021e153c03e846d2ada02fc85c82e68173043c06984bd001a519c03e81b7057e119c07e851701c6406c7678fef017239ea09fc10f01a600342a793d128ce212c60f807d2e6a00cc04e93a5027e1e4c0a38941105620cc14a84310e260b6c4ec8b9106c9051e08780d300fa11b4339413f821e034c00693a500fa55e407493d128ce212cb9a846d0f0a04fc0088a4303c61134ab48599087904fe08780d3001a1bfc38693a527a2519c60f807d12823d2c8ef811796ce27a2087c45701a611b4233815900fa0afc00680fd022e043c77f4117893a12f40198c390d4a481c56f410f9c9e3aa4786889b1e0502d63a28fcc806702d43b58457010a02d401986f50da21b4c2b88c8f016a15640ac849d097a00cc1b380ed0dea15c438386d10e7a01f415f846d08ce00342a695f50d4e038c72c8f3d1eae06cc7a440ed8d4a23ec56f40d381a201f2019c4bd00fa4c5c7d4849d013a043c3cb865d006603dc36080250be603b2019c0b5021e1e5c019807d08da003404e919d2a161dac6cb80d305c24fe44fe40ed8f661c6428e80ed01ca05d2087c07d262e00cc25e849d021e1b948ce811702e9043e03e9317016a1ecc25e87930e5a13ca019c0b5001a54bc01982fe817f146403e800d017d02d6087836708da04fc05a82df233902d6236813f1276043c1b3807d097a1ecc05a8715057214b209fc759074e043c2ac815906ce12f424e81db1bf61d946e286e315b22b3c680410f821e1564006849d027e0e9c0a38171013a30b43d68adf05b61b943b281610a3a2cd4a508adc82e312744534147914e1b0209fc07d08da1564087849d016a23ec0ac8adf08b9045e47d86c0821f12f42ac854d18aa30ac5a583f518c5034e0b88654816b0f4c7c4407d822e1274087807d06ce23ea03ec07d0c6202d42ac8117021e1274069851d027d034e05a8559022e043c24e80d3027f3cccaea40d3816a12f406980e280fb045c087846d08ce003424e80fd01ca147410282671f8639c403e8efb1a6e244a08bc4bd013a31a425980b5097a045c3d9813f0a5a37140a381db0f261cbc7a588d90ab205d60ac86a51df5051e25e8117027e14b425980b5013a15640ac81470d4a3bec46c842d1e9652ec6f793f90ed64fca0a3c117027e02d425e855902b2371429687b309661e4c51c872f028e3bf47a58d3f069223648138c190616300a09fc0b5097a1ecc006820501a6038c7e688d90dca230438a80332dfd034e3d9809d16e20d1c069803382e600ca08bc0b5097a045c2ac815917762bcc62a8b97029a046e3b58efc822f02d43d984bd001a0b6c372811702ea14b438881a50649045e08d800d05b61b9423680b500420d9c08787af097a12741b2855908de3ea41fd8857100e045c1668cbf02c20f6428e823913c60d0a08dc00d05b611b405a87b306ce043c3d784b3097a02741a7855908de3ea41fd8857100e045c65f83571dbd045e0ac80b5097a1cbc0a387591dfa0d2460c8b5906ba2bfa087c4bd18562b7405a8559022e043c5d48227016a1cf4236849d2d8a22c44568895229621f4a06811b074e051c1d883c9010a32fc6fd8b390d8e365c1ad8adf09f22cdc08c8b19249e0b24944411b816a1534a06849d044e045c08786e5016a12f40ac811b0ec21d9432e94c90be6058c1b38adf2aee2cd208dd41f0ec1045e04e8c2c821f503405a800d021e0b6c383855902b23402087cb67016a03b62ac86c0816b12f405a80ed021e045c61584b3185e08bc04e80cf185a18cc56e8367097a089c08d851d04e219c45b3411b801a1274b158118822f045c1bb80b4822f043c1de849d240e04fa087d481016903b605a9481146a12f47d480b5021e045c259811b01da132a08dc4bd013a169a08bc10f04ca12f405a849d146a12cc1b395d50a3a13fc3388de0821f12f4615809d185a043c24e8220821f02741368b3e81db) (q (ReplayFast.packedGroup 6 0x9f4040951d1e2a012c10c86bf01de2fcc97a836b0cda43cc3ed885b0285007e05e80830046015c025800d01d20aa400f8eed08820862011c05904ce02f40148083057e03f406484731d22008c76089c508b63f1a011c0c908e600a405e805904ce012c01183331daa12b481240f59e72405a011c02900463a44064805904ce02f404182bf01fa3b444e2845b2009032604182bf00b2099c847802900b2099c04182bf06663cb205ec0d1010500a604180d10052020c011805927e202f49c2800d124a14e406496b5094e565c96d850d2d6a24741088384819301641338083057e008c0068055ab4a015205ec00d009602f4a578218817b4e140148083057e0164133908f0106003402c80c92b2e008ca8e802927e2012cb6b83cd06d65be4225844916ce0ad4b9e81c5065a43ca014d3850106024c171804b001a00a484f82188053020c02c827d0046183415f80292b4a3fc405e8f6681070434041938501e9020e0b1810d2742020a07ac12101ea01641338093022628d41f190891d25058e0678121045a1b12090c00d000e04842a98218824350642a980f50ab2043437a91c91e661bb41088efc821b043423a800d02c6001c08681210aa615540d44163813a03d40498163217a2ef4117800d000e008c0ac8a8d0f1a494a0b1c0f500b209f400680070466086497a8203021a4afc00f858282270034003822f0aaa0482086c1630107003407a800700b202040418093004602740868f1508f6063c85e8bbd0226080c07480ef0242290c29e85530aaa26cc1d08b13075a42ba089c09d01ea024c85e8bbd001a3c5400380590102020c0118eed243608642258a43136642bc1ce8ba2821b01640418113021a033c34f416382c608b41734163804603d4049805904ce00340038411031e42f492984b9136a058c75092c2831f03d4049800d08f6001c02c827d097e3e146d292f51dda08620b1c81b11ae2074432867b22d20edc7c840f5801a001c0ca821901de03d402c8023001a02749f8921b02c61e5c3c48f431b2e417c0d24163832a086401183cd02c6249400696f901de486c01180f5032a02742f7818f270a069674c838482c7065410c800d079a5be40778cb52436008c0b1855a81eb0164041819500460034089810d0186001c9f88a110432237c0d280f5277224920d2c195001a001c10c84632b0d06562aa855302eb28d40b0c15902c103d6077800d231a138c07a4173a642315a0b8c5bf1f71051e5c38b7b2412481a07dceb505a23d6a046c027013a0234304935b2cc201e488181470f6e4fac258894926d203ec919852d0a4e0a0c11a81ac82c31bb41f18efc828f12ec0a34151813a00640da8d92828f02740a88078827f009c892413b8abe0476013869a822f0fac2694115a5ea048a081c6090147009ca6d4079804e1a62030c49d004e35a201bc769010a1d3c3ad88471c85009e013809300c206bc24e964927d5009e328847900f2009c049864d0c62091a013c473004e028c33c809300260c0c01b4079804e11cc081809304ce028c33c8013006f3b047e1803700f1040e32681af022a28d404e862b0a8e04740818116823b292c5338a7f14f2087c9334117946a0f8c7614115804e06bc24e80a30c9a147404e862b08c2495c2da89df13220f3c2f084091a9246cc42b8851189629ec3f5883101be02cc47c841905a9040e51a810306aa02cc1fe40278c121a2c31e805908e61e3c304868b0c7e027400c8093011628a4283813b0c62009a051c0a30c120452051c0590146024c23996b50115045605180930a29028e051811500b2182425a84b113a620ea08ac1150c1210a208ac669022a028c049863d0c3228a40e28823022d04560498115291a045e239808a822b028c049825f01ea4bd4287842710460d842589249231a0c3c21c40a380c2045c92480a301261ab2051c117022a4b6c05184610b39045e08b97190229045e02c80930ca2081208ac09300c20a1a051c0610a22024c9f540799f8a3f3c6268fc280b71274147877d1e21015602a8367022a3fc47f385d3000e3a3c47a85fb1192233c3df87d500b639d414780511b6a00bc5c484a300f1016e02a83311dfe0d9c492805b260601541b38ff11d1e3f9c2e988f50bf6234440f83311dfe34dc7628cb70e763fcc08e913880ab3fc47f385d3000e3f0c04990e51fe619ec2fa88c90f7e436405180fd190639d402c805504ce045c77f40a39fe2024c8728fe70ba6001c7f9867b0bea232486c87bf022a028c77f80551cea2bd48b18707097101560498ff30cf6174c02c8a0304ce3d9c54e80552866092c15f8e6d155a3fa2051cff1012643947f385d3000e3fcc33d85f511921efc08a80a300b2099c08bca871a6e3b12051c0071fe2024c7f9867b1fce39d453e84c9194a382c15f8fe901461b3a08ac69901263f0c00981590dda3bfa087c31919e62d92075c7051c0d034e5e087f0819b16f42bf40bf94360b8c1548cd481730034156811f0106027412c82330e8e1ee42a985550a8e541c5fd866f1a4d02d6025800d013a0964ab540878a9e30a203ec19703f901965d38efc80970034003404381a20082019c1c3038e065488e4021823e0036010800d0df21bdc37186e5097a06aa006c0210f2e1e3c0068033095227da019c0330096003401080870d6612f4021404b80ca) (ReplayFast.packedGroup 6 0x201c62a8021015a537a026c00d003e047c077801f001a4f8402687ad010a57e40218add166a3ea405683670aea2b7c0c4408580860d9c0268085287a03448d140858086034406180ef0126003404284470e4e15347af408580860d9c026913510ae22d40428a9725962d12042c0ad111a32ac578404d815a30ac3d7801f0a022d2c61581c915e5010e0268b6702c6007c00680b9118245b404280430a0233a446086e507c60f643d98211061e3cc454d866d1ac10216014818f02ea021402680c7001a02ec07786e50f66064c38996ff0da613441d54193810a02e4303860307560e0c16f418f96ce01320bac19300a5058e02680c7017702ec025404d809a003400f811f0172011c147404d804211e40108163009a010c00f800d2a3e3ac40e883ef0ed6091a0b1c1a1017318c405c8043003e08140b1870328aa137a05cc0b9031e010c00f800d265228d205cc18f013a05d4021801f040a14740639053017227c4319867c8327010c51a418f82c60274021801f040a133c0ba8703197e1cbc50b41758086007c1028163013a0e0c5684163801a007c08f88f51552031c47a8b8711ea02745c48163161a02b4021801f040a14740c781751701063e47a804302c6588a0bac7ad237a537a0b1c00d1341050e0718208819f18c43af40c7801a007c08f800d0466010c00f80ad08f2154c0678547018e11da090c703188d01f61f3807c82271c0c3838286821b007c1504103803e4c0a07ec1ef0c8503b600980bc81d308ec59240df8cf602f206bc02f02020c4c58340c98f6e009c9f5917723a61a42046c08d066a1ed43a88847013a006423782691c8502362a9808d066a18242ac87b5013a009c23784750a9a43c400392a9039a08541b385e1087616d41fa8df68167261c715833b229102362378079013a00643048059011a19ac0f68452811b02742ac941b0c12016423a922701161c3c04e85592836182402c8475244e022c38283970113585c0c34061893a001c25d80610112004c003804b16f6299c615808715ba01cc2ac8c2f0f5212c4611913b219e22cc2bb4061809602242988a6700262dec0038add00e6023489d8060811b022456e8b351856012c533801316f61f9c3fd940d06f10226009804b016602341b380d7031602245c38a7b15e62d2c03980c9219e21541df83f281af02341b380b30026001c0258089170e29ec57980730962312c06f907f0ab231aa064d13b000e12c4625408d8166001c02595b90166004c0468089170e2bcc1bd91d08167004c31888fa813729fc04d80070f6e009c04e80b321e22642059c22900262e2c12d83fb10ae1fac42987fb15ee01cc2aa8b4f18b2052c6e4892d0192041428e816518c202cc6008bbf0a8e35541fc409b893a004c5c584b1189e037c4548af6812b035461c40898976001a043c22315b901862588c228027040c00980890c121edc794867904ce009c0308d692cc21274074836706fa23ec79d8bfd15e631ac3668165029a59943d583c1075e2fd439085ab183214740718c63169656c404d8cf280c3018408180890026504c043809d1202481c62a8c6b0d9a13842a78c62810f040c044817480a705643768efc8027022430487b71e5202742f08c2b013a299c11586090f6e3ca46118c2f24ea22cc867913b00d2004c456914b25120a4406e866305ea091442287a903aa014c59a800708de02545d4941305964cec04340958c12009c14682e50a9e0df41d383d118522fbc97e8c0a80a70274533822b0026198c06e8c2f13b606dc4ab90412626014c4018095115a22bc45980b1229645148679289227618542848c390325022630487b71e5202742ac854d01fa309461485e118562cd40cc808906ce0df40768bef01ae2b72044c013013a299c06e8559166a1fcc5d48113011103f604e85590c121edc79480fd169616d447d920706ce1fcc08940fd813a153430487b71e52009c07e8df7093a10ec64b89f906ce0fd207ec09d0a9a004c086812101ba03f2090ca7b1ef6296a07ec54d01fa04340898121240e2eea090c1990111044e2ac8f32821b03f433c8a010c12009c3f98cc506ce14741fa831081fb318c47d8f7b06ce1fcc5dc40138cf202f401389490c1201e424e84bb00262f8a074c08d2e81004e05e80271292004c58d8bd5077e481a009c0bd004e25245ea801311f503262909184817b2bd405c8083185a0ddc2aa80f6817302e457a83771859020e1b380830173315c1058af4810730b457a80b906ce02f40648b4d18ae0fd463280830a9231b2064cc570aae0f4457a8c6d185a306c39186cd2cc902f62aa8b4d017230b41b38c5707c60fd42a48c6481732bd461680b9169a032405e8c6c81930d9c62b8557041502f61128c570d9a0f049968c690a96155c63284e118d902e605c83bf185902e662b814f036e3662021c01f0085020e5a6808318ca06641e18c568107151c39e8b6318d24cb462b4081933a11641404057804e59fc3c04029801a007c994402382ca1b6425b86af06950086010801f810602f4011809300ae003400f95c9097e02a401480bd0096003485582188053020c05e8023001a0164049801f2b9209f4acb84a725ea111c44f855a803f116c04180bd0046024cab685390096007cacb91e30171007e02c8083017a008c049956d003e284429c800d28aa))) (q (ReplayFast.packedGroup 6 0x15640ac95810ade1cb439787530e3a1ec40b68efd028606041b3870702d20e241fb92810612215c45a85a30da606b42ac8b5516463b9c70f414382b23bf40c0838902d2050caa28acc83032b5c0a48b2c82870c241919105028505de6198b5902b20d4457f416d87520efc596416989364bf45ab40e58ab20394292920707520efc54940e58ab2575407283a9077e0ddc549415580b2061a0a9c37d0f290486382812080c719a4031413381260b1a097c09305c903163c280c4825b009c13040878452021a040c5910101044e013969481e7009c87840d9803214da062c791025902062d0823480ff1bf4119405d8ab204f415d830d1f1d016e4798f9e80ab006402a85c7004e024c2118e110aaa1ad461c875f00a62d9c0a980d88087131c021405581260154376875f02b2270a02ac555003100de0498055006e02ba02ac767004e015404c8e172c01015604996d700321ee44428e10806f00dc02a83190d7a562404993570031015601b912b0126003c09a805d00aa0844147807f013250bc040405580ba005c01b82630b1e5a7c12e912b0bda0a04013809304220814151919d1f9a031402a805b0e8a06a42be40c5812605da040c5a5030901762398081057e0172040c21101260204102405d842200dc02e919d01260a1202ec1350126084401b912b004e0174142960115961dda02ec09300b902060498211050901761458e6105822aa47e6816d1df500de00c80931206024c2e086e50f724d5c47b86b9006e1b5202ac055060d016e24e8c07036500ee25294c12d19006601d8027037e59bc00c8ad1197a3104091805b035e12742e080c5041e1e7cb3496cf0126096423c805d0a9e35d48d7821102f9017601d8027037e006455e861d035e0a6410f405b837e00ec0138019157a048c62085c108da08d200cc01901020174081803b004e06fc02d85c72a1a12ac417942d012611b423c8007043e3d6416194e303020962040c03b037e009c02d85c72a1a12ac41780931101016e0d780810126009c230805a8103024c04040c5804e196ca8690cc8033009c091803b037e024c23680190cb6171c7a18b9280af17ac0ba40559046015a01dc0270076016432b8055041606ba02ac027012609dc3c5403b88da00ec062811301261c0c48e859704ce0afc02a40c5804e048c049812f002202bc6c2813505b2055407987330266075c06281ab042d04be04984de8103088426f403b88da001c0f380270102170401d816908e6099c15f8093017a423c09784a511b252ec49841e7804e001c12c8473010205a404c8267057e024caec908f0306479c2b241698b82009c04985d700b211b40038e070415020604081af004e079a040c093051e024c04094d504b6099c38b82bf02d2383c49840818126096c13382bf16ce423a02bc057010107b633a955882d3024c14382571b121adc0f6412f82d20a0c2e08027012624a42eb84cf02465cf4107812e85071b942e080930c06354c14681c5050610ca146c099004e048c0498e25161d0a0e87c864529f1015e33a80f900ad029eb2980a684e709cc7854281862a0c5c00b9388803b004465c801d081d0986387826084fb2bdc5c5807302c50986384860914124dec04585e50d3619ac722826084e71e3400342719872014a136cadf0fd23bf2132d3cf1e49097ead28ff2811302cc929856905cd003600680888137003404d4057801a015a12dc00d07c109660068b78822b003408a405b801a016a125c00d0601006600c8404848f00341d2412f801a0064097424580320c1211ec00d091103c600c80f08477003411e4239801a0e5a0b4c00d02d1048e0068122846b00642e8423380321092117c00d0839027e006809e845b003433b4187801a061a113c00d184105be006816e844300345f4421f801a17a20c5c00d0315086e0068afa814b00340524219801a1fd210ac00d20c90846006873e81e70064079420b801a3c42104c00d07bd081e006899883fb003451741fb801a10220f6c0191c7507ae00694c483b700642ee41d5803207b20e8c0191ba9073600c8c8e8393003452b41c7801a440a0dec00d10dd06d600c8cf68367003453a41ad8032287a047c00d011d06ae00c8a188353003426141a5801a291a0d0c00d14b106560068a5c83270034520418f801a29a20c4c00d14ed05d60068a6682c7003453f412b801a294a08fc00d147d03be0068a5a81a3003452f40c7801a2932061c00d14d502ee0068a728173003451d40b5801a291204ec00d14c102160068a488107003451b404d801a293a025c00d1479010e0068a6c805300345384021801a29ba00cc019001b010c04e800c803f42bc5de400d8106010c1b3801f001a00840148555009630bc57b8b4f17d6215c403854718b2319c0cc90a12571012e0108547016a01340428b3516922c4caef804a816b04ac0104085809a010c0148a3500420d9c006808501721d1c05a40b995ba2bc4aef9266816b28d410d80b5252a309205ac21b23ee0ff4613854318510216026802900860d9c31984db0d922ea2026c01f23fe0082025c633078a499a014c5530043010c1b3804b013a0134aa195d7044a576c42b88b50042127c025809d2bae550c9658c4480430274025804d004202d4a7b40218086012c02680291766027490983672bae550c11295db10ae) (q (ReplayFast.packedGroup 6 0x1c0c7e8901d030616fca2540158a8a3dc2009c5d500564c6c7f94011a6f6275a006c07900260234302800d0d460184045868f000e081c04d87050cd617cc013840100be005404490511a6207d41718011278602a452183d121a606d200ac0130116001c10386650cd602cc00b80150016001c045800d004e414469881f52ae2057202fc00d08021c14009910d012218e402f834c8137004c045868f000e081c332866b001a009c703823b17da262c048406180c2029204ac17d1c0e2aa2046c7b701e5022e3dd80f30116028c387809c811712ec2a3801300b2023400385550aa602c4051808b0336025404d8a97023e2bac56e8af715e2436c285810108fe3a6a04dc5470aaa154c04d8175185e309c59a8c2900e6146a04dc547002601642aa8553004e0dec7e687050136086c5a78b471d463a943d587411195026e00991f704fa026c6308c670ee21352046c5550aa6004c2a3808d01632dec5548b0d17022e2c2d48b84811b12ec3dd808d023902565768c25031a0dec6288aed184a2d140c48c4502ce456c1f281b8811b1474051801300b215543328155011a4dec37689f2811b12ec2aa800d0026009c8558015084205043829616811712ec3dd85810402151c0068027160a26948ca9685001600548f090aa80c7036c084400d80260164237808b066a1c3c0af806300260cd491380170016022c38291e1273a0032031c06301160cd404681e507c60f7416b801306fe18142cd95150abd018e058800701160cd40468013016a018c10382a5012a245a05ac7b704d2022c19a82b7027e4f22058c7bb0b0207fc04583350026009c08982a5056e0474b2981512afe22243e940a58f6e0472045c08b08de0cd409689d6811711bc3db917f08de0294023808a814b1edc009813f019218148c980e90dca1c5435c813a813b155400980ce8123004c6d0407980c201e2042d5ed010a03ec77889f51db102161178f0a8107078411c407b828a3f340fc817f00a7014c7e1406f977a2ed425180ee80a7014c73840358b7200d2029d38104b501362d6824f0485012e07591432c0e13b44c3404380061564010c159139d000e001876b0ab2014a001c5530042012c2ac824700f6053405286d10da6000c2af8125039a19743b586c70e7a010c1df83c90766575c0268573116222b43fd889d112a21f445183790e9213e427b84c500de2f745e98bd117ae024442c8437083621ac68c8bdb07fe2f62037c0dd07d615cc45990cf115a452c47682f3020e042414880ad016206eca2f84cd1ef205e45de812f01ed013639e86c70ab201ec001865d0da61b440e681250abe0294025802100860efc6154043848e05349098043167a2c745f38b6107520ddc3d78dc9262a587c0f4806f1e45010e0a68573116222b4459889510fa433c27c8029166e2cfc58c8119249e4ac46fc89788043012c05286d10da6000c2af8125039a197403d85590d8e00840429213009a00a61bb88fa8043091c0a683bf005202ecaeb816f032a063c3d6857328de039c45888ad013a121444a887d083613dc24184c5086e21ac68c80430041012e05286d10da6000c2af8125039a197403d85590d8e1cf402581fd010602e40c981a50766039c2a99543016a07ec2b987ad23f222b4449914b10fa4a2416484828097154c05286d10da6000c2af8125039a19742ac954300962a845518a8f153208ac2b987ad05de321c3ee80dd090a44fc015919b0b5a47e2025c3bf0da21b4c001855f15ce08741d983c9077e1b4436980030abe0734aa181250ed6012a060d2b7171102962a980a507660f241df855903161b4436980030abe04940e6876b2bae03040258ae6818302941df807b0a4a30aa025cae500962b044a58ad30f5a05a2052c51d0ab2056436886d30006157c09281cd0ed601ec0528553242603040618a95127e020c5508a8f077a055c07240c38a4a2d2a060caa30a4a2d82052c55f04ce54d413387971f32183409b837e80071b4c3a887b30f261b8c417890f10fe1dac03d8559000603041d483bf02e62cbc58f83690185000e3a887b30f261b8c370882f121e21fc3b5807b0da21b4c2ac800302e630340528c0e81873f3428f8553166102960ac86c115be0c7c1b68f1b0766148456940038da61d443d9879303a21b8c487887f0ed601ec368855917460eec14886270562123400183c906da1b02001cb1317320fa40d08227173a2eb45d780dd02d606640018117114a4b9203dc14300f61ecc487887f0ab230940ac83710eb901ee36886d3024a157c62b8bdf039a19742ac873d0186031c2a98fa92c1a315490380a500f61eb4a038f9723e2451c618912910b216b489f8611193a497431d40c78ab22d12061c6d10da6157c62b812517be07342ac83a70186031c4b58b3916a208a40b687af077a128c0b4855316b105a6404857681870e9c36886d3024a157c62b8bdf039a15641df83c90fd227840618c310946154c0b48c5482e721fc3c983ed055607420b4c8091f2d050e3978559028605b43f441438ab21d4c6cc85590aa6050c422884f0e5e1d4c352920b02d1050e3a985590286154c0bb41438e5a1cbc3a9871d0ab205640b4816d02863bf40fe818107120c8c0b9904f094a315c0ea89d282e71564397875302d205b40a1874f0f221c14b35817282d305641364143893a) (ReplayFast.packedGroup 6 0x182a00fc01f02b1011630692c307721f247b3401f8aaa078c0f08045003e024c0f080aa803f007c0f180510d6e4dba028c0930e0e156437a81e105d243e428b887927420804028830d03dd007e0f087070e0a024c02d8059008a007c0f182e91576036200fc1e100b6011402c85590e0e1c1404981e305d2007c55d95fb0795007e00682e9003d016e006813d0ab2391467f81e10e0e1c14049836706fa21e40f181d9039e2384028805b093a06cc07c82bd02660b945de830d15762a2202dc1e31b6e15640a2800700b6119c0f7405183c201444b6405b801a0ed456d898f11f6149421f8bf080a31c0467f82910126078c174805d00a221e431a839905f621fa028c1e3052233fc04982e900ba01442ac80450e0e15749bf9413081501462e5829720e901160498044800b0cec002404984b601247e7833320450126006878b051e2e2403c8473008319ec0004021804201042ac908905d22efa020c9cf1b0a00043a08015026a3b540008e4502b638640248ff5026214d42b48986800b0104811800509be014402d8b150395016e006809300023fd45c485350cf63b54237800680a3137c4e782e7000a01447fa4041800a3fd417389cf09be0104028c26700a25692020c4df0e1e137c04989cf05ce00147fa8f0f203e585c02d8e8102fe01049ac8a130bfa1254718405bac2e3fd42b68f7319f221743df805b001a133c488810e80b7407c7ff8a2707aa4062020c0052c2e407c26f82e71d2e3fd4787806902fe389c9618863016622843f789231ffe14a480c400580824e0426f809300c2119c003800508ea3b52028c093057e17f41c68416800b137c0498e91139e0b9c7408f0f0202001413380b3069a0a041c0838d00b500161688cb70ff2529c40e800502921f5403a404180f2003426f80930002037c8114031801a06a2017c00d04b100b60068122805700ac017802d28aa0b82017c083005d00b6017822f0e0600b2017c02b001100b60138d848057541c00c40278442024c69b8008802b13ec2ca8013864e3efa004c01306720024a2a8ec28013004c022832b0d8e00042dc80150012159c29f8fbb00da056437481b7000e242c22a8fb480130054009804506560ccc4a9800904ce18349ff853e8013004c00083390a6a002200ac00d0026011419986c70e1e02bc09a8e710916099c267928d03d5004e0008013002a009c0988e81005609d43878fd28057009c29a8ff4804f3a049bd9023003b1ba403c40158e0e4e8400687030f160a3c5c48001002a001c2b0842e802b0004381878b002a14d473a401580021c0c3c580450a6a000465b88190f86206c46b881710d216e400a8fe90c221bac7c0863b036e14bc39e9346802b1c0c7f88fc321b232747f393b1090e10b47b38879009e093419f8fb08027011447f80010b72392c76a870309b2090c40e8865274223947624009a8aa3f52000c013204a002473f802b00021c0c02c87070459004e0048e7f0056010495e82368003002473f901d002a3fcc000810d1ff9000680e80151fe600ac07a901d09fa002473f80151fe64e0481081df00562c540098000802b002473f802b00b24e3c13390170c5a004e018823d2111002601580151fa200247b880130642159c7de400980d2002400a8fd1005e5894810802b003a3ff42e98333263640949d08ff2803b009c80e806900120054147802d1da65894015806710465234b5a86e523d60be400e8b6929b2085496d852b220d009e0348009002a0a3c7e881df005e4084015851d04de09ec4408f711ffa019c411948d2dae1b9400e4015805a3b4c00481df005e01a4b129021002a009c88f88910f920dbc40b881d1ffa3dc42c388690fbe035c0038455200e1624b5a4027802a119c0139025005600b484490bd001240847698bcf03463dc42a28236804f009c00ac02d0012077c034962520423fcc12f8d63211242f442f87c3193a3ff400a902500263dc4028805f0dde523202fc39505f2243a028c00900d25894016825f21120afc20b4013805a3b4c00480692c4a004c81040159fe6358c42f87c3005a0024034962504be42f48449021005608dc4908014808b5154844402d801201a4b12802b08ea00c412f4027a74200aa004c0091fa200b42f98069005609d4197802704be3f8c19083331ffa0afc7de9025024221e435c85c32d6a0d6406281cd0fc500260158705204a002411b803121120afc4f18416801300340168ff31ac6219c40f87051ea640944da800904ce08dc7b8888f072500c60f08045057e06f404795ca805b4dec015c02b005a408402f8f0c805b3c3402880310be6589404580311fe63c340158e7f2b4a0afc27a86b9012200b40948209036e05c4046402d9e1a00c473f802d01163fcca2f8f708123022c01580311cfe3b4c4f180131ade3dc2046c7072039022e786833b204a0cdc7f184f501131dac5e6407988ce001a030cf0d0056017e3828050806300c49c281108063016413380310221014619d902480633c347f9803125860cdc27a8fe30d720afc108809f13c60c6a018cf0d1fe613bc80e870700573c341988fd0804f40847f98027204a00ac80e870f06663f42015cff30062009c81285bb0826219c3eb885d0f7e0144a25841b02fe1ef47868fd104be08dc19c81351fc6448c85e89270a8a2002013c0510e0a)))) (q (q (ReplayFast.packedGroup 6 0x576c1d38857100e2c342a6841f1709009e2a98b8680232f540138ac3002203442528028804f009c58d8bdf17c603441148035001e151c5f040358036154c5f14011802203b45b9401184ce0042017cd8f001246a2015cf1f22560162008c0d100222f8c2a98be5006208a40158b1b0a8e2f840078bde80570044013c55517c50046055803116e60dd401880d1094a23ea007d0f710ae213440383c70e42138480984eb25c100360068267005e154c013802b0046024c9bd808b08ce001c00d8ba90aaa151c5898bb908ee00d4285400d805e009c011800f2702048400880910152119c003965f001a116c7f6402f804e008c04780788057003c9c080270022311a013c011001e4dec9c080270e0a0a1404a4027a6f6273c017802b004e1be4385809300760df4340800f07ba035405f8555014900ee00885c5015250ec1c8402fa6f60b9a015c0270df200ac008937b00860f4c1738043005e0df40548764805f154c22180e280574dec26080118e1e0042013d37b09bd003e9bd808d13ae4dec04684df001e4b6cb5a85c500ce023420181c521f21ae40e695a901e21f8a007c467000e17140468067001e4dec38181c12352009c23a802308e60b8c873808e804f1c0c2f2838d0882018c02e863c801f179400780270d3a01fc24980070b8a019c04c8023222a0032013c0271c1e17140338255001e4e049bd8023011a171462d80670132001c017965f08ea116c1018b010135009e0078023004e011c015803a808f171496681ec805717140338099008e026a013c5c500ce003c04c85e50d3a01fc4ba8027008e0b8a013d37b011a4e04011802a801f008c0078027264e00ee0068006804f4e049bd808d0b8a019c00780271c4a17940118647005700341b98ab8804f0704011835306b24d5c14e95e6801f0234712937b03824e042e28067001e054c1a9800726ae11cc02d85e31c3a0204879400f811a38949bd81c10bca001c149805b08e647843dc8047001e0c7200cc0cd0485002611080190af600ac013806f0f16002423a80848033006401582210076009c05980070f16018201dc22108de0022015c221005500c601895f900f500c6034805700d200c402185591f5201ec01d8b350ae606641d388af228a2b7c0e1403ba92200c60ba803b00f6017c03480311f5215d445990cf16f6014c5a08c3700aa2ba2029c053185200c459a807b00be01a40188fa90aea22bc8a2806b06822bb2035c07b00be01a40188fa90aea05d401d88b3219e2dec56e805580e607dc28180b0807701a402b403180d2015c0db805300f6017c5bd802302ea02ac4ed8087175202d4614968d0e4222b4459913f108a433c5ea8055000e00c433a80f900d600ec016923b0522302cb1f838a80d705d40558821021500ee0f9819f033a00ec03887c480a72dec03580530a9e2cd2029c17500d2015c03481fb00f6017c2bc88b3219e04240f98c25036e017c61c805280f701a4615406b904205d2034c0690aaa2cd2034c0ab0aa6006c3d38175010e151c6148c250e420664222406586523a1a031c2450c4a076c68f405992fa019202ac06b00c5014e0a791c48083008c020809c8047014c011805480a70004011801b0c6602aa011c5590dda15640ac80231df6014c197811a80a7137c011c559057e024ca0c800100460b9c16782c528223bda011d4190126046c1d382ce80372bdc00d8377185d006e034801b177e24340b0401b816a31ac05c80ab02c630bc0298be50036008c1be8c0102ca269c427822307ca037426680b500f631aa029c01b00460df46008165185e02d46358163015615545a786850142313c96b8c1c803709f45c58c2f016a31ac0b180ab0036127405d83d6803702d463587b902c602ac61789a710ae201c00d851d20c22d3c61c84d703e24c22011c163015630bc4d3884f07ca006c11180b518d6008c738817f02f6014c02c8069169e0f8c3428c4f25ae2f9406e84cd00f706642a38c6680d302d42aa8c6a80b302d44c98c6a80a7058c0558c2f134e215c05a8c6b183a58fc03e80b8804701540b180ab185e269c05a8c6b004658fc05d806900a6103402c826710ae1fac42987fb1df6041411e80ad1db5008e10880b518d6008c77d85d9020608c40d388048047006c28e807b18b1006e00d80b518d602ac61787af0176372200dcc2f0156006c3308163134e213c8a588ed10a6210498a87af07d601cc1118a07017a0094b0f85ad0baa184c06580230b1902f60b180ab134e215c40388530ff602d46358101017a0e9ca3480b8817b02d4635855504e1006e6178be5003609f205dcc59029602e200dc0ab0f5e006c600816517ea053462c401b81565404630801b18b102e62aa8b4e805b47ac01640b5985e058c05584a511f630bc1bb8af680fb201c0cb80ff00f9006e0a683770a42006a042c0b300de00040138007015a027c0e9867b1fe20cccad283310642021420340b3804e0a3a037c0190aa60152013c0930002001c055867b004e1c1c929402f82fa00ba006c00d00dd02c600680c080af003402b40ab801a02f2054c00d01a50296006811481470034125409f801a2e2204ec00d1779026e0068126812300346d9408f801a087a046c00d158d01d6006839280cf00342eb4061801a082a02fc00d131d017600693f880b700340d94051801a) (q (ReplayFast.packedGroup 5 0xfc4e78009006a012c0214021801e006e00b80290126002c175802d04ce09fc00d80090056020c010802f22560e3c021402f86fa00a2015c135273a2fda00dcf53004600d401e897d0922090c7398efd102e207419d90d910ca3dfc713804f049224cc19e802b00a9005e0168035002e2ccc19c81ca802f003c01480930046002c016803504ce53fc144912b04a2005c00480a70106008407e40178056014a005c02d006a00a401780170016006c38289cf0012012c007401b805e00a401680170016006a00bc02f005200b400b87051d7a010e011803500860ce47fa89872585010e01180350689005e0178029005a005c09a801f1bbe015c0214017804600bc014802d006a00f44e780451796005c0944057806a39a40074043806a398c007402f8052024c016803504ce00bc00582890e0a010c09a939d0002008476185351fa9010e01a82890e0a273a005c923069e30d401b8059026a4af40058264806f010c211402f84ce00a4049802d006e04d400f802f273a008202ac0230e06014e9618490806f008c133802d258600bc19b8efe805f008c3214029805a00bc014802d006a15641478d850d722f22014c02d005200be02e8d84805300b401a828f005e099c0ac802300520e7c02b402f8a3a1c0c017402d805a078c0168009006e18bca0c866e805b00b4011805300b61c1402a86b9006a00f4380805f2b1234fc4958cf3002e246c0d88b770c1a01143e883d10419017e1a7801a805b014c02d870500aa1ae401a828915f235bc1c68705006a0a240948017069e248c01186b90e02243c4b48d9d03ba1f4437685550059016e029805b00bb00d4007878b159601462e1805080b7014c3b586b9006a2f2414740579dfe0cc47e1405580a61c1c0298703006a0a3c3c5800e80a7137c0118035097238ac00295a5053e099c01a80051c56452401fc88f00e900d6110803f006a064201fc6d7007e4e14029403f807e00d477f83371fa9014e36b8035139d011e2a09022806b08f401a4003800628c201ac035270a00d423a803508e6003458a800124a60014754838708ce09ca01fc023162a569201ac035047a008c58a84e48077187c19083311df100d61088b15001e00d4ac4837d042200d4ac481c7007600fc10c81ab153e5cf201dc211006a370ca0e83810ed608f40378aa524e20f8c00081b700763e347918ec080770cc477b8f231d5100d611e8b15004618a2014c32f234d009e1f994050145006e306800f805215540148aa9004e006c0188b0d044a2e0400782ec8053009c0148b87013e04ac25281468053018414d4027955215640188377013e154c0e48043004e) (ReplayFast.packedGroup 4 0x21940028e290c9d000e23a8003003e001c002803500d9001e0498003003e0014000801d012d000e0018093008201e2001c00308be0b5c23585f30126001c19482730155001e0118267000a00d400380191ca23a1400980390099001e00280011f163ed436180068007008401a85f30512024c171800304a60be4228400380520ca401a80090042000c2f982890be6008c01a8d890fa100a601a80051cde008c01a85f3000a1bbc4488fb28037569400d400980121c1c010c00505cd006e00280350565006600280351cb5004e002803500ca3952005c0050672004a002c0050016003400d801900b9006e005800d00920014005800d0033017c1bf4005800a002c010800b000a159c4e74005801600640448475000900662b3800a800b002c0068035051e0a241a7809304ce008c8528019102e438c014841700360e0400240298016003401a828f05120d3c04980bf05c6416c15382f71ade0c542c9813907e201dc1ee40058002001477b8d651d5100862e5803680370e34109401781ba038405b400b806a00b40118029002e007c382800b04ce18345999153066e1f42005c00f005a002c0148093002e1c1401a94ff2256007c8348035007a008c121881d10ca006c19b8f0b1c9e38a477f401b804613a43214017805200b400b801b0042))) (q (ReplayFast.packedGroup 3 0x25c01a806d000205141b3802303c60e9c01383dd10ae1cf42a988070b0a18ec7d4860f004a00cc95a400f801600843828005006a004c29f82790931002e0078003806a000c1478267001a001c01195a4800f00147d883211f85000e0118267000a000c003800b001a1c1468b400b800a3c747f0801f0015001e00c8267000e007c01180052b4a457200cc003002700141738705225d001ea2a8006801300140234007801a000c002912e8007000c0028007003e0052003c003000a0642001c0350046099c0028003000e007c4d7801f0046001488f881d10ca38a48ae40078006008c133801b004600d401e9447103a) (q (ReplayFast.packedGroup 2 0x4002803a8003000c0008023001e007c002803503d601b2000c00f003e000400280148003003c00080d502b100061718291001e007c0028097001608fc01a806d04f20024006915d0482104c43088d710ce1f8413583a706ce008c001803100020f4415180270022213c00b82f08003000c018801f000a) (ReplayFast.packedGroup 1 0x1bc0008003000a00d4003878b1c0e02bc2f28050800f008c00480012b4a001a004c001001200349d080488013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36306 : (runProg 6 (evenMask 217) (s36306,get4 s36306 0) p36306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h26 h36 h76 h82 h88 h90 h96 h100 h102 h106 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R (R Z7539 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R Z4578 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5616 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2678 124),Z6564,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z173,Z3684,Z7724,Z173⟩,⟨Z1006,(R Z4876 u106 106),Z1006,Z1006⟩,⟨Z1980,Z5853,Z1980,Z1980⟩,⟨(R Z2881 u24 24),(R (R Z6805 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z366,Z3880,Z366,Z366⟩,⟨(R Z1177 u88 88),(R (R Z5039 u76 76) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2204,Z6107,Z2204,Z2204⟩,⟨(R u124 Z3110 124),(R (R Z7086 u24 24) u88 88),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z581,(R (R Z4214 u36 36) u100 100),Z581,Z581⟩,⟨Z1447,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1447,Z1447⟩,⟨Z2505,(R (R Z6362 u24 24) u88 88),Z2505,Z2505⟩,⟨(R u63 Z3244 63),Z7354,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R (R Z7564 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4670 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),Z5704,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6623,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1048 u17 17),(R Z4917 u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2039,(R (R Z5974 u24 24) u88 88),Z2039,Z2039⟩,⟨Z2912,Z6873,Z2912,Z2912⟩⟩,⟨⟨(R Z403 u88 88),Z3982,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R Z5116 u96 96),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2246,Z6139,Z2246,Z2246⟩,⟨(R u63 Z3127 63),Z7107,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4298,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1496,(R Z5352 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3262 127),Z7412,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z7604,(R u65 Z63 65)⟩,⟨(R u26 (R u18 Z879 18) 26),(R Z4743 u76 76),(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R Z1894 u38 38),(R Z5749 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2783,Z6684,Z2783,Z2783⟩⟩,⟨⟨Z276,Z3773,Z276,Z276⟩,⟨(R u18 Z1081 18),(R (R Z4955 u76 76) u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2076,Z6019,Z2076,Z2076⟩,⟨(R u113 Z2956 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4054 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R Z5147 u96 96),Z1355,Z1355⟩,⟨Z2338,Z6248,Z2338,Z2338⟩,⟨Z3195,Z7136,Z3195,Z3195⟩⟩,⟨⟨(R Z693 u46 46),Z4458,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u26 Z1513 26),(R Z5397 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2568 113),Z6432,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3319,(R (R Z7501 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7668,(R u65 Z127 65)⟩,⟨Z966,(R Z4827 u96 96),Z966,Z966⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z5778 u36 36) u100 100),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u63 Z2815 63),Z6767,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3827,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5006 u76 76) u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2138,Z6054,Z2138,Z2138⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6991,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z512,(R Z4146 u96 96),Z512,Z512⟩,⟨Z1390,Z5187,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6295 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3217 110),Z7296,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4527 u96 96) u106 106),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1551 u90 90),(R (R Z5468 u36 36) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2622 113),Z6500,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,(R (R Z7519 u24 24) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3458,(R (R Z7546 u24 24) u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z748 79),(R (R Z4588 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5651,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2691 124),Z6579,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R Z190 u100 100),Z3690,Z7754,(R Z190 u100 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4900,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2009,Z5883,Z2009,Z2009⟩,⟨(R Z2885 u24 24),Z6816,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z3885,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1235,(R Z5051 u76 76),Z1235,Z1235⟩,⟨Z2217,(R (R Z6115 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u124 Z3114 124),(R (R Z7090 u24 24) u88 88),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z588,Z4238,Z588,Z588⟩,⟨Z1470,(R (R Z5274 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),Z7396,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3517,Z7568,Z35⟩,⟨(R u15 Z766 15),Z4680,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1809,(R (R (R Z5712 u36 36) u96 96) u100 100),Z1809,Z1809⟩,⟨Z2750,Z6636,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1057,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1057,Z1057⟩,⟨(R (R Z2052 u36 36) u38 38),Z5986,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4006 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5127 u96 96),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6158,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u127 Z3151 127),Z7113,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4332 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1501 26),(R (R (R Z5363 u36 36) u96 96) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2540 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),Z7442,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z7626,(R u65 Z70 65)⟩,⟨(R Z938 u17 17),(R Z4757 u96 96),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u102 Z1900 102),(R (R Z5763 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2791 102),Z6713,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z285,Z3793,Z285,Z285⟩,⟨Z1085,(R (R Z4980 u76 76) u96 96),Z1085,Z1085⟩,⟨Z2095,Z6026,Z2095,Z2095⟩,⟨Z2971,(R (R Z6951 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4078 u76 76) u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1362,(R (R Z5152 u36 36) u100 100),Z1362,Z1362⟩,⟨(R u110 Z2377 110),Z6260,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3201 u46 46),Z7147,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4476 u36 36) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u26 Z1517 26),Z5404,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2573 113),Z6446,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,(R (R Z7505 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7677,Z141⟩,⟨(R u18 Z972 18),(R Z4851 u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u102 Z1962 102),(R (R Z5783 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2840 127),Z6778,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3832,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5011 u76 76) u96 96),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2145,Z6067,Z2145,Z2145⟩,⟨(R u127 Z3057 127),Z7022,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4162 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1395 26),(R (R Z5198 u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6319,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,(R (R Z7311 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),(R Z4542 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5505,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6526,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R (R Z7523 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R (R Z7551 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4634,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5659 u96 96),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z6598,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3703,Z7766,Z194⟩,⟨Z1023,(R Z4908 u76 76),Z1023,Z1023⟩,⟨Z2022,Z5954,Z2022,Z2022⟩,⟨Z2896,Z6826,Z2896,Z2896⟩⟩,⟨⟨Z386,(R Z3931 u96 96),Z386,Z386⟩,⟨Z1277,(R Z5077 u96 96),Z1277,Z1277⟩,⟨Z2229,Z6122,Z2229,Z2229⟩,⟨(R u124 Z3118 124),Z7096,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨Z618,Z4266,Z618,Z618⟩,⟨Z1480,(R Z5294 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,Z7577,(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4706,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),(R (R Z5725 u96 96) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,Z6652,Z2764,Z2764⟩⟩,⟨⟨Z258,Z3760,Z258,Z258⟩,⟨Z1064,(R Z4933 u76 76),Z1064,Z1064⟩,⟨(R u102 Z2059 102),Z5994,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2932 49),Z6895,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4022 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z5134,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2317 u46 46),Z6164,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3162 127),Z7121,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4432 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1505 26),(R Z5369 u96 96),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2544 49),Z6406,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7638,(R u1 Z92 1)⟩,⟨Z949,Z4765,Z949,Z949⟩,⟨Z1913,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1913,Z1913⟩,⟨(R u102 Z2795 102),Z6735,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3800,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u18 Z1095 18),(R Z4988 u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2121,Z6038,Z2121,Z2121⟩,⟨(R u124 Z2992 124),(R (R Z6956 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u26 Z479 26),(R (R Z4096 u76 76) u106 106),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1370,(R Z5165 u106 106),Z1370,Z1370⟩,⟨(R u110 Z2384 110),Z6272,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u110 Z3209 110),Z7158,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z705,Z4494,Z705,Z705⟩,⟨Z1534,(R Z5432 u96 96),Z1534,Z1534⟩,⟨(R u49 Z2596 49),Z6454,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,(R (R Z7510 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z153,Z3661,Z7696,Z153⟩,⟨Z979,(R Z4855 u96 96),Z979,Z979⟩,⟨(R u102 Z1966 102),(R Z5820 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2849 127),(R (R Z6794 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1150 u24 24),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2152,Z6080,Z2152,Z2152⟩,⟨(R u124 Z3099 124),Z7035,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4170,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1400,Z5207,Z1400,Z1400⟩,⟨(R Z2475 u46 46),Z6348,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u63 Z3232 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5602 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z6539,Z2645,Z2645⟩,⟨Z3405,(R (R Z7528 u24 24) u88 88),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R (R Z7556 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z758,(R Z4654 u106 106),Z758,Z758⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5668 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2731 113),Z6608,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,Z7826,(R u1 Z213 1)⟩,⟨Z1037,(R Z4913 u76 76),Z1037,Z1037⟩,⟨Z2028,Z5960,Z2028,Z2028⟩,⟨(R Z2908 u88 88),Z6847,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z397,Z3955,Z397,Z397⟩,⟨(R Z1285 u90 90),(R Z5091 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2240,Z6130,Z2240,Z2240⟩,⟨(R u124 Z3122 124),Z7101,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u15 Z622 15),Z4282,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,(R Z5316 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3540,Z7585,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R Z5739 u96 96),Z1885,Z1885⟩,⟨(R Z2777 u38 38),Z6667,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z271 u38 38),Z3764,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1072,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1072,Z1072⟩,⟨Z2066,Z6003,Z2066,Z2066⟩,⟨(R u113 Z2947 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4038,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R Z5141 u96 96) u106 106),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u110 Z2327 110),(R (R Z6240 u24 24) u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3166 127),Z7130,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,Z4446,Z676,Z676⟩,⟨Z1509,(R (R Z5377 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6416,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7496 u24 24) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7646,(R u65 Z116 65)⟩,⟨Z960,(R Z4788 u96 96),Z960,Z960⟩,⟨(R u102 Z1953 102),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2799 102),Z6743,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1111,(R Z4999 u76 76),Z1111,Z1111⟩,⟨(R Z2131 u106 106),(R (R Z6047 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3031 63),Z6968,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4122,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1381,(R Z5174 u106 106),Z1381,Z1381⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6288,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u110 Z3213 110),Z7166,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u110 Z710 110),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5458 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2609 49),Z6482,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3365,(R (R Z7514 u24 24) u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3668,Z7715,(R Z164 u36 36)⟩,⟨(R u18 Z986 18),(R (R Z4863 u36 36) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z5839 u106 106),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2859,(R (R Z6799 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1168,(R (R Z5029 u76 76) u106 106),Z1168,Z1168⟩,⟨(R Z2162 u46 46),Z6094,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 Z3106 124),(R (R Z7082 u24 24) u88 88),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z573,Z4190,Z573,Z573⟩,⟨(R u26 Z1408 26),(R (R Z5248 u36 36) u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2479,(R (R Z6355 u24 24) u88 88),Z2479,Z2479⟩,⟨(R u63 Z3237 63),Z7336,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4570 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5610 u36 36) u100 100) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2670 u36 36),Z6551,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3433,(R (R Z7534 u24 24) u88 88),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R (R Z7541 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R Z4580 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5634 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2682 124),Z6566,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z179,Z3686,Z7725,Z179⟩,⟨Z1016,Z4882,Z1016,Z1016⟩,⟨Z2001,Z5859,Z2001,Z2001⟩,⟨(R Z2882 u24 24),Z6808,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z368,Z3881,Z368,Z368⟩,⟨(R Z1179 u88 88),(R Z5043 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2205,Z6108,Z2205,Z2205⟩,⟨(R u124 Z3111 124),(R (R Z7087 u24 24) u88 88),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z585,(R (R Z4216 u36 36) u100 100),Z585,Z585⟩,⟨Z1452,(R (R Z5271 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z7355,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R (R Z7565 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z4672 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5709 u36 36) u96 96) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6628,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1051,(R Z4918 u76 76),Z1051,Z1051⟩,⟨Z2040,(R (R Z5976 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u49 Z2914 49),Z6876,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3986,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1291 26),(R Z5120 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2249,Z6143,Z2249,Z2249⟩,⟨(R u63 Z3128 63),Z7108,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4302,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,(R (R Z5353 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),Z7423,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,Z7613,(R u65 Z65 65)⟩,⟨(R u18 (R Z887 u17 17) 18),(R (R Z4744 u76 76) u106 106),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z1896 u38 38),(R Z5751 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2787 102),Z6703,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3774,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u18 Z1082 18),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z2081 u100 100),Z6022,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2958 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,(R Z4058 u76 76),Z455,Z455⟩,⟨Z1356,(R (R Z5149 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2340,Z6250,Z2340,Z2340⟩,⟨(R Z3198 u46 46),Z7139,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z694 u46 46),Z4466,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1514,(R Z5399 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2569 113),Z6438,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,(R (R Z7502 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7670,(R u65 Z128 65)⟩,⟨Z967,(R (R Z4828 u36 36) u100 100),Z967,Z967⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z5779 u36 36) u100 100),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u63 Z2826 63),Z6768,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5007 u76 76) u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2139,Z6059,Z2139,Z2139⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6995,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4150 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1392,Z5191,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6296 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3218,(R (R Z7308 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u110 Z716 110),(R Z4530 u96 96),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5469 u36 36) u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2623 113),Z6512,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,(R (R Z7520 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R (R Z7547 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),(R Z4622 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2696 u100 100),Z6591,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3691,Z7756,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1020 u82 82),Z4902,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2010,Z5915,Z2010,Z2010⟩,⟨Z2886,Z6817,Z2886,Z2886⟩⟩,⟨⟨(R Z379 u24 24),Z3886,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1236 26),(R Z5053 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2219,(R (R Z6116 u24 24) u88 88),Z2219,Z2219⟩,⟨(R u124 Z3115 124),(R (R Z7092 u24 24) u88 88),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z589,Z4242,Z589,Z589⟩,⟨Z1471,(R (R Z5276 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,Z7571,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4682,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1810,(R (R (R Z5713 u36 36) u96 96) u100 100),Z1810,Z1810⟩,⟨Z2753,Z6647,Z2753,Z2753⟩⟩,⟨⟨Z244,Z3756,Z244,Z244⟩,⟨Z1058,(R Z4929 u76 76),Z1058,Z1058⟩,⟨(R (R Z2053 u36 36) u38 38),Z5988,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2927 49),Z6888,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4010 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5128 u36 36) u100 100),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u124 Z2274 124),Z6159,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3152 127),Z7116,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4422,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1502,(R (R Z5366 u96 96) u106 106),Z1502,Z1502⟩,⟨Z2541,(R (R Z6400 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u63 Z3268 63),Z7482,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3595,Z7631,(R Z87 u82 82)⟩,⟨(R Z940 u17 17),(R (R Z4758 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u102 Z1901 102),(R (R Z5764 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2792,(R (R Z6717 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u102 Z286 102),Z3794,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1086,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1086,Z1086⟩,⟨Z2099,Z6028,Z2099,Z2099⟩,⟨(R u26 Z2972 26),(R (R Z6952 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z472,(R (R Z4079 u76 76) u96 96),Z472,Z472⟩,⟨Z1364,(R (R Z5153 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u110 Z2378 110),Z6262,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R Z3202 u46 46),Z7152,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z702,Z4482,Z702,Z702⟩,⟨(R u26 Z1518 26),Z5405,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2575 113),Z6448,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,(R (R Z7506 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z147,Z3644,Z7681,Z147⟩,⟨(R u18 Z973 18),(R (R Z4852 u96 96) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u102 Z1963 102),(R (R Z5785 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2841 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1129,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1129,Z1129⟩,⟨Z2146,Z6071,Z2146,Z2146⟩,⟨(R u127 Z3061 127),Z7026,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4163 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1396 26),(R Z5201 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6332,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3222 110),(R (R Z7313 u24 24) u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4550 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5592,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z6532,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R (R Z7524 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R (R Z7552 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4638,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5660 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),Z6600,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,Z7767,(R u1 Z200 1)⟩,⟨Z1025,(R Z4909 u76 76),Z1025,Z1025⟩,⟨Z2024,Z5955,Z2024,Z2024⟩,⟨Z2897,Z6832,Z2897,Z2897⟩⟩,⟨⟨Z390,(R (R Z3935 u36 36) u100 100),Z390,Z390⟩,⟨Z1280,(R (R Z5078 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2236,Z6123,Z2236,Z2236⟩,⟨(R u124 Z3119 124),Z7097,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4270 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1481,(R Z5295 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2527 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7578,(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4710,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1815 u100 100),(R (R Z5734 u96 96) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,Z6655,Z2768,Z2768⟩⟩,⟨⟨Z261,Z3761,Z261,Z261⟩,⟨Z1069,(R Z4934 u76 76),Z1069,Z1069⟩,⟨(R u102 Z2060 102),Z5998,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2940 113),Z6896,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4026,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5137,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R Z2318 u46 46),Z6166,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3163 127),Z7123,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4438,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1506 26),(R Z5372 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6408,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7492 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,Z7641,(R u1 Z102 1)⟩,⟨Z950,(R (R Z4774 u36 36) u100 100),Z950,Z950⟩,⟨Z1923,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1923,Z1923⟩,⟨(R u102 Z2796 102),Z6738,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3810,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1096,(R (R Z4991 u76 76) u96 96),Z1096,Z1096⟩,⟨Z2122,Z6040,Z2122,Z2122⟩,⟨(R u124 Z3002 124),(R (R Z6957 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z481,(R Z4106 u76 76),Z481,Z481⟩,⟨Z1371,Z5167,Z1371,Z1371⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6276,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3210,Z7160,Z3210,Z3210⟩⟩,⟨⟨(R u110 Z706 110),Z4498,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1535,(R Z5443 u96 96),Z1535,Z1535⟩,⟨(R u49 Z2597 49),Z6456,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R (R Z7511 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3663,Z7698,Z158⟩,⟨Z980,(R Z4856 u96 96),Z980,Z980⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5831,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u127 Z2850 127),(R (R Z6795 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1153 u24 24),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2156,Z6083,Z2156,Z2156⟩,⟨(R u124 Z3100 124),(R (R Z7054 u24 24) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4174,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1402,(R (R Z5212 u36 36) u100 100),Z1402,Z1402⟩,⟨(R Z2476 u46 46),(R (R Z6350 u24 24) u88 88),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u63 Z3233 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R Z5604 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2647,Z6543,Z2647,Z2647⟩,⟨Z3408,(R (R Z7529 u24 24) u88 88),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R (R Z7558 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z4658 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R (R Z5669 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6611,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z218,Z3718,Z7836,Z218⟩,⟨Z1038,(R (R Z4914 u76 76) u106 106),Z1038,Z1038⟩,⟨Z2029,Z5968,Z2029,Z2029⟩,⟨(R Z2909 u88 88),Z6851,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),Z3963,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),(R (R Z5092 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,Z6131,Z2241,Z2241⟩,⟨(R u124 Z3123 124),Z7102,(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4286 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1492,(R (R Z5317 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,Z7587,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4736 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,(R Z5740 u96 96),Z1886,Z1886⟩,⟨(R Z2778 u38 38),Z6668,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3765,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1074,(R (R Z4945 u76 76) u106 106),Z1074,Z1074⟩,⟨(R u102 Z2070 102),Z6007,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2952 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5142 u96 96),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u110 Z2328 110),Z6242,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3175,Z7131,Z3175,Z3175⟩⟩,⟨⟨Z679,Z4450,Z679,Z679⟩,⟨Z1510,(R (R Z5378 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6422,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7647,(R u65 Z117 65)⟩,⟨Z961,(R (R Z4789 u36 36) u100 100),Z961,Z961⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5774 u36 36) u100 100),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2801,Z6746,Z2801,Z2801⟩⟩,⟨⟨(R u15 Z305 15),Z3817,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1112,(R Z5001 u76 76),Z1112,Z1112⟩,⟨(R Z2133 u106 106),(R (R Z6048 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),Z6971,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4126,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1382,(R Z5175 u106 106),Z1382,Z1382⟩,⟨(R u110 (R Z2397 u106 106) 110),Z6290,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3214,Z7170,Z3214,Z3214⟩⟩,⟨⟨Z711,(R (R (R Z4515 u36 36) u96 96) u100 100),Z711,Z711⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5459 u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z6488,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R (R Z7515 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3670,Z7717,(R Z165 u36 36)⟩,⟨Z990,(R (R Z4864 u36 36) u100 100),Z990,Z990⟩,⟨(R u102 Z1973 102),(R Z5843 u106 106),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2871,(R (R Z6801 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z349,Z3875,Z349,Z349⟩,⟨Z1171,(R Z5030 u76 76),Z1171,Z1171⟩,⟨Z2189,Z6095,Z2189,Z2189⟩,⟨(R u124 Z3107 124),(R (R Z7083 u24 24) u88 88),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z574,Z4202,Z574,Z574⟩,⟨Z1411,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1411,Z1411⟩,⟨(R u110 Z2491 110),(R (R Z6356 u24 24) u88 88),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u63 Z3238 63),Z7340,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4572 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1631 u24 24),(R (R Z5611 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6552,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3434,(R (R Z7536 u24 24) u88 88),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3455,(R (R Z7543 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R (R Z4586 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5635 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2684 124),Z6568,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R Z188 u76 76),Z3688,Z7726,(R Z188 u76 76)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4885 u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2002,Z5870,Z2002,Z2002⟩,⟨(R Z2883 u24 24),Z6810,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z3882,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1180 u88 88),(R Z5044 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2209,Z6110,Z2209,Z2209⟩,⟨(R u124 Z3112 124),(R (R Z7088 u24 24) u88 88),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z586,Z4230,Z586,Z586⟩,⟨Z1464,(R (R Z5272 u36 36) u100 100),Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R (R Z6364 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z7374,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R (R Z7566 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4674,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),(R (R (R (R Z5710 u36 36) u96 96) u100 100) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6631,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1052,(R Z4921 u76 76),Z1052,Z1052⟩,⟨Z2050,Z5978,Z2050,Z2050⟩,⟨(R u49 Z2920 49),Z6877,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3998,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1292 26),Z5121,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2255,Z6148,Z2255,Z2255⟩,⟨(R u63 Z3136 63),Z7111,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4310,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,(R Z5356 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,Z7429,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7617,(R u65 Z66 65)⟩,⟨Z917,(R Z4747 u76 76),Z917,Z917⟩,⟨Z1897,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1897,Z1897⟩,⟨(R u102 Z2789 102),Z6706,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3787,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u18 Z1083 18),(R Z4958 u76 76),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2083,Z6023,Z2083,Z2083⟩,⟨Z2961,(R (R Z6949 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z459,(R Z4060 u76 76),Z459,Z459⟩,⟨Z1357,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1357,Z1357⟩,⟨Z2347,Z6252,Z2347,Z2347⟩,⟨Z3199,Z7144,Z3199,Z3199⟩⟩,⟨⟨(R Z695 u46 46),(R Z4470 u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1515,(R Z5400 u106 106),Z1515,Z1515⟩,⟨(R u113 Z2570 113),Z6442,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,(R (R Z7503 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z7672,(R u65 Z129 65)⟩,⟨Z969,(R Z4838 u96 96),Z969,Z969⟩,⟨(R u102 Z1960 102),(R (R Z5780 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2834 127),Z6772,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1126 u88 88),(R (R Z5008 u76 76) u96 96),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2140,Z6060,Z2140,Z2140⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6996,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4152 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,Z5195,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6298,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3219 110),(R (R Z7309 u24 24) u88 88),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4534 u96 96),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5472 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z6515,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3393,(R (R Z7521 u24 24) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R (R Z7549 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4626,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R (R Z5656 u96 96) u106 106),Z1712,Z1712⟩,⟨Z2700,Z6595,Z2700,Z2700⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3694,Z7758,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1021 u88 88),(R Z4905 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2015,Z5930,Z2015,Z2015⟩,⟨Z2888,Z6819,Z2888,Z2888⟩⟩,⟨⟨Z380,Z3907,Z380,Z380⟩,⟨Z1273,(R (R Z5063 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2223,Z6118,Z2223,Z2223⟩,⟨(R u124 Z3116 124),(R (R Z7093 u24 24) u88 88),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z590,Z4250,Z590,Z590⟩,⟨Z1478,Z5289,Z1478,Z1478⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6371 u24 24) u88 88),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3252 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,Z7573,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4690,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5714 u36 36) u96 96) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2755,Z6648,Z2755,Z2755⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨Z1059,(R (R Z4930 u76 76) u106 106),Z1059,Z1059⟩,⟨(R (R Z2056 u36 36) u38 38),Z5990,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),Z6891,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4012 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1298 26),(R Z5131 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6162,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3153 127),Z7117,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4426 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,(R Z5367 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z6402,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7633,Z88⟩,⟨(R Z941 u17 17),(R Z4761 u106 106),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u102 Z1906 102),(R (R Z5765 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2793 102),Z6719,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z287,Z3795,Z287,Z287⟩,⟨(R u18 Z1093 18),(R (R Z4984 u76 76) u106 106),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2104,Z6030,Z2104,Z2104⟩,⟨(R u26 Z2984 26),(R (R Z6953 u24 24) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1366,(R (R Z5154 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6264,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R Z3203 u46 46),Z7153,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z703,(R Z4486 u106 106),Z703,Z703⟩,⟨(R u26 Z1519 26),Z5409,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2593 u82 82),Z6450,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3327,(R (R Z7507 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z149,Z3645,Z7691,Z149⟩,⟨(R u18 Z974 18),(R Z4853 u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R Z5787 u36 36) u100 100),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u127 Z2846 127),Z6783,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1141,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),Z1141,Z1141⟩,⟨Z2150,Z6075,Z2150,Z2150⟩,⟨(R u127 Z3062 127),Z7030,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4164 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1397 26),Z5202,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6343,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3223 110),(R (R Z7315 u24 24) u88 88),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4558 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5593,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6534,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,(R (R Z7525 u24 24) u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R (R Z7554 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z4650 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1736 u36 36),(R Z5662 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),Z6603,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3710,Z7768,(R u1 Z201 1)⟩,⟨Z1026,(R (R Z4910 u76 76) u96 96),Z1026,Z1026⟩,⟨Z2025,Z5956,Z2025,Z2025⟩,⟨Z2906,Z6836,Z2906,Z2906⟩⟩,⟨⟨Z392,Z3943,Z392,Z392⟩,⟨(R Z1282 u90 90),(R Z5081 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2237,Z6126,Z2237,Z2237⟩,⟨(R u124 Z3120 124),Z7098,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4274 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1482,(R Z5297 u106 106),Z1482,Z1482⟩,⟨(R u113 Z2528 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3538,Z7581,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z810 u76 76) u96 96),Z4726,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1817,(R (R Z5735 u96 96) u106 106),Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z6656,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3762,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1070,(R Z4939 u76 76),Z1070,Z1070⟩,⟨Z2064,Z5999,Z2064,Z2064⟩,⟨(R u113 Z2943 113),Z6898,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4030,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1304 26),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2319 u46 46),Z6168,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3164 127),Z7125,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R Z4442 u106 106),Z669,Z669⟩,⟨(R u26 Z1507 26),(R (R Z5374 u36 36) u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2546 49),Z6410,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,Z7642,(R u1 Z104 1)⟩,⟨Z951,(R Z4777 u106 106),Z951,Z951⟩,⟨(R u102 Z1951 102),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2797,Z6741,Z2797,Z2797⟩⟩,⟨⟨(R u102 Z293 102),Z3811,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1100 u24 24),(R Z4994 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2125,Z6042,Z2125,Z2125⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6958 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4110 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1375,(R Z5172 u106 106),Z1375,Z1375⟩,⟨(R u110 (R u102 Z2389 102) 110),Z6282,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u110 Z3211 110),Z7162,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u110 Z707 110),Z4502,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1536,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6472,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R (R Z7512 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z162,Z3665,Z7707,Z162⟩,⟨(R u18 Z984 18),(R (R Z4860 u36 36) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5834,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u127 Z2852 127),(R (R Z6796 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1154 u24 24),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2158 u46 46),Z6084,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3101 124),Z7057,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4178,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1405 26),Z5219,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2477 u46 46),(R (R Z6352 u24 24) u88 88),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3234 63),Z7321,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4566 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),(R Z5605 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6547,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3420,(R (R Z7530 u24 24) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7559 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4660 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R (R Z5671 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2733 113),Z6612,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z7841,(R u65 Z221 65)⟩,⟨(R Z1045 u17 17),(R Z4915 u76 76),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2030,Z5970,Z2030,Z2030⟩,⟨(R Z2910 u88 88),Z6864,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z401,(R Z3974 u76 76),Z401,Z401⟩,⟨Z1287,Z5098,Z1287,Z1287⟩,⟨Z2242,Z6135,Z2242,Z2242⟩,⟨Z3124,Z7104,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z631 15),(R Z4288 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1494,(R Z5341 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3543,Z7592,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u26 (R u18 Z875 18) 26),(R (R Z4740 u76 76) u96 96),(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R Z1892 u38 38),(R Z5743 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),Z6672,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z273 u38 38),Z3767,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1075,(R Z4946 u76 76),Z1075,Z1075⟩,⟨(R u102 Z2071 102),Z6008,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2953 113),Z6935,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4050 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5144 u96 96),Z1341,Z1341⟩,⟨(R u110 Z2329 110),Z6244,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3177,Z7132,Z3177,Z3177⟩⟩,⟨⟨Z688,Z4454,Z688,Z688⟩,⟨(R u26 Z1511 26),(R (R Z5379 u36 36) u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6423,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3317,(R (R Z7499 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z7651,(R u65 Z118 65)⟩,⟨Z964,(R Z4802 u96 96),Z964,Z964⟩,⟨(R u102 Z1956 102),(R (R Z5775 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2806,Z6747,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1122,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z1122,Z1122⟩,⟨(R Z2134 u106 106),Z6050,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3042 u60 60),Z6980,(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4138,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1388,(R Z5177 u106 106),Z1388,Z1388⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨(R u110 Z3215 110),Z7171,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u110 Z713 110),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5461 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2619,Z6490,Z2619,Z2619⟩,⟨Z3375,(R (R Z7516 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3680,Z7718,(R Z166 u36 36)⟩,⟨Z1004,(R (R Z4865 u36 36) u100 100),Z1004,Z1004⟩,⟨Z1977,(R Z5847 u106 106),Z1977,Z1977⟩,⟨Z2876,(R (R Z6803 u24 24) u88 88),Z2876,Z2876⟩⟩,⟨⟨Z353,Z3878,Z353,Z353⟩,⟨Z1174,(R Z5031 u76 76),Z1174,Z1174⟩,⟨Z2191,Z6100,Z2191,Z2191⟩,⟨(R u124 Z3108 124),(R (R Z7084 u24 24) u88 88),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z579,Z4206,Z579,Z579⟩,⟨(R u124 Z1429 124),(R (R Z5261 u96 96) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u110 Z2492 110),(R (R Z6359 u24 24) u88 88),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u63 Z3239 63),Z7350,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4574 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5613 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6559,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3437,(R (R Z7537 u24 24) u88 88),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R (R Z7544 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R Z4587 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5642,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2688 124),Z6571,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3689,Z7749,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4886 u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2004,Z5874,Z2004,Z2004⟩,⟨(R Z2884 u24 24),Z6811,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),Z3884,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1181,(R Z5048 u76 76),Z1181,Z1181⟩,⟨Z2212,(R (R Z6114 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u124 Z3113 124),(R (R Z7089 u24 24) u88 88),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z587,Z4234,Z587,Z587⟩,⟨Z1465,(R (R Z5273 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z7380,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,Z7567,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4678,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1808,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6632,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1053,(R (R Z4926 u76 76) u96 96),Z1053,Z1053⟩,⟨(R (R Z2051 u36 36) u38 38),Z5980,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),Z6882,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z4002,Z406,Z406⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5126,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6152,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u63 Z3140 63),Z7112,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4330 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,Z5362,Z1500,Z1500⟩,⟨(R u113 Z2538 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),Z7436,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z7624,(R u65 Z68 65)⟩,⟨Z922,(R Z4748 u76 76),Z922,Z922⟩,⟨(R u102 Z1899 102),(R (R Z5762 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2790,Z6712,Z2790,Z2790⟩⟩,⟨⟨Z284,Z3791,Z284,Z284⟩,⟨Z1084,(R Z4962 u76 76),Z1084,Z1084⟩,⟨Z2084,Z6024,Z2084,Z2084⟩,⟨Z2965,(R (R Z6950 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u26 Z465 26),(R Z4070 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1361,(R (R Z5151 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6256,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R Z3200 u46 46),Z7146,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4474 u36 36) u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1516,(R Z5402 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2572 113),Z6444,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,(R (R Z7504 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7673,(R u65 Z130 65)⟩,⟨Z970,(R (R (R Z4849 u36 36) u96 96) u100 100),Z970,Z970⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z5782 u36 36) u100 100),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u127 Z2837 127),Z6776,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1127 u82 82),(R (R Z5009 u76 76) u96 96),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2144,Z6063,Z2144,Z2144⟩,⟨(R u127 Z3056 127),Z7000,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4158,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R Z5197 u96 96),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6314,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 Z3220 110),(R (R Z7310 u24 24) u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z718,(R Z4538 u96 96),Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5484,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6516,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3394,(R (R Z7522 u24 24) u88 88),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R (R Z7550 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4630,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5657 u96 96),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),Z6596,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3697,Z7762,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4906 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2016,Z5934,Z2016,Z2016⟩,⟨Z2891,Z6822,Z2891,Z2891⟩⟩,⟨⟨Z383,Z3911,Z383,Z383⟩,⟨Z1274,(R Z5066 u106 106),Z1274,Z1274⟩,⟨Z2224,Z6119,Z2224,Z2224⟩,⟨(R u124 Z3117 124),(R (R Z7094 u24 24) u88 88),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z591,Z4262,Z591,Z591⟩,⟨Z1479,(R Z5292 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3525,Z7576,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z786 79),Z4698,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5716 u36 36) u96 96) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2757,Z6650,Z2757,Z2757⟩⟩,⟨⟨Z249,Z3759,Z249,Z249⟩,⟨Z1063,(R Z4931 u76 76),Z1063,Z1063⟩,⟨(R u102 Z2058 102),Z5991,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2930 49),Z6894,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z429,Z4018,Z429,Z429⟩,⟨(R u26 (R u18 Z1299 18) 26),Z5132,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2295,Z6163,Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z7118,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4430 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R Z5368 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2543 49),Z6404,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7636,(R u1 Z91 1)⟩,⟨Z948,Z4764,Z948,Z948⟩,⟨Z1911,(R (R Z5767 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2794,(R (R Z6734 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u102 Z288 102),Z3799,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u18 Z1094 18),(R Z4987 u76 76),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2107,Z6031,Z2107,Z2107⟩,⟨(R Z2986 u60 60),(R (R Z6954 u24 24) u88 88),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1369,(R (R Z5156 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6268,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3208,Z7157,Z3208,Z3208⟩⟩,⟨⟨(R u110 Z704 110),Z4490,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1520,Z5414,Z1520,Z1520⟩,⟨Z2594,Z6452,Z2594,Z2594⟩,⟨Z3328,(R (R Z7509 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z152,Z3649,Z7692,Z152⟩,⟨Z978,(R Z4854 u96 96),Z978,Z978⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z5819 u106 106),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u127 Z2847 127),(R (R Z6793 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3856,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1142,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1142,Z1142⟩,⟨Z2151,Z6079,Z2151,Z2151⟩,⟨(R u127 Z3063 127),Z7034,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4166,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1399,Z5204,Z1399,Z1399⟩,⟨Z2454,Z6344,Z2454,Z2454⟩,⟨Z3225,(R (R Z7317 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4560 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z6535,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3401,(R (R Z7526 u24 24) u88 88),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R (R Z7555 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z4652 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5665 u36 36) u100 100) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2727 113),Z6607,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3715,Z7811,(R u1 Z211 1)⟩,⟨Z1027,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1027,Z1027⟩,⟨Z2027,Z5959,Z2027,Z2027⟩,⟨(R Z2907 u88 88),Z6842,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z394,Z3951,Z394,Z394⟩,⟨(R Z1283 u90 90),Z5087,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2238,Z6128,Z2238,Z2238⟩,⟨(R u124 Z3121 124),Z7100,(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4276 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,Z5299,Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3539,Z7583,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z5737 u96 96) u106 106),Z1871,Z1871⟩,⟨(R Z2776 u38 38),Z6663,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3763,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1071,(R (R Z4941 u76 76) u96 96),Z1071,Z1071⟩,⟨Z2065,Z6002,Z2065,Z2065⟩,⟨(R u113 Z2946 113),Z6900,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5140 u96 96),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u110 Z2326 110),Z6234,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3165 127),Z7127,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R Z4444 u106 106),Z671,Z671⟩,⟨Z1508,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z6414,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7494 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7643,(R u65 Z115 65)⟩,⟨Z952,Z4780,Z952,Z952⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u102 Z2798 102),Z6742,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z294,Z3813,Z294,Z294⟩,⟨Z1110,(R (R Z4995 u76 76) u106 106),Z1110,Z1110⟩,⟨(R Z2130 u106 106),(R (R Z6046 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z6960,Z3018,Z3018⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4118 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1376,(R Z5173 u106 106),Z1376,Z1376⟩,⟨(R u110 Z2390 110),Z6286,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3212,Z7165,Z3212,Z3212⟩⟩,⟨⟨Z709,Z4510,Z709,Z709⟩,⟨Z1546,(R Z5456 u96 96),Z1546,Z1546⟩,⟨(R u49 Z2608 49),Z6476,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3359,(R (R Z7513 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3666,Z7713,(R Z163 u36 36)⟩,⟨(R u18 Z985 18),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u102 Z1969 102),Z5836,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,(R (R Z6798 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1167,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1167,Z1167⟩,⟨(R Z2159 u46 46),Z6091,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3105 124),(R (R Z7068 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4186,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1406 26),(R (R Z5237 u36 36) u100 100),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2478 u46 46),(R (R Z6354 u24 24) u88 88),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3235 63),Z7332,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4568 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,(R (R Z5609 u36 36) u100 100),Z1629,Z1629⟩,⟨(R Z2669 u60 60),Z6548,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3432,(R (R Z7532 u24 24) u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R (R Z7560 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4662 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5689 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6619,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3726,Z7852,(R u65 Z225 65)⟩,⟨(R Z1046 u17 17),(R Z4916 u76 76),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2038,(R (R Z5973 u24 24) u88 88),Z2038,Z2038⟩,⟨(R Z2911 u88 88),Z6866,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),Z3978,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1289 26),Z5115,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2243,Z6136,Z2243,Z2243⟩,⟨(R u63 Z3126 63),Z7106,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4294,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1495,Z5348,Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7596,(R u65 Z62 65)⟩,⟨(R u26 (R u18 Z878 18) 26),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u26 (R u18 Z878 18) 26),(R u26 (R u18 Z878 18) 26)⟩,⟨(R Z1893 u38 38),(R Z5744 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2782 102),Z6683,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z275,Z3769,Z275,Z275⟩,⟨Z1076,(R Z4948 u76 76),Z1076,Z1076⟩,⟨(R u102 Z2072 102),Z6012,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2955 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4051 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R Z5145 u96 96),Z1343,Z1343⟩,⟨(R u110 Z2331 110),Z6246,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3186,Z7134,Z3186,Z3186⟩⟩,⟨⟨Z692,Z4456,Z692,Z692⟩,⟨(R u26 Z1512 26),(R (R Z5381 u36 36) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6428,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3318,(R (R Z7500 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7662,(R u65 Z126 65)⟩,⟨Z965,(R (R Z4803 u36 36) u100 100),Z965,Z965⟩,⟨(R u102 Z1957 102),(R (R Z5776 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2814 63),(R (R Z6765 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3826,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2135,Z6052,Z2135,Z2135⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6990,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4142,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1389,Z5179,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6294 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3216,(R (R Z7293 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z714,(R Z4522 u96 96),Z714,Z714⟩,⟨(R Z1550 u96 96),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2621 113),Z6494,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,(R (R Z7517 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3682,Z7722,(R Z167 u36 36)⟩,⟨Z1005,(R (R Z4867 u36 36) u100 100),Z1005,Z1005⟩,⟨Z1978,(R Z5849 u106 106),Z1978,Z1978⟩,⟨Z2880,(R (R Z6804 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z354,Z3879,Z354,Z354⟩,⟨(R Z1176 u88 88),(R (R Z5038 u76 76) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2198,Z6106,Z2198,Z2198⟩,⟨(R u124 Z3109 124),(R (R Z7085 u24 24) u88 88),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z580,(R Z4210 u96 96),Z580,Z580⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5269 u36 36) u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u110 Z2493 110),(R (R Z6360 u24 24) u88 88),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u63 Z3242 63),Z7352,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4576 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5614 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6563,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3439,(R (R Z7538 u24 24) u88 88),Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36306 ok36306)
