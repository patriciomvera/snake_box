import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213926858796) (lf 57349) (lf 57349)) (node (lf 127004935774343) (lf 12214255668) (lf 127004935774343) (lf 127004935774343)) (node (lf 65426780905495) (lf 134149546344456) (lf 65426780905495) (lf 65426780905495)) (node (lf 1908953) (lf 8560262138778398425162) (lf 1908953) (lf 1908953))) (node (node (lf 92368171745412) (lf 1080977171206242382) (lf 92368171745412) (lf 92368171745412)) (node (lf 133603213598867) (lf 105012487356424) (lf 133603213598867) (lf 133603213598867)) (node (lf 1153045214564909216) (lf 81370034765844) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 2105597)) (node (node (lf 14161207443) (lf 11543085080) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 127556167467044) (lf 1581247) (lf 1581247)) (node (lf 15638257833) (lf 1062957271447273508) (lf 15638257833) (lf 15638257833)) (lf 3359035)) (node (node (lf 270363) (lf 837761893560385576) (lf 270363) (lf 270363)) (node (lf 131405666967755) (lf 111057050501194) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323242064) (lf 111063828348996) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3375473))) (node (node (node (lf 1335443) (lf 105564055535668) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 1135030259721961524) (lf 15637749927) (lf 15637749927)) (node (lf 6510288921) (lf 9003074032256896827400) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 9003074085033454960744) (lf 16846250171) (lf 16846250171))) (node (node (lf 24740957921293) (lf 1135039060579942512) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388647) (lf 105014769303564) (lf 12282388647) (lf 12282388647)) (node (lf 1892515) (lf 134150351650836) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 1237015) (lf 1135012667535654936) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 13557555274) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 134148203970596) (lf 16846250187) (lf 16846250187)) (lf 3293509)) (node (node (lf 1269903) (lf 113260972589096) (lf 1269903) (lf 1269903)) (node (lf 62128917192721) (lf 1062972121699680338) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 115462277578826) (lf 7852679219) (lf 7852679219)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 1080963977066709046) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810658) (lf 123158187999296) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1126021967331803290) (lf 11140382732) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17249050869)) (node (node (lf 13892722831) (lf 774698304234946576) (lf 13892722831) (lf 13892722831)) (node (lf 11585104751532957909018) (lf 9932890132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852564517) (lf 9002956945263654748180) (lf 7852564517) (lf 7852564517)) (lf 3408153)) (node (node (lf 10330573011789929414664) (lf 10469408796) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1035945575865442498) (lf 16375513183) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091621) (lf 7674728331454972461094) (lf 139104396091621) (lf 139104396091621)) (lf 3293521)) (node (node (lf 4362346513) (lf 11543150636) (lf 4362346513) (lf 4362346513)) (node (lf 133605361377491) (lf 74772964802568) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798452) (lf 14496268376) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 10939170840))) (node (node (node (lf 13745036271623) (lf 13825761358) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384971431) (lf 131956025983066) (lf 131403384971431) (lf 131403384971431)) (node (lf 778327) (lf 114355383959564) (lf 778327) (lf 778327)) (lf 2105535)) (node (node (lf 87970662170760) (lf 9298140877041540218896) (lf 87970662170760) (lf 87970662170760)) (node (lf 16980074669) (lf 1099000914557960212) (lf 16980074669) (lf 16980074669)) (node (lf 15638257863) (lf 13556596772) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 14698111123) (lf 8265069172313467502620) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 122608700588100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 8707746001783609655338) (lf 7449731119) (lf 7449731119)) (lf 3514795)) (node (node (lf 1466531) (lf 8855364991469339918380) (lf 1466531) (lf 1466531)) (node (lf 5570600981) (lf 1062924286098178056) (lf 5570600981) (lf 5570600981)) (node (lf 16577781943) (lf 9003056040948131495986) (lf 16577781943) (lf 16577781943)) (lf 927831143905607708)))) (node (node (node (node (lf 1106053) (lf 11543273516) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1080969471201902644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119311441748119) (lf 7748515291257270468616) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615723) (lf 9002956978249003581520) (lf 8389615723) (lf 8389615723))) (node (node (lf 2885787659) (lf 1008923975214694486) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376418857106) (lf 12818907144) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 876647) (lf 6567806583544469602324) (lf 876647) (lf 876647)) (lf 2105569)) (node (node (lf 1220629) (lf 100059182432280) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 882796792805621798) (lf 1581121) (lf 1581121)) (node (lf 1080992019110461608) (lf 945870276460675108) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522875)) (node (node (lf 221207) (lf 981877083783725096) (lf 221207) (lf 221207)) (node (lf 131405532717255) (lf 1004418179583852624) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107217) (lf 13154091076) (lf 132507192107217) (lf 132507192107217)) (lf 3506545))) (node (node (node (lf 872488965) (lf 1597492) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 945837291111350284) (lf 51133398278219) (lf 51133398278219)) (lf 68727732084845)) (node (node (lf 9887652997286160605194) (lf 9663873040) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16577388711) (lf 107758515421196) (lf 16577388711) (lf 16577388711)) (node (lf 1990851) (lf 8560090972305744085012) (lf 1990851) (lf 1990851)) (lf 3326217)) (node (node (lf 5838921751) (lf 15033171992) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 14093639762) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 93469628776486) (lf 1941613) (lf 1941613)) (lf 3293511)) (node (node (lf 1564823) (lf 131952670539816) (lf 1564823) (lf 1564823)) (node (lf 15101206735) (lf 1044953867785855064) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 134153975529546) (lf 16577896691) (lf 16577896691)) (lf 734172510832263184))) (node (node (node (lf 4764803079) (lf 963872585778118714) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 9298140903429819285568) (lf 1417261) (lf 1417261)) (node (lf 53332555816989) (lf 11945787404) (lf 53332555816989) (lf 53332555816989)) (lf 1056891)) (node (node (lf 13892706439) (lf 8855211853688846254096) (lf 13892706439) (lf 13892706439)) (node (lf 16845856947) (lf 1004410478975811604) (lf 16845856947) (lf 16845856947)) (node (lf 15638241477) (lf 1098959680724238356) (lf 15638241477) (lf 15638241477)) (lf 3391773)) (node (node (lf 1946378259) (lf 100066027552796) (lf 1946378259) (lf 1946378259)) (node (lf 8486466157489704943750) (lf 1098983324385181746) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091565) (lf 97867943788586) (lf 139104396091565) (lf 139104396091565)) (lf 3359067)) (node (node (lf 12953329821) (lf 7896026213243641315372) (lf 12953329821) (lf 12953329821)) (node (lf 981902380672499858) (lf 6567707497755597504520) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 15570108508) (lf 2023543) (lf 2023543)) (lf 1597464))) (node (node (node (lf 22541129293829) (lf 14631329882) (lf 22541129293829) (lf 22541129293829)) (node (lf 1071961176664260774) (lf 138554572243056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827031) (lf 1098993765584617484) (lf 1827031) (lf 1827031)) (lf 2023663)) (node (node (lf 936836693155233928) (lf 10469212184) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980123805) (lf 122607492284452) (lf 16980123805) (lf 16980123805)) (node (lf 16577781959) (lf 753700) (lf 16577781959) (lf 16577781959)) (lf 3162411)) (node (node (lf 8043618171440365453450) (lf 6420241649148895789096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15906513093) (lf 1098986074036666436) (lf 15906513093) (lf 15906513093)) (node (lf 16175194287) (lf 8707836073776157229098) (lf 16175194287) (lf 16175194287)) (lf 3309923)) (node (node (lf 88253503491431971867082756) (lf 9298140892434703007788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6241853461) (lf 9002758780282980319240) (lf 6241853461) (lf 6241853461)) (node (lf 2023669) (lf 7969939303522319876164) (lf 2023669) (lf 2023669)) (lf 981891931620196380)))) (node (node (node (node (lf 1597573) (lf 981891932693938220) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 15033172020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191327264458147414166) (lf 8707773004689676255240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 9002984000946279481426) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476787339) (lf 1080983768276009050) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 909801897895477256) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892581) (lf 108861583835156) (lf 1892581) (lf 1892581)) (lf 17248821441)) (node (node (lf 3556974613) (lf 123151745187864) (lf 3556974613) (lf 3556974613)) (node (lf 1441222253865320480) (lf 891817740988891178) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315742763) (lf 972892974139195428) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 778255) (lf 100066832859176) (lf 778255) (lf 778255)) (node (lf 8191291231262545068174) (lf 1044949469739343952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 111063962566726) (lf 141303419347153) (lf 141303419347153)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 131954482479156) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (node (lf 104576584825608357357961242) (lf 97859890610188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14020102025499227619420)) (node (node (lf 1140973575) (lf 85771570872336) (lf 1140973575) (lf 1140973575)) (node (lf 1581239) (lf 122609640030220) (lf 1581239) (lf 1581239)) (node (lf 7315726437) (lf 9002893894868871446548) (lf 7315726437) (lf 7315726437)) (lf 3293453)) (node (node (lf 14429642887) (lf 1008926169741606936) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 1564764) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 111061815083046) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293515)) (node (node (lf 1318945) (lf 8265105207707556298792) (lf 1318945) (lf 1318945)) (node (lf 132505178595473) (lf 129749620613212) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880275) (lf 127557308317776) (lf 16577880275) (lf 16577880275)) (lf 864780748316999696))) (node (node (node (lf 11208302727) (lf 1080966176089964602) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 123159127523406) (lf 59926403915789) (lf 59926403915789)) (node (lf 8389402717) (lf 14093533196) (lf 8389402717) (lf 8389402717)) (lf 1007735)) (node (node (lf 18143082815497) (lf 105562780467216) (lf 18143082815497) (lf 18143082815497)) (node (lf 102816351084699) (lf 936830092729516052) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099008067021611204) (lf 801734195516096548) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3408159)) (node (node (lf 6107127827) (lf 8265006121918684200988) (lf 6107127827) (lf 6107127827)) (node (lf 12175328513094792527882) (lf 909834883244310596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 114360618450986) (lf 16980484269) (lf 16980484269)) (lf 3277149)) (node (node (lf 15101075617) (lf 8855301941074556616748) (lf 15101075617) (lf 15101075617)) (node (lf 6241853523) (lf 666607517815701512) (lf 6241853523) (lf 6241853523)) (node (lf 7986667575) (lf 134155988795496) (lf 7986667575) (lf 7986667575)) (lf 131952334995480))) (node (node (node (lf 9740061028098481635332) (lf 16107724912) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32439284441139) (lf 9298167932724164952142) (lf 32439284441139) (lf 32439284441139)) (node (lf 70925010313305) (lf 134148203970572) (lf 70925010313305) (lf 70925010313305)) (lf 1958079)) (node (node (lf 5570207763) (lf 837761893560287256) (lf 5570207763) (lf 5570207763)) (node (lf 138551351525532) (lf 111057050353700) (lf 138551351525532) (lf 138551351525532)) (node (lf 1908841) (lf 882803388063301668) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 10477894764999764770828) (lf 94569274638376) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15839396042) (lf 936857580520210502) (lf 15839396042) (lf 15839396042)) (node (lf 16040911023) (lf 114361155321906) (lf 16040911023) (lf 16040911023)) (lf 3309929)) (node (node (lf 88255274414894044026257412) (lf 1008901980485484590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7852499013) (lf 108860778528776) (lf 7852499013) (lf 7852499013)) (node (lf 17248985305) (lf 972885277826285636) (lf 17248985305) (lf 17248985305)) (lf 819747502097350696)))) (node (node (node (node (lf 1597575) (lf 11678277678) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 1008923970718318644) (lf 57727112241161) (lf 57727112241161)) (node (lf 1777753) (lf 8707836055084459556872) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 1062968266563747928) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 1080987066810892384) (lf 13624500363) (lf 13624500363)) (node (lf 30239992635415) (lf 1044909887320743944) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876131) (lf 118757188632596) (lf 1876131) (lf 1876131)) (lf 3219847)) (node (node (lf 10470203538) (lf 12482723864) (lf 10470203538) (lf 10470203538)) (node (lf 565315) (lf 13154902084) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1044953867785797668) (lf 15906726091) (lf 15906726091)) (lf 3547567)) (node (node (lf 1319055) (lf 105564391079976) (lf 1319055) (lf 1319055)) (node (lf 1712209) (lf 115455097012306) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 13288308806) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3391869))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 8265123232001670463546) (lf 129205167038635) (lf 129205167038635)) (node (lf 138003407855771) (lf 6174310412) (lf 138003407855771) (lf 138003407855771)) (lf 139105067245805)) (node (node (lf 5301985295) (lf 92368640737296) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 127550328922124) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 936830092528189460) (lf 7852630117) (lf 7852630117)) (lf 3457297)) (node (node (lf 48930482233353) (lf 774704901304713244) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736546106338197510) (lf 15570108511) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091627) (lf 127554489745446) (lf 139104396091627) (lf 139104396091627)) (lf 3490127)) (node (node (lf 6509830173) (lf 783720896652492844) (lf 6509830173) (lf 6509830173)) (node (lf 132506252353681) (lf 74769206706184) (lf 132506252353681) (lf 132506252353681)) (node (lf 16309182643) (lf 14093615186) (lf 16309182643) (lf 16309182643)) (lf 1008895936393117712))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 123159664394326) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12839492374438441861148) (lf 15838576652) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2105595)) (node (node (lf 10035389081661512728584) (lf 119856431841296) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12953542829) (lf 81370236551188) (lf 12953542829) (lf 12953542829)) (node (lf 7047274535) (lf 1098971775351734308) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 10537361547) (lf 123155772080156) (lf 10537361547) (lf 10537361547)) (node (lf 15772377291) (lf 972885278027612228) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 127554758180906) (lf 7584211047) (lf 7584211047)) (lf 3408225)) (node (node (lf 352291) (lf 123156845821996) (lf 352291) (lf 352291)) (node (lf 6241804357) (lf 9127100424) (lf 6241804357) (lf 6241804357)) (node (lf 2023607) (lf 9002893911361545863218) (lf 2023607) (lf 2023607)) (lf 819744752848519196))) (node (node (node (lf 92918464454789) (lf 981897979403911246) (lf 92918464454789) (lf 92918464454789)) (node (lf 92487031301390908245950482) (lf 9298167937122211463254) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 106390194929471083827036192) (lf 882786895388770324) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 8658067521)) (node (node (lf 10403094675) (lf 1008898681950502936) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 118753631862820) (lf 532543) (lf 532543)) (node (lf 13282160193960349040680) (lf 945863679390810148) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326259)) (node (node (lf 10478164982626875768844) (lf 9297933724652820332584) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535523139655) (lf 936859785985917002) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946281) (lf 127555295051826) (lf 62129856946281) (lf 62129856946281)) (lf 3244397)) (node (node (lf 100617059377319) (lf 119858445107246) (lf 100617059377319) (lf 100617059377319)) (node (lf 12544200349672228290580) (lf 118756383326216) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2007257) (lf 9003056050843736145988) (lf 2007257) (lf 2007257)) (lf 11274838056))))) (node (node (node (node (node (lf 90117) (lf 819749701120606252) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 12482723892) (lf 100617059360903) (lf 100617059360903)) (node (lf 103367511432038939215151126) (lf 7231925392399170682888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153056760913527000) (lf 1062960569982353482) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 92368641532038) (lf 1135020366734786638) (lf 92368641532038) (lf 92368641532038)) (node (lf 837769598262853778) (lf 666607518017028104) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1153045214564843680) (lf 1044916484390027284) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 17249050865)) (node (node (lf 12013756563) (lf 963864884028997656) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 127550328922148) (lf 1564859) (lf 1564859)) (node (lf 16175145189) (lf 1098986069003108388) (lf 16175145189) (lf 16175145189)) (lf 3391803)) (node (node (lf 270359) (lf 864783491727261736) (lf 270359) (lf 270359)) (node (lf 114912858300559) (lf 1044946171204460618) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323209296) (lf 114362363281476) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3408241))) (node (node (node (lf 1597587) (lf 426019) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 1135039055815114804) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101272279) (lf 81366276538380) (lf 15101272279) (lf 15101272279)) (lf 16846119099)) (node (node (lf 80999653353768227677749252) (lf 702640708586242064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388631) (lf 1564684) (lf 12282388631) (lf 12282388631)) (node (lf 1990891) (lf 7231925398996240449556) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 1677910023) (lf 13825064984) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 13556768842) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 1062977062656868388) (lf 16846250155) (lf 16846250155)) (lf 3342661)) (node (node (lf 1564827) (lf 117659019165736) (lf 1564827) (lf 1564827)) (node (lf 1513271053890756686) (lf 1099000918718709842) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7986896947) (lf 118760812511306) (lf 7986896947) (lf 7986896947)) (lf 3383707))) (node (node (node (lf 107762072748165) (lf 12483584058) (lf 107762072748165) (lf 107762072748165)) (node (lf 8633859947400709554314) (lf 131954281152576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9224371956382669815962) (lf 11408850956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050861)) (node (node (lf 11745222795) (lf 94567664025616) (lf 11745222795) (lf 11745222795)) (node (lf 11585104751532957843482) (lf 14966489108) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6778560549) (lf 972858889547218964) (lf 6778560549) (lf 6778560549)) (lf 3424537)) (node (node (lf 10330573015638421454856) (lf 1008892084880834588) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 963883583311200390) (lf 882810542271004722) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177957) (lf 8560199068592405823526) (lf 16175177957) (lf 16175177957)) (lf 3424597)) (node (node (lf 6509830161) (lf 1008900880973856812) (lf 6509830161) (lf 6509830161)) (node (lf 120410953375891) (lf 1062924286097981448) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549875) (lf 127557845188696) (lf 16980549875) (lf 16980549875)) (lf 4496719896))) (node (node (node (lf 22541129293831) (lf 13826023502) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384971407) (lf 138553095848026) (lf 131403384971407) (lf 131403384971407)) (node (lf 778319) (lf 1062963868517138444) (lf 778319) (lf 778319)) (lf 2056439)) (node (node (lf 936836693155233928) (lf 756690501989793816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980074653) (lf 516132) (lf 16980074653) (lf 16980074653)) (node (lf 15638257831) (lf 13959299108) (lf 15638257831) (lf 15638257831)) (lf 3326245)) (node (node (lf 12550627467) (lf 8265105201110486532124) (lf 12550627467) (lf 12550627467)) (node (lf 14027415749) (lf 1044942878508122180) (lf 14027415749) (lf 14027415749)) (node (lf 16175194347) (lf 936842187156095018) (lf 16175194347) (lf 16175194347)) (lf 3539297)) (node (node (lf 29140078370853) (lf 8043744281021662281772) (lf 29140078370853) (lf 29140078370853)) (node (lf 7852417045) (lf 1098953083654012936) (lf 7852417045) (lf 7852417045)) (node (lf 16577650871) (lf 7453376426261984362564) (lf 16577650871) (lf 16577650871)) (lf 963859940924637212)))) (node (node (node (node (lf 1138821) (lf 13087637548) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 13825065012) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119311441649815) (lf 882780299929878536) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615707) (lf 9002983999846767853648) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033271307) (lf 1008923977362178134) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 860285394489851912) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942187) (lf 9002776801278559600660) (lf 942187) (lf 942187)) (lf 2105537)) (node (node (lf 29139004465171) (lf 102258474123288) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926223028256) (lf 909818390569893926) (lf 175926223028256) (lf 175926223028256)) (node (lf 7449976939) (lf 972891874627551268) (lf 7449976939) (lf 7449976939)) (lf 3350935)) (node (node (lf 221199) (lf 1008898681950601256) (lf 221199) (lf 221199)) (node (lf 131405532717199) (lf 972891875097378896) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074449) (lf 127556503011396) (lf 132507192074449) (lf 132507192074449)) (lf 3539313))) (node (node (node (lf 1409359877) (lf 117658683621428) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 131953610063926) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626206978123) (lf 81370034634764) (lf 67626206978123) (lf 67626206978123)) (lf 68727732019293)) (node (node (lf 9887652997285959254020) (lf 1008885487810838544) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135801968418983) (lf 108858027065356) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 7748515297854340235284) (lf 1990819) (lf 1990819)) (lf 3178765)) (node (node (lf 12282159251) (lf 16107044888) (lf 12282159251) (lf 12282159251)) (node (lf 1459221259480481796) (lf 14497079384) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 97867675353126) (lf 68727060930667) (lf 68727060930667)) (lf 3342663)) (node (node (lf 1564815) (lf 138549740404776) (lf 1564815) (lf 1564815)) (node (lf 16174948559) (lf 1062972122102333528) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 115462680232016) (lf 16846332147) (lf 16846332147)) (lf 878287698908119056))) (node (node (node (lf 4765048839) (lf 981886984287633466) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 9298239982621621616704) (lf 24741897609229) (lf 24741897609229)) (node (lf 8389369947) (lf 13153894412) (lf 8389369947) (lf 8389369947)) (lf 1056887)) (node (node (lf 13892968591) (lf 95667175669776) (lf 13892968591) (lf 13892968591)) (node (lf 12550758555) (lf 891794096455729172) (lf 12550758555) (lf 12550758555)) (node (lf 16443613413) (lf 9003056024455457079316) (lf 16443613413) (lf 16443613413)) (lf 3490077)) (node (node (lf 3959660571) (lf 102265050841116) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 891820491177246788) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 107763548586026) (lf 16175177901) (lf 16175177901)) (lf 3391835)) (node (node (lf 15100813469) (lf 105564659515436) (lf 15100813469) (lf 15100813469)) (node (lf 1089988771729391762) (lf 7231790284410349322248) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 15838576732) (lf 7986896983) (lf 7986896983)) (lf 117658683621400))) (node (node (node (lf 22541666230281) (lf 15033720928) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260750) (lf 8043744299713359953998) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827023) (lf 1044953867785797644) (lf 1827023) (lf 1827023)) (lf 2023647)) (node (node (lf 114359947894920) (lf 1008892084880637976) (lf 114359947894920) (lf 114359947894920)) (node (lf 16979959965) (lf 107764957872164) (lf 16979959965) (lf 16979959965)) (node (lf 16577781927) (lf 15570108452) (lf 16577781927) (lf 16577781927)) (lf 3195179)) (node (node (lf 1286173) (lf 774711498374479912) (lf 1286173) (lf 1286173)) (node (lf 129756332376260) (lf 1099000917779185732) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040943823) (lf 1062942977796309034) (lf 16040943823) (lf 16040943823)) (lf 3342691)) (node (node (lf 88255274414894044227608610) (lf 8855446056262632734764) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7852466245) (lf 93467615510536) (lf 7852466245) (lf 7852466245)) (node (lf 2023657) (lf 945863680062013508) (lf 2023657) (lf 2023657)) (lf 1134996726765027356)))) (node (node (node (node (lf 1138823) (lf 1135001675037114412) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 16107044916) (lf 1384489) (lf 1384489)) (node (lf 9076798002144061571222) (lf 7748569334452799012872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 1044950569250947154) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624270987) (lf 1080983770423492698) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 936823495659749384) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925349) (lf 111060607123476) (lf 1925349) (lf 1925349)) (lf 3162371)) (node (node (lf 3557007381) (lf 131948911951896) (lf 3557007381) (lf 3557007381)) (node (lf 1441222253865320480) (lf 936853737262678058) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7181262891) (lf 115454895603748) (lf 7181262891) (lf 7181262891)) (lf 3473729)) (node (node (lf 86441664369572614215221262) (lf 8264961092519480180776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8781650092566125297806) (lf 1062963868517261392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014928) (lf 114362497499206) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 138549404860468) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664843) (lf 123157785346106) (lf 96218878664843) (lf 96218878664843)) (node (lf 104576584825608357357895706) (lf 107756703219724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14020102025499227553884)) (node (node (lf 3154255887) (lf 8855139796094808195088) (lf 3154255887) (lf 3154255887)) (node (lf 1499305) (lf 118753631862796) (lf 1499305) (lf 1499305)) (node (lf 7852597349) (lf 9002902902068126203924) (lf 7852597349) (lf 7852597349)) (lf 3326221)) (node (node (lf 14429905047) (lf 756690502795198492) (lf 14429905047) (lf 14429905047)) (node (lf 56630687948871) (lf 778332) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314407980) (lf 114360350015526) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342667)) (node (node (lf 2214830105) (lf 8265123222106065813544) (lf 2214830105) (lf 2214830105)) (node (lf 16175079633) (lf 1062977062656868447) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 129756331606096) (lf 16577880243) (lf 16577880243)) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 1080971125435793466) (lf 13355786375) (lf 13355786375)) (node (lf 15906218155) (lf 131955220676686) (lf 15906218155) (lf 15906218155)) (node (lf 6510321693) (lf 14496235532) (lf 6510321693) (lf 6510321693)) (lf 1007727)) (node (node (lf 44531361882121) (lf 8265006115321614434320) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001260109995) (lf 945837291984273428) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 936842186350477348) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 6107127819) (lf 9298023790048298139676) (lf 6107127819) (lf 6107127819)) (node (lf 12175328519691862294538) (lf 936856481008582724) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9298240007368016167084) (lf 115460130095146) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342685)) (node (node (lf 1008911880453062800) (lf 113261241024556) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973368901) (lf 8707529810309797806088) (lf 5973368901) (lf 5973368901)) (node (lf 2023667) (lf 134156257230956) (lf 2023667) (lf 2023667)) (lf 878294296783290396))) (node (node (node (lf 9740061028098951421958) (lf 16913031292) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 32439150206995) (lf 8265123247394833252438) (lf 32439150206995) (lf 32439150206995)) (node (lf 106389051217826615441096736) (lf 1062977062656868364) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 9445859000902036996286)) (node (node (lf 3422773267) (lf 864783491727163416) (lf 3422773267) (lf 3422773267)) (node (lf 1135012671697289372) (lf 114355585286180) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 62129454243881) (lf 891810587452260388) (lf 62129454243881) (lf 62129454243881)) (lf 3440943)) (node (node (lf 10478164982626875818004) (lf 7600833269868454576168) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15839346884) (lf 108858027245638) (lf 15839346884) (lf 15839346884)) (node (lf 16040714415) (lf 115460666966066) (lf 16040714415) (lf 16040714415)) (lf 3342697)) (node (node (lf 1368103) (lf 102266258800686) (lf 1368103) (lf 1368103)) (node (lf 6241689621) (lf 111059801817096) (lf 6241689621) (lf 6241689621)) (node (lf 2105589) (lf 9002983993249698086980) (lf 2105589) (lf 2105589)) (lf 837761900606865448)))) (node (node (node (node (lf 1204363) (lf 11677491246) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 1008926169741606964) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510288983) (lf 1062924286098636808) (lf 6510288983) (lf 6510288983)) (node (lf 16846315739) (lf 1098997064119582808) (lf 16846315739) (lf 16846315739))) (node (node (lf 909820593553129611) (lf 1080987068958376032) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 65424633258023) (lf 1062954524547579912) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925351) (lf 9932865556) (lf 1925351) (lf 1925351)) (lf 3227907)) (node (node (lf 10000416900) (lf 12885426200) (lf 10000416900) (lf 10000416900)) (node (lf 581699) (lf 13154115652) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 1062968266563715108) (lf 15906726059) (lf 15906726059)) (lf 3178821)) (node (node (lf 1564833) (lf 7600923341861002149928) (lf 1564833) (lf 1564833)) (node (lf 62128917192783) (lf 122609640112210) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731804368) (lf 129755660517446) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3416479))) (node (node (node (lf 4630814725) (lf 927841589735833654) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649227) (lf 113262583201856) (lf 102816082649227) (lf 102816082649227)) (node (lf 1126021967331868874) (lf 127550328438796) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 16980599029)) (node (node (lf 9731956875) (lf 7600815242275805528080) (lf 9731956875) (lf 9731956875)) (node (lf 32439015923739) (lf 134153237331980) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 9002947938064399990804) (lf 7315693637) (lf 7315693637)) (lf 3490065)) (node (node (lf 10330320810210796666888) (lf 94568469331996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12027736550504384708614) (lf 15839256684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177963) (lf 129753513033766) (lf 16175177963) (lf 16175177963)) (lf 3178833)) (node (node (lf 2214797329) (lf 95669054717996) (lf 2214797329) (lf 2214797329)) (node (lf 1080987069898670224) (lf 9126903816) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056519836713138) (lf 127557442535506) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1080953530431176720))) (node (node (node (lf 13355901063) (lf 12885450816) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 131955757547606) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1826911) (lf 16375513100) (lf 1826911) (lf 1826911)) (lf 2105591)) (node (node (lf 10035389081661512712200) (lf 123154966773776) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12953542813) (lf 122605479362580) (lf 12953542813) (lf 12953542813)) (node (lf 6912794663) (lf 11945787428) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 12550643867) (lf 131951865233436) (lf 12550643867) (lf 12550643867)) (node (lf 14698504331) (lf 1004421477313478724) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 129753781469226) (lf 7584211023) (lf 7584211023)) (lf 3440993)) (node (node (lf 417827) (lf 131952938975276) (lf 417827) (lf 417827)) (node (lf 7852499027) (lf 801715503818375176) (lf 7852499027) (lf 7852499027)) (node (lf 16577880279) (lf 9002902918560800620594) (lf 16577880279) (lf 16577880279)) (lf 837759151358033948))) (node (node (node (lf 756683911430455428) (lf 981897981551394894) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92487031319405306755432466) (lf 8855446081551400173658) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709622460577) (lf 891794094777729044) (lf 123709622460577) (lf 123709622460577)) (lf 8657969249)) (node (node (lf 12013707411) (lf 1134999473395925016) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 122610042732580) (lf 516155) (lf 516155)) (node (lf 1621353597059760168) (lf 972885277557686308) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3424565)) (node (node (lf 10537361557) (lf 783718697629237288) (lf 10537361557) (lf 10537361557)) (node (lf 100949364644900102929465358) (lf 936859779543466058) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186217) (lf 129754318340146) (lf 70926084186217) (lf 70926084186217)) (lf 3309933)) (node (node (lf 96218610196615) (lf 123156980039726) (lf 96218610196615) (lf 96218610196615)) (node (lf 12544308438262308438036) (lf 9127559176) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 17248887001) (lf 9003074065242245660740) (lf 17248887001) (lf 17248887001)) (lf 13087604776))))) (node (node (node (node (node (lf 90119) (lf 11543085091) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 12885426228) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441748167) (lf 7969795155348894924808) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 945870277131780176) (lf 2056315) (lf 2056315))) (node (node (lf 92368641532036) (lf 1135020368882270286) (lf 92368641532036) (lf 92368641532036)) (node (lf 1089973376620322978) (lf 74773166325768) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9445746397715736690848) (lf 91269397528596) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 17249050849)) (node (node (lf 14161240211) (lf 1008900880973791256) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 129749620613156) (lf 1564855) (lf 1564855)) (node (lf 15638241449) (lf 1098987168514752548) (lf 15638241449) (lf 15638241449)) (lf 3440955)) (node (node (lf 270351) (lf 11274715176) (lf 270351) (lf 270351)) (node (lf 131405666967751) (lf 945870283775557712) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132188991568) (lf 115461874925636) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 1335348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749897) (lf 105565330604086) (lf 15637749897) (lf 15637749897)) (node (lf 15034163414) (lf 9932275724) (lf 15034163414) (lf 15034163414)) (lf 9298289549712696230074)) (node (node (lf 9887580933094851559428) (lf 79168327057424) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16577388723) (lf 778252) (lf 16577388723) (lf 16577388723)) (node (lf 1925315) (lf 7305712375291212873748) (lf 1925315) (lf 1925315)) (lf 3227913)) (node (node (lf 3691192343) (lf 14362001432) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 13960208464) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 1099005860212703268) (lf 15772246187) (lf 15772246187)) (lf 3162439)) (node (node (lf 1826971) (lf 119858042454056) (lf 1826971) (lf 1826971)) (node (lf 1513262256791076880) (lf 118753631895640) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8255332403) (lf 13556744266) (lf 8255332403) (lf 8255332403)) (lf 3408255))) (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 138551351017536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510321755) (lf 972870983906312204) (lf 6510321755) (lf 6510321755)) (lf 16980549869)) (node (node (lf 13892706443) (lf 7600833256674315042832) (lf 13892706443) (lf 13892706443)) (node (lf 12550824107) (lf 882810540257738772) (lf 12550824107) (lf 12550824107)) (node (lf 15906709733) (lf 8707836061681529323540) (lf 15906709733) (lf 15906709733)) (lf 3490073)) (node (node (lf 10330573015638421438472) (lf 1080949679992504348) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1035941177349128326) (lf 891817741525762098) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057823917) (lf 8560226090190170095654) (lf 132507057823917) (lf 132507057823917)) (lf 3359063)) (node (node (lf 6510092321) (lf 1080958476085526572) (lf 6510092321) (lf 6510092321)) (node (lf 133605092909203) (lf 666607514057605128) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549861) (lf 129756868477016) (lf 16980549861) (lf 16980549861)) (lf 105564055535640))) (node (node (node (lf 22541666164743) (lf 14362894422) (lf 22541666164743) (lf 22541666164743)) (node (lf 131403384938639) (lf 131956428636256) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843423) (lf 1098992666072973324) (lf 1843423) (lf 1843423)) (lf 2056431)) (node (node (lf 114358941237384) (lf 774704900767711256) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953428125) (lf 1564708) (lf 12953428125) (lf 12953428125)) (node (lf 16040911047) (lf 14093533220) (lf 16040911047) (lf 16040911047)) (lf 3211559)) (node (node (lf 14698111115) (lf 8855446047466539712540) (lf 14698111115) (lf 14698111115)) (node (lf 15906513099) (lf 1044942872669577284) (lf 15906513099) (lf 15906513099)) (node (lf 16175194343) (lf 8707800044979138199594) (lf 16175194343) (lf 16175194343)) (lf 3162467)) (node (node (lf 29139809902597) (lf 8265105209906579554348) (lf 29139809902597) (lf 29139809902597)) (node (lf 6241853509) (lf 91268592222216) (lf 6241853509) (lf 6241853509)) (node (lf 16577896681) (lf 9002902928456405270596) (lf 16577896681) (lf 16577896681)) (lf 963877533110681628)))) (node (node (node (node (lf 1204357) (lf 963864889196724268) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 14362001460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211661586583) (lf 9002893888271801679880) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 1098992666073071696) (lf 8389615675) (lf 8389615675))) (node (node (lf 2885902347) (lf 1080981569252753494) (lf 2885902347) (lf 2885902347)) (node (lf 29140480991253) (lf 882810539452432392) (lf 29140480991253) (lf 29140480991253)) (node (lf 942115) (lf 97866467393556) (lf 942115) (lf 942115)) (lf 17248952545)) (node (node (lf 29139004497941) (lf 105557411659800) (lf 29139004497941) (lf 29139004497941)) (node (lf 175930450911294) (lf 12819185706) (lf 175930450911294) (lf 175930450911294)) (node (lf 8255283307) (lf 114355383959588) (lf 8255283307) (lf 8255283307)) (lf 3375425)) (node (node (lf 778267) (lf 1080956277062271016) (lf 778267) (lf 778267)) (node (lf 131405532684431) (lf 114362027835472) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419347177) (lf 129755526299716) (lf 141303419347177) (lf 141303419347177)) (lf 3277173))) (node (node (node (lf 2483101701) (lf 119859854393396) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 138550679928886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133398212635) (lf 1062930883167813644) (lf 51133398212635) (lf 51133398212635)) (lf 68727329366109)) (node (node (lf 9887652997286160605188) (lf 702640710196887568) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9076653868811560468630) (lf 115461539381260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929278100447367282850) (lf 7969876226739257507860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 14429642899) (lf 16912449560) (lf 14429642899) (lf 14429642899)) (node (lf 15369543813) (lf 14496292952) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930661) (lf 107763280150566) (lf 68727060930661) (lf 68727060930661)) (lf 3162443)) (node (node (lf 1826959) (lf 8265069178910537269288) (lf 1826959) (lf 1826959)) (node (lf 14027448465) (lf 1099000919121363032) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 118761215164496) (lf 16443662547) (lf 16443662547)) (lf 756694357259911184))) (node (node (node (lf 9597689991) (lf 1008908582051905594) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 117661569302606) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241869853) (lf 13556596748) (lf 6241869853) (lf 6241869853)) (lf 1056879)) (node (node (lf 7600842263877932630150) (lf 837748699420852240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16845856939) (lf 909808494965243924) (lf 16845856939) (lf 16845856939)) (node (lf 15906676933) (lf 11140382756) (lf 15906676933) (lf 15906676933)) (lf 3522845)) (node (node (lf 6107144219) (lf 105563585773596) (lf 6107144219) (lf 6107144219)) (node (lf 12175328519692063694914) (lf 891820484734795844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 108863060230186) (lf 16980484325) (lf 16980484325)) (lf 3490139)) (node (node (lf 12953329809) (lf 8043645201829859950636) (lf 12953329809) (lf 12953329809)) (node (lf 1089990970752647314) (lf 7674512142180183867400) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896951) (lf 16375513180) (lf 7986896951) (lf 7986896951)) (lf 117660831105048))) (node (node (node (lf 79790579942186610048679940) (lf 15033983072) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664227982) (lf 8265105228598277226574) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843297) (lf 1062968266563715084) (lf 1843297) (lf 1843297)) (lf 2023615)) (node (node (lf 1204243) (lf 774711497837576216) (lf 1204243) (lf 1204243)) (node (lf 105565599924380) (lf 107758515421220) (lf 105565599924380) (lf 105565599924380)) (node (lf 15503777959) (lf 15838576676) (lf 15503777959) (lf 15503777959)) (lf 3309867)) (node (node (lf 51129505521677) (lf 6715389554328785485864) (lf 51129505521677) (lf 51129505521677)) (node (lf 13960298692) (lf 909835982755938374) (lf 13960298692) (lf 13960298692)) (node (lf 16040943791) (lf 107764085456946) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 88255274378863047984037892) (lf 864786790262145070) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973254165) (lf 97865662087176) (lf 5973254165) (lf 5973254165)) (node (lf 2023641) (lf 8560235113882099269700) (lf 2023641) (lf 2023641)) (lf 774711505823563816)))) (node (node (node (node (lf 1204359) (lf 878301994572759086) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 16912449588) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798002144061472918) (lf 945830694713180168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 1098993765584699474) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476885643) (lf 1135026963804553306) (lf 11476885643) (lf 11476885643)) (node (lf 1387172460461588500) (lf 74772965220360) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1990885) (lf 114359142055956) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 85771907383428) (lf 138546787024920) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581217) (lf 93464864456746) (lf 1581217) (lf 1581217)) (node (lf 16040960235) (lf 1098993765584617508) (lf 16040960235) (lf 16040960235)) (lf 3506497)) (node (node (lf 1319067) (lf 102265856147496) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125265038) (lf 1099000918584492112) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837160) (lf 115462009143366) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 837769597188259894) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 131953878499386) (lf 129204361732267) (lf 129204361732267)) (node (lf 138003407855819) (lf 114354578292748) (lf 138003407855819) (lf 138003407855819)) (lf 14020088513050675347548)) (node (node (lf 5301739535) (lf 6346436645261274316816) (lf 5301739535) (lf 5301739535)) (node (lf 1581225) (lf 122610042732556) (lf 1581225) (lf 1581225)) (node (lf 7047258181) (lf 7748569341049868779540) (lf 7047258181) (lf 7047258181)) (lf 3375377)) (node (node (lf 963870385950048390) (lf 92369446043676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027736550504854511682) (lf 1826908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788191944845590572) (lf 115459861659686) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359055)) (node (node (lf 2214830097) (lf 8855446054063609479208) (lf 2214830097) (lf 2214830097)) (node (lf 15101206673) (lf 1099005865245966440) (lf 15101206673) (lf 15101206673)) (node (lf 16846315731) (lf 134154378182736) (lf 16846315731) (lf 16846315731)) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 1135009371618508858) (lf 11208351879) (lf 11208351879)) (node (lf 15839109290) (lf 138552290541646) (lf 15839109290) (lf 15839109290)) (node (lf 68725987057693) (lf 753676) (lf 68725987057693) (lf 68725987057693)) (lf 1007711)) (node (node (lf 10035389073414974177288) (lf 113259361976336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 138001260109979) (lf 1004418175557320724) (lf 138001260109979) (lf 138001260109979)) (node (lf 7986815079) (lf 972870983906312228) (lf 7986815079) (lf 7986815079)) (lf 3473695)) (node (node (lf 6107389979) (lf 113260167282716) (lf 6107389979) (lf 6107389979)) (node (lf 14698537163) (lf 945863680263340100) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 118758665027626) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 303139) (lf 117659287601196) (lf 303139) (lf 303139)) (node (lf 7852466259) (lf 9002677715489687502856) (lf 7852466259) (lf 7852466259)) (node (lf 2023655) (lf 7305793456577180106802) (lf 2023655) (lf 2023655)) (lf 878296495806578716))) (node (node (node (lf 9740061028098951421956) (lf 963883580894396494) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 32439284424723) (lf 9298140915524447191126) (lf 32439284424723) (lf 32439284424723)) (node (lf 106390194929471084095537184) (lf 765693303332306964) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658067569)) (node (node (lf 5570453523) (lf 11274616856) (lf 5570453523) (lf 5570453523)) (node (lf 138550948757660) (lf 115455096930340) (lf 138550948757660) (lf 138550948757660)) (node (lf 1621357445551800420) (lf 972875381952888868) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3457327)) (node (node (lf 10478164982626875817996) (lf 7895981175048344272936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15839396036) (lf 1044943972181205062) (lf 15839396036) (lf 15839396036)) (node (lf 8855513644349823500462) (lf 118759201898546) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861)) (node (node (lf 30239724216359) (lf 105564793733166) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852498965) (lf 114358336749576) (lf 7852498965) (lf 7852498965)) (node (lf 16443580633) (lf 1044942872669552708) (lf 16443580633) (lf 16443580633)) (lf 11274616867)))) (node (node (node (node (lf 1335435) (lf 13087653934) (lf 1335435) (lf 1335435)) (node (lf 1333088032240467976) (lf 1080983764853276724) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5973401625) (lf 1098953083654471688) (lf 5973401625) (lf 5973401625)) (node (lf 16846315707) (lf 8707908156658962727000) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944059559947) (lf 1135030264486920288) (lf 15944059559947) (lf 15944059559947)) (node (lf 11437512784544503578646) (lf 1062924286098661384) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990887) (lf 127553281785876) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 85771907383428) (lf 981890277923356696) (lf 85771907383428) (lf 85771907383428)) (node (lf 614467) (lf 13289119814) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1098997064119549988) (lf 16040943819) (lf 16040943819)) (lf 3195205)) (node (node (lf 1826977) (lf 8265006128515753967656) (lf 1826977) (lf 1826977)) (node (lf 53331750412305) (lf 1044950569250971730) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011597586640) (lf 134153707094086) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 927848737836482614) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 117660629778496) (lf 129205167055019) (lf 129205167055019)) (node (lf 999919527894007962) (lf 129749620129804) (lf 999919527894007962) (lf 999919527894007962)) (lf 16980599021)) (node (node (lf 9731956871) (lf 8264898028930557345808) (lf 9731956871) (lf 9731956871)) (node (lf 67623924949035) (lf 81370236092436) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 7969939277134040809492) (lf 7315693605) (lf 7315693605)) (lf 3522833)) (node (node (lf 84628054144109948558278664) (lf 95667980976156) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 98531217821735768159698950) (lf 15838576735) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484331) (lf 134151559610406) (lf 16980484331) (lf 16980484331)) (lf 3211601)) (node (node (lf 4362346521) (lf 8264925065921484406828) (lf 4362346521) (lf 4362346521)) (node (lf 6107619411) (lf 882780298318807048) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 129756465823826) (lf 2007157) (lf 2007157)) (lf 1134996725959720976))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 138552827412566) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794719) (lf 936846584397053964) (lf 794719) (lf 794719)) (lf 2105583)) (node (node (lf 114908697059465) (lf 131951059927056) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980123835) (lf 1044916484390510612) (lf 16980123835) (lf 16980123835)) (node (lf 16040927463) (lf 13153894436) (lf 16040927463) (lf 16040927463)) (lf 3227941)) (node (node (lf 14698127515) (lf 138548935098396) (lf 14698127515) (lf 14698127515)) (node (lf 15772246155) (lf 107764958068804) (lf 15772246155) (lf 15772246155)) (node (lf 7584210991) (lf 134151828045866) (lf 7584210991) (lf 7584210991)) (lf 3473761)) (node (node (lf 1368227) (lf 138550008840236) (lf 1368227) (lf 1368227)) (node (lf 6241804309) (lf 882780298319003656) (lf 6241804309) (lf 6241804309)) (node (lf 16577880247) (lf 7969930286427460468786) (lf 16577880247) (lf 16577880247)) (lf 10940022812))) (node (node (node (lf 79174032212100) (lf 1008919577168183374) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816619585683) (lf 9298167939321234718810) (lf 102816619585683) (lf 102816619585683)) (node (lf 1153045214564909264) (lf 936830091722522644) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 8657969217)) (node (node (lf 14161191059) (lf 94561490010136) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 6376095780) (lf 516151) (lf 516151)) (node (lf 1621357445551783976) (lf 107758314094628) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3424567)) (node (node (lf 10805813397) (lf 95668786282536) (lf 10805813397) (lf 10805813397)) (node (lf 100949364644900102929432590) (lf 945866978798223434) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 134152364916786) (lf 62129722695761) (lf 62129722695761)) (lf 3342701)) (node (node (lf 127005338443943) (lf 138550143057966) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (node (lf 2105577) (lf 7969903275824812474438) (lf 2105577) (lf 2105577)) (lf 1008898686447255592))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11544059948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427527) (lf 1008911876090232884) (lf 127005338427527) (lf 127005338427527)) (node (lf 135804250415315) (lf 9002812823478508863496) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615731) (lf 8560235120479169036368) (lf 8389615731) (lf 8389615731))) (node (node (lf 1138699) (lf 981902377450422358) (lf 1138699) (lf 1138699)) (node (lf 1089971177395601554) (lf 860280996443275272) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 876645) (lf 93468420816916) (lf 876645) (lf 876645)) (lf 2105585)) (node (node (lf 14161436819) (lf 11677319192) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 12819152934) (lf 1564847) (lf 1564847)) (node (lf 16175145129) (lf 972888576092618788) (lf 16175145129) (lf 16175145129)) (lf 3506491)) (node (node (lf 778273) (lf 963862685005807656) (lf 778273) (lf 778273)) (node (lf 131405666967695) (lf 945870277333106768) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 118760409858116) (lf 132507192107241) (lf 132507192107241)) (lf 3482023))) (node (node (node (lf 1089541) (lf 548916) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 117659958689846) (lf 127554691580040) (lf 127554691580040)) (node (lf 1794139) (lf 936830091722391564) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 9887652990688889487364) (lf 864770297587499024) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282290327) (lf 107764957872140) (lf 12282290327) (lf 12282290327)) (node (lf 1925283) (lf 7969795161945964691476) (lf 1925283) (lf 1925283)) (lf 3293449)) (node (node (lf 5838675991) (lf 14630469656) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 13959422032) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 1099008059235991588) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591)) (node (node (lf 1237135) (lf 123156577386536) (lf 1237135) (lf 1237135)) (node (lf 1513271052884099088) (lf 122610042765400) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7718199347) (lf 127556905664586) (lf 7718199347) (lf 7718199347)) (lf 3506559))) (node (node (node (lf 2617319431) (lf 927843788759089210) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 8265123235300205346880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057755) (lf 93464662720524) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606975724)) (node (node (lf 11745222791) (lf 8264916043329066860560) (lf 11745222791) (lf 11745222791)) (node (lf 12550824091) (lf 882786897200971796) (lf 12550824091) (lf 12550824091)) (node (lf 16443580645) (lf 9002983966861419020308) (lf 16443580645) (lf 16443580645)) (lf 3375389)) (node (node (lf 1269787) (lf 1134992876326256668) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 1044940128856637490) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980517101) (lf 1062940778773053478) (lf 16980517101) (lf 16980517101)) (lf 3408215)) (node (node (lf 10805813393) (lf 100067101294636) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970954113218) (lf 81372987424776) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138554908754148) (lf 134154915053656) (lf 138554908754148) (lf 138554908754148)) (lf 1335320))) (node (node (node (lf 13745036271621) (lf 14631067738) (lf 13745036271621) (lf 13745036271621)) (node (lf 855780147877691534) (lf 138553498501216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827035) (lf 115454895603724) (lf 1827035) (lf 1827035)) (lf 2056415)) (node (node (lf 114359947894926) (lf 864776894657298456) (lf 114359947894926) (lf 114359947894926)) (node (lf 16980123821) (lf 778276) (lf 16980123821) (lf 16980123821)) (node (lf 16040911015) (lf 14496235556) (lf 16040911015) (lf 16040911015)) (lf 3424553)) (node (node (lf 14698373275) (lf 9298167905236374257692) (lf 14698373275) (lf 14698373275)) (node (lf 15906463941) (lf 1062957271447494724) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 9002956957358282653738) (lf 16175194319) (lf 16175194319)) (lf 3195235)) (node (node (lf 55528894308389) (lf 8265123224305089069100) (lf 55528894308389) (lf 55528894308389)) (node (lf 7852499033) (lf 6567788562548890320904) (lf 7852499033) (lf 7852499033)) (node (lf 16577896665) (lf 7969930296323065118788) (lf 16577896665) (lf 16577896665)) (lf 981874339434151964)))) (node (node (node (node (lf 1335429) (lf 981879287706239020) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 14630469684) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061571270) (lf 7969903241739952013320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255332411) (lf 972892974407680082) (lf 8255332411) (lf 8255332411))) (node (node (lf 5033517067) (lf 1135024764781297750) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412517) (lf 882780300131205128) (lf 64324987412517) (lf 64324987412517)) (node (lf 106994141370981130044981282) (lf 107762072190996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17248952513)) (node (node (lf 1946361877) (lf 426008) (lf 1946361877) (lf 1946361877)) (node (lf 1441222253865320480) (lf 882810541734133802) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315742795) (lf 1062963868517138468) (lf 7315742795) (lf 7315742795)) (lf 3408193)) (node (node (lf 188431) (lf 1134999473396023336) (lf 188431) (lf 188431)) (node (lf 8781650092566125297862) (lf 114355585384528) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856721) (lf 134153572876356) (lf 132507057856721) (lf 132507057856721)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 131952334995508) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 8265123229802647207990) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 67626072694811) (lf 294924) (lf 67626072694811) (lf 67626072694811)) (lf 14020102025499227619436)) (node (node (lf 1171471) (lf 7084252365015470014480) (lf 1171471) (lf 1171471)) (node (lf 12953510057) (lf 115455096930316) (lf 12953510057) (lf 12953510057)) (node (lf 1876069) (lf 882786896999645204) (lf 1876069) (lf 1876069)) (lf 3260685)) (node (node (lf 12282159239) (lf 1008923970718318616) (lf 12282159239) (lf 12282159239)) (node (lf 125357547602052) (lf 14967046232) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930605) (lf 108862791794726) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 8191210140627507527822) (lf 8855364989270316662824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 123709085573265) (lf 127550328922204) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 13959397456) (lf 16443662515) (lf 16443662515)) (lf 774708755769425936))) (node (node (node (lf 10134560903) (lf 1008913531397734458) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 119860592590926) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718605853) (lf 13959299084) (lf 68725718605853) (lf 68725718605853)) (lf 1056863)) (node (node (lf 1187857) (lf 9664102416) (lf 1187857) (lf 1187857)) (node (lf 16845856923) (lf 936853735786283028) (lf 16845856923) (lf 16845856923)) (node (lf 16443547845) (lf 11408850980) (lf 16443547845) (lf 16443547845)) (lf 3359007)) (node (node (lf 3959644179) (lf 8043645193033766928412) (lf 3959644179) (lf 3959644179)) (node (lf 12175256455500754599946) (lf 909834889686761540) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 111062083518506) (lf 15906676909) (lf 15906676909)) (lf 3178845)) (node (node (lf 15100813457) (lf 8265006130714777223212) (lf 15100813457) (lf 15100813457)) (node (lf 8929206034056095482002) (lf 7748299118475156291592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 129757942218856) (lf 7986798647) (lf 7986798647)) (lf 123156241842200))) (node (node (node (lf 9740061023700435124228) (lf 16107462768) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 9298140911126400680014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555800657) (lf 129749620588556) (lf 53332555800657) (lf 53332555800657)) (lf 1958111)) (node (node (lf 3422724115) (lf 92362466721816) (lf 3422724115) (lf 3422724115)) (node (lf 138551351525548) (lf 108858027065380) (lf 138551351525548) (lf 138551351525548)) (node (lf 9076870068535266164902) (lf 16375513124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326251)) (node (node (lf 51129237020685) (lf 7084324435803647606824) (lf 51129237020685) (lf 51129237020685)) (node (lf 129756332376260) (lf 936857586962661446) (lf 129756332376260) (lf 129756332376260)) (node (lf 16040911055) (lf 111062620389426) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 88255274414891845003001860) (lf 11677368366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7852466197) (lf 107761266884616) (lf 7852466197) (lf 7852466197)) (node (lf 17248985321) (lf 9002956971651933814852) (lf 17248985321) (lf 17248985321)) (lf 92369915904040)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1008919572671742004) (lf 57727112241189) (lf 57727112241189)) (node (lf 9076798001593970114710) (lf 9002956938666584981512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 9003056058540317540434) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 1135026965952036954) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 74773166784520) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 115458653700116) (lf 1876163) (lf 1876163)) (lf 3195139)) (node (node (lf 85771907383428) (lf 12214255640) (lf 85771907383428) (lf 85771907383428)) (node (lf 2105537) (lf 12819251250) (lf 2105537) (lf 2105537)) (node (lf 16846266603) (lf 118753430536228) (lf 16846266603) (lf 16846266603)) (lf 3522881)) (node (node (lf 1319063) (lf 8264979106917989695528) (lf 1319063) (lf 1319063)) (node (lf 8781650092016033906830) (lf 1004421478253002834) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1085498367919587536) (lf 118760544075846) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3375485))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 138550948364346) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410684874907) (lf 118753161674764) (lf 120410684874907) (lf 120410684874907)) (lf 14020102025498824900700)) (node (node (lf 3154239499) (lf 756683905725431824) (lf 3154239499) (lf 3154239499)) (node (lf 12886393000) (lf 6376095756) (lf 12886393000) (lf 12886393000)) (node (lf 7047258149) (lf 7969930269934786052116) (lf 7047258149) (lf 7047258149)) (lf 3440913)) (node (node (lf 48929945329673) (lf 8264898035527627112476) (lf 48929945329673) (lf 48929945329673)) (node (lf 12027664488512300269574) (lf 15570821224) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314358828) (lf 118758396592166) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3457359)) (node (node (lf 4362346525) (lf 9298167911833444024360) (lf 4362346525) (lf 4362346525)) (node (lf 16174948497) (lf 666607512983797768) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 118761349382226) (lf 16846315699) (lf 16846315699)) (lf 927831143100301328))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 119861129461846) (lf 1433647) (lf 1433647)) (node (lf 8389369885) (lf 15570108428) (lf 8389369885) (lf 8389369885)) (lf 115457138689183988937637950)) (node (node (lf 10035389081661512728588) (lf 117657408552976) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9224227823600260169882) (lf 972858889748545556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 93464662720548) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 10537361555) (lf 119857237147676) (lf 10537361555) (lf 10537361555)) (node (lf 13893197963) (lf 1004418178778546244) (lf 13893197963) (lf 13893197963)) (node (lf 7584211051) (lf 11409260586) (lf 7584211051) (lf 7584211051)) (lf 3375457)) (node (node (lf 319523) (lf 119858310889516) (lf 319523) (lf 319523)) (node (lf 5973368853) (lf 747672307484622856) (lf 5973368853) (lf 5973368853)) (node (lf 2023639) (lf 882803389674061874) (lf 2023639) (lf 2023639)) (lf 107212853116956))) (node (node (node (lf 92918464454791) (lf 963883583041880142) (lf 92918464454791) (lf 92918464454791)) (node (lf 63225878437907) (lf 8855446079352376918102) (lf 63225878437907) (lf 63225878437907)) (node (lf 106390194929471084095471648) (lf 9932406804) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8658067553)) (node (node (lf 10134659219) (lf 963862685005709336) (lf 10134659219) (lf 10134659219)) (node (lf 138551351410844) (lf 122609640030244) (lf 138551351410844) (lf 138551351410844)) (node (lf 13282160193960349040680) (lf 1044932977064558628) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162419)) (node (node (lf 10478164980977407000588) (lf 8264916056523206393896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1695823) (lf 1098987173548294214) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 11946131506) (lf 1974385) (lf 1974385)) (lf 3195245)) (node (node (lf 88859811120682653817520134) (lf 113261375242286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852302357) (lf 115457848393736) (lf 7852302357) (lf 7852302357)) (node (lf 2007273) (lf 1098986069003305028) (lf 2007273) (lf 2007273)) (lf 11275624488)))) (node (node (node (node (lf 1597579) (lf 963877534318641198) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 1080987063388209204) (lf 11342766217) (lf 11342766217)) (node (lf 53332287348761) (lf 8707908112678497615880) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 1099005860212703324) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944059559941) (lf 1135039058432458864) (lf 15944059559941) (lf 15944059559941)) (node (lf 11437512784544503480342) (lf 81370235961356) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 10470203524) (lf 1008911876090232856) (lf 10470203524) (lf 10470203524)) (node (lf 680003) (lf 13288333382) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 129749620588580) (lf 16040943787) (lf 16040943787)) (lf 3227973)) (node (node (lf 1269911) (lf 8855301938875533361192) (lf 1269911) (lf 1269911)) (node (lf 62127843434513) (lf 1062964968028889170) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 114362765934666) (lf 1990771) (lf 1990771)) (lf 3539325))) (node (node (node (lf 13221568645) (lf 1008906383028650038) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 119859653066816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1126021967331868826) (lf 134148203511820) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304224719085)) (node (node (lf 11745239183) (lf 8855193839290336739344) (lf 11745239183) (lf 11745239183)) (node (lf 11585104751532957909034) (lf 12819005460) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852564549) (lf 945837291782946836) (lf 7852564549) (lf 7852564549)) (lf 3375385)) (node (node (lf 10330573015638421454868) (lf 864776894657495068) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 127008023109831) (lf 16376127604) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726061) (lf 7453367402570055188518) (lf 15906726061) (lf 15906726061)) (lf 3244369)) (node (node (lf 6509830169) (lf 819749693805723692) (lf 6509830169) (lf 6509830169)) (node (lf 63227757748243) (lf 972852292208394248) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389566517) (lf 134154512400466) (lf 8389566517) (lf 8389566517)) (lf 3489947672))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 123159932829786) (lf 96218744414351) (lf 96218744414351)) (node (lf 778331) (lf 1062957271447273484) (lf 778331) (lf 778331)) (lf 2105567)) (node (node (lf 114909770817673) (lf 138548129792016) (lf 114909770817673) (lf 114909770817673)) (node (lf 12550774941) (lf 1062930883168428052) (lf 12550774941) (lf 12550774941)) (node (lf 16577798375) (lf 13288128548) (lf 16577798375) (lf 16577798375)) (lf 3260709)) (node (node (lf 12550627475) (lf 8043708243428550230044) (lf 12550627475) (lf 12550627475)) (node (lf 129207314800843) (lf 107758515617860) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 9002812842170206535722) (lf 7449927727) (lf 7449927727)) (lf 3490145)) (node (node (lf 1400995) (lf 8265069181109560524844) (lf 1400995) (lf 1400995)) (node (lf 7852417093) (lf 74772964999176) (lf 7852417093) (lf 7852417093)) (node (lf 16577781975) (lf 9002983983354093436978) (lf 16577781975) (lf 16577781975)) (lf 13087506460))) (node (node (node (lf 756683911430455428) (lf 1008919579315667022) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133603213631667) (lf 105013293342740) (lf 133603213631667) (lf 133603213631667)) (node (lf 1013431976446263456) (lf 972858889278357524) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 8657838145)) (node (node (lf 12013723795) (lf 864785690750451736) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 14966030372) (lf 516143) (lf 516143)) (node (lf 16175145191) (lf 1044942872669356068) (lf 16175145191) (lf 16175145191)) (lf 3506487)) (node (node (lf 87971467575444) (lf 819747494782468136) (lf 87971467575444) (lf 87971467575444)) (node (lf 114912858300615) (lf 972888576562495562) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992464) (lf 108864805060676) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3285391)) (node (node (lf 100616656707719) (lf 8265069182209072152622) (lf 100616656707719) (lf 100616656707719)) (node (lf 48934106587207) (lf 129751499767816) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105561) (lf 7748569368537659473990) (lf 2105561) (lf 2105561)) (lf 94568939159596))))))
set_option maxRecDepth 524288 in
private def p28288 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc741a9434d863a0d3223ac45d08e911ce22e84729c470fb4711432f86420cba08cc46702313c060ee8f009a230c9c6884ed383863b4a189c67f06253b560e68ed49d8b16e47624e75897a39d279bc1cb090139ee0298e7a9cd707847354ea385f63a8a749c31b1d25047e183811e9e6b13247234269860e09a2137c30704dd0e5e2358396847f077c11f424383be090a120c1df048110ee233843a86c30c941b04e3583c238d21c8c46b07210e3e235838e872b11ac1ca42ad860a0ab21e3c327078d0b5e18182d6841f0774107420b83ba082a108c1dd042109160ef82449c5f0244717428383c20a0a143c1e1050d0f3e19383ce87930c9c1e4420983ba08221a3c323068d105e2348416882b11a420a441388d2104a145c1e105150a160f0828485130784144424783be091a1a4c32306910d16191834486830c8c1a0434386460d0a1e6c3270799103e234840e882311a4208444388ce110a21fc467087d10f6233843c8883119c220447f88ca11fa23ec46508f9120e23284829dff0c9c77f4eed83be3bb2733c4691ccd3a6e0f08e9a8a6707742994f338ad2166a798c13f1e5f1d6c361c7910d8509ae104820f09ce09aa796ccef1e5718b46744f2980d62ffa793c1ad0ce53c9613380c7017e01ea368c6d103251b9e3c886e69e47010408a46fd8f221bf2790c055035d3c7e2b485949e3b19cc13281ae9e37031c06180249e33127c00c820c995b32b41ea83ef07d632aa656cf1907c60f7c6564f19997a0fdc6f443cb864e0f2a78bc307017e047a78ac14b02e53c4e0dc876302e61b3638c86cc9e0b07147824f1182aa18441de843088f3117423c432f807e0cba787c5650ac612b2786c45d0372114c23a4f0b996237cc1eb8dee9e13196c3318646879716e41e54f079b1e32841f08dbe8797041c1e54f0588ba19fc23a8ea706213c0e2888089091e08b43b586ef8e161bba688c0fd079933ee77e8f0095ff2bfc1ec83d119f52bfe68883e519f12bee57f8af707a22bea780c051041d3bfe2338469078d3bf627584e70ce509e60ed82789df70c9c07e83ca9d3f1a0c74f4ef9864e0f2a77bc7710d4f1d543534ef5807a0202779c32309c20d12778c1dd09c6082a72ac0b305fa157433d83a11d52160c378ce550de13bbe059825c9ddb149404c82449dd7071c073426d860e09b2774c4b509f53b9e1348ee58ae215b42564ee383b202241174ee186c20e041ba4e7f8a2207640448e7f045e393e37486aa983b0c0c2d585af05ad305618e85131c9e0764047822e8e431d543904c0b982a30741ef8c0a9dbf3b7c1fa83dd182d3b7e60a83e318393b7624d849d0c4938de2768e369db7044c0b94ed98d220ed42414ed78aba0bfc059825a8f071e643cd87829dab02fc073430f8cf20c3a769c45d0cf60e8423b4ed1863212ec1954e7f811239fa767c6e90db13b3675986810ce5121634884849d9717ac2fe86728def023c11640eb8f261bda072c0eb03320392242c46503a21212764c0c101c537ee76484c1097a37ea764cd010972340a763ccdd042a34b2762c107079d0a7617e829c9d871a8c38e431385f20c4a760c02f06553afe191805701960d2275ec70d1d771e8c3784eb998ee08546424eb78eb23ad63cd86c89d67185430984ac9d63338c699821517e93abe28e8574841b07741064e3783ba38da756c1cd01d53aae2ae85829d5315740fa825c872711ac06583929d4f1c543afc7610ebd3a9617e8313838a0c4a751c61102aa0b02750c3030c423a7e2b18672890311942404e9d88ce0c0c31186729d3716e408382869d3302fc74bc1cd01c139e62478e790a693a5625b81ee9d27136c025833a9d2307b4747c06f0db61a8e3ca86a29d1b15a42cc4e8b8c3219ca744c6830c8d3a1e3bc86dc9d0b185c3234e83843607b2740c62d0a6939fe01480d3014d39f634a871a9cf7125c24883449cf31dd43c987649cef033c03e4e7583aa00cc12881f09ce715f428785309ce30b2c0d747798f1e1de2396c72d0f261c6a737c013001601f2736c72d0f261b62735c5b70c460a22734c4c1052607c2733c5e30266104a2f7c5e50bde19ca732c3ab0ace166208fc56904d9046630b843e810b047c00681188107021400480828a6f1194242453389c608841538059041d121e29b84870a65167672e81148b2f165c32e859c9cc7143c29a4e61895a15d42d586729cbf122427c4e5d81f203dc0d743938ae60e4a72dc30704d539662358573072d38ae0f08e2a9caf11ac1c947298eaa1ca272ac7a30f011c963c9872c8d2b1a543924e538e4a1e4c3b646e98f261ba2728c7270e5d1dbe27d86998d321dba393c6990e4d393e1a88e4d8d3e1bb2725c5351c931cb43c987748e6319d42c146e58f2a1b92133c30704cd1a7e34f87309c8f0c841974e4589b213ea721c0fd0239390606d8e3f8eba1ae63c386b8825f04b40988024825704bc09580249c7b185c0ae843e9c7702cc06c4e398b3213142cd4e3780ba083a188c2f9062138d607d82869c6701dc03c80249ab7310c1288d5a9c6330bc676824f199d38be0ee825f047d38b61288c5a9c5703ec2d782869c53077400c849f042107b60ea81ec9c4f077424e827f0421389602a8059035d388e1e983e5197d2ede7118bb7005200b46114bb79c462f140198bb69c4700ac01880371771) (q (ReplayFast.packedGroup 6 0x8ac30881551ec2409e16190258e061c3a7f0cfe10655408e28d8242a043070476b867d1d761c341884edb829a113476d4fc58cea070c1d084511f89407e0da83a10cf6114c7e2501d816a06d41ce901b9f5e38fe71f80d6a01f403c0b0828283ef011c0fb50018ae6400280cc267202f069c156500f9d36403c14250158a460912809c10d036605ca7f9cff302e540461478c00a01f16dc21f500d807a01f239bc7370eb93a8e1388ea2a01709c4160500981f60a0a803c13308293cfe33b8f3ea00b0c9c192843ca00719941365001819609b27ffc5d105393ff61ad8ffb82ca1102734c03d1cd201f27fcc3551ff133262df811319913d2e7a580d89ff3196432e8ff788823fd60d08e569fe71b2c38346cf8d861b3a7f8c6cd0c611b2622a86c89fdf08cc72d4fed829a10c27f5c1a10881123e34c848e8d3f0df41bd84d70d3e0d4a7f4c4ed00ba0d1a7f3c14f05813f961188f4781963d1a7f1c6b30e4509e61178047000f001c376410b821609e27f0c4fb1fbf1a6438e4fdd807a3c0c0124f3d9e7a11d27edc6c30e220c427e4c5251cad3dde30b8f769e1b06e4210810f1f923c32753c1c51d4d3f6607d811a8f3f090c11f85250f3d3f5e34881d109053f5603580d89fa70c440ba8fd18d961c527e7c6851ef53a7e3468e9e82b3055c0ac8e329f57052c7d54fcd82ae05640124fcb88f23f2679781449f77157405987570eba3aec35c87851dae3eec06b4fc78d661df27e2ceab1da53f0e2ed86729f8315841bd4fbf8b6619ca7dec56104b53eee12785809f7313ec7dbc6990db51b5638a875f08f11a7e34f86d49f6b014c03e4fb38a46091a777c0b30aba3bba7d8c0b301ad3ebe22a8fad8cee11da755c75d0f0a1ae43ab8ebb01661574755878f043203627d5c60d05853ea628d82409f4f133c7234fa58d1a3dea7d1c6791f430c443198f9f8efe1c3a7cec15d1eed3d367a685809f3711e479781429f330d2c1bd4f878cfa3e1a7cbc6851ea93e56133826d0ada09127c9c6e30e4538ee71f84788b9f3aec35a455f8c46110a13cc14902e503be2a5859681d718340a582fb08aa19dc0dc845d0eae1d643808eb50efe0b0c160817302ea18cc3188e3b011214442d080ef0a621dd437480eb0eca08b413c85cf0abe1d9a7c8c3a11d4d3e3e3468f549ebb156c7ae4f8d86223d9406b42818c3a057c14082d69f1715747c34f898462396a7c3cf691f0b3d5c2c04f838e921b1a3cfc16708811b36366879e988b31141288d689f0302fc7754f7f80a208327bec35508793cfe79f84769ef7072c2414f7982ba1102071c1a101c510ce0a6844f0c1610ca7bbc35508813dd625e82511cea3dce74385349ee30d5c04d4f6f86aa0e4a7b6c0c101cd3dae0b386230881193608781728b0b19a420a457f8b0a19342bf4f69836e3d9e33e83109ecb1aec38a4f63817e396a7b0c67f06213d7e05f8f489d4f19fc1888ea708ed3d7605a837a9eb71e142c14f598c2e11027abc7170f153d560e783b509053d367a684789ea71b1438a4f51829a182c1de84309e9f11dc7a6c75f0f113d2e39a86b49e9315a472d4f478ae6396a7a2c56104b93d0e1da85369e83182c21847838f0618ca79fc6331e7b1dfc3ac4f3b9da63c7671f80d89e2308646754f0b8e421b52377c6ef0dad3c0e026804f035d39061d08e411da51da60c987689ddf035c2c086bd8d7a1e2a773c56707293b86009807a9db302d406c4ec199ba12fc6774ea587be323a74fc54b1d193a562b482688e131c243b14e81820e16e41444e7f801239a600a811c9c7718c425c863299f70c1c78e4c1583b23c0a3d3c3251dc109ae0ee826a8f4b0c1c77347a383ba33ea3d0ccad1e151e6e25c8e808f33117c7884795849e39fa3c9c6151d3d1e460478c148f1f0bfc777478d88ca3b62187c2f9061d1e1e18c8ec08def144c37b4761806e39a23aac1d51d291d3633f8ea483d307540f4425b85fe096a117c1d9045d08b60ec822c8e33070471d447788ba11da19ac31b06690cee18d833a853f0bf414f41f783ae07da12ec2ff04b9096617f825886a30c741a842bf85f60afa0f7c1d503dd07ae0ea81ea83e307540f8427b83b609ea186c2f906190c2e17c830a86570c64195433786360cda19cc31b06710cf618d833c8867117c219437b88c60dea38bc7190e2d1c2638c87088d7b1c6435e41938ec2064a365c7610d951ce63b087388e171d843a646bb8ec21aea362c7610d891b8e38586e28d671c2c35946a98e161aa237cc70b0df1001e3aa80068e831d543a046b18eaa1ac23c2c7870f091cde3c387368deb1e1c37a47438f221d0a37dc7910df51dfe3cd87988e971e6c3a547038f361c0a3b3c7a30ecd1a763d1869c8e931e8c3a447458f461d1239ac7a30e691c063d187008ed71dfc3c647518efe1d4239fc78f0e7d1ab63c786ac8e7b1e5439e47658f261d92349c7930d25195e3d286568ed31e9c32b47678f42195a247c767091d1d963b2848e8daf1dac24746d58ed2123a0c9c6d703251b4e36a81928d9f1b4c0c9469d8d9e064a003c69d000d1a6e34d80068d2f1a5c00346938d26001a364c1b908ba11dc3ac879b0d92052c0b987990c1a18c43ab87a30e020a441604f3986fe0dd2160c2fb05810b0e17d82c28863117c218440388c2100a1bec46306f90d3e18e834e86a7) (ReplayFast.packedGroup 6 0x11a421250d99f3e18ba86bc04102353ef605c8fbca1ab151c1dd50d388d2119c2228a74a1a319f42ad81c1073e3d6e7ad83108d371ab434d50cf8cfa0c327adcf5b0e25432e7cf8630a19301440405089a1121dc285cc46908ce42aa857c5ad1dfd42ae07e83c89d8b0c9c76250a7852607ba845c053068541f633b8636a0831a1479b4fa18cf2182c7d04fa587663e927efd04112a93a2e3418e8a9eab3f7c27c40e3832a038a5edc6891ea92f265e4828f05222f125e4cbc905262f6a81ec08b0a1e429a81ac2c505420a0a7e9c61708753ba624e820e954f12c45538fb703d93b8e06980ac9c97022c0534e298bae10925dec2c505112de60458b78970b135c024833896f3143c1a84b6f8a22093c7714b5d8542083a372c6e50d2d2d2e15082869693178c81e4b1d807607c2589c08b0a1e392c1a84b11806600b45de4b0f836e3f4a583c4cb0b8d1be609b80708daf144429a427b84f61be436b4acf86060c1484c4ac580360a0a54dc303060a4022546c25103d92a1e743853095032c1c8578a8715022c72543d0c915ca2c1c109821b15352a068648a8721162d2457284b703da1b6437086dd0db61c9435887790d322a9c543908b15022d2457290c9096e2a8c592836316422a345984aa789ae2a862be84f8951b398c2879034950f2cec55181ab15020da41b3908b16922b9486484b7160e42bc18283071c5207740d18a8720de014401f821303da1b6437087250d622a3404d8025161a022484a8aa116de2de4567851301fa0d4c5c283509543022458390af163a433c5904a8d960e094c5a14a8795020da48458b4915ca432425b8303060e2a2410d90b903da1b8435890c1014e2a1c0438ee8950f422c5a48ae5219212dc58390af15422c445438b130092086c0698e909503422c5a48ae5219212dc58390af1502086c0f686e10db61c8434c90cb16962a2e26b84fa95032d2457290c9096e2c1c1818305060e2a9c0f68a8b04260824105906f1502004c24d8a8d048e0cac54387230e3e144404486b30ef241f2553cb4915ca432425b86e10e420cac37086b1160e2a9c5468b0f00a2029c05580cf16ba05bc8068ac4953741bc5444a8b95ca432425b90ab160e07b40f88213151641bc54d50cf8a260de41a8508ba1162b925a4cae500662a8a540cb491501433637a81eca1972b94016832aa19342ac59b50bd81d223523bbd0bf0eed394672883508ddb1bb43589094a1572c1c182830704423bc2845cb0704922d0c586824b154541de2d68ef8969f18b48544b0f8112022c58790bd169d3ba628d8246976b422c0f64b638e3a1a647744b4386060c141838241215608fa580c6a716852bae58084b7096a2baa580cb6309862c025b4c03b219207ba5a1c04900e12a2e8638a8b15d62d0c865828d16d22b14265864517692a2e5458ae4968f16b477d4a8ba19a2a2c1468b47099619145da8abe814702240514bb5860a0c1c2e3849d04222dde004801502352d2610f906e968f2d1401d90af16ee2ed426b8fe0968b084c8384a8ba18e42bc5a48b45168e41dc109821b20de2a2a83bd077007643240f6507786060c041249076a19b431c1478b16a1972bac1478b42a1931b6c34c9082a16f0c0c18283070412082c00a90b6a18f0c0c1828307218b0a14141849d218700541084b4586060c145a2909916ed430604480a6a17f1a6427c50bd86060c1c85dc5250132091a247c48f09f52e362898350970b0de45c6842917092b3e5c6816f159d42e60698b24a16f127414550b5896e3ee43aa50b389820a3c0f750b188c602e40c950af860a0c1c856c4ed00ba0842855c49b00260842854c4bd03e23a1c7315035811640d405550a78db21b8436e87250d621de41a880a7073e14c236fc08b0dbd429626b8334a147014c1a3476b811e144c1a946df8dc21ac405545c18dbe1dac2e050a1820e16e4145509f80823cd20f4c1e90deb424405346d38dea1b4a84ec303060e3ea284dc3b701cd42662d78284a12f3f1c0555095811202aa849c01b0235424635686dca11f01047d3508d83de422e37090898e420caa843c03d20fd421626b80490675420e26b8ee8a103101477d507f81fa046a83ec303060214d4055862702d60bc283dc0411c8d41e6267832ea0ef1914177507589920cba839c5ad1a2141c61828301056d41be182830720db01441044ee78aba16021d8c3b11dcd41ae17d860d0ecd41a633e8f8d83823e3246ad06911aa29441cf88da91ab0e841cd88d4a0d32374529839d14c9419e24e834520c541960ef81dd04d1418e1e28416a0c31a1c28385949f7f16dc7df505f8c1a18ca7f7c0251e363fba82ece5b04da08d40fe84aca0b7073c1dc868d0a6d3f0605c8fc0a0b3196c3348594a0af059c311843ea0ab02ec05e8024a0a71a2479b50518d0a120a827cf65062141360a5904b8c1a0b02824c5e10559411e38b8312a08b1a2424050438ba204a414f50418736256a81fcce71b8a0944629503d8266105a7cdc1bf1f3540ee3058f3e9c5b33bc7168dd29393049409389c88203041408081aea07300fc04050378016004c0405035889e0d4a819c1bd061d40c6181815b035d0d660ae8359088140be22884211e093f26121856b1f9140b62b980cb072940ae1258ae49ee303147b84fff82523ffa814c35706d93d860be8e5c8c23))) (q (q (ReplayFast.packedGroup 6 0x472e209840f02620d128e4c3270646103a8e3c1e1064e16e425651c5850616ea8e1c9d90736274a67ac29119e9470602d82ac9273077c0ee915e91cb24e447e811311c946fe0978414a37b05741e651bb8a8646da8d5c4152356103a8dcc091048546de1db85969e2706fc0928f128e0718c4366c6cd02e51b4638186d0857f183415f51b58dfa0a728d9c243012203828c2c10f02ed1a6e34d80aaa0fb0b141204f3d8766165a798c01b002a0332789cf3108e533de09982ac99533cf483e44038252100a49cc10f022224e2641cf1308ed23161d0839b118922f60df81bb11791aa66548c8319ee3492037c049210a1aa40374183830646128d8c053072133de148829319ed1a8e33d86a2a35f071c88d51ad88aa3c128d5c12d07991a8e0928f9a8d2f1a8c34b51a9888210ec0b08ef8994b3d4c3e64c839952320a63dcca518f5469e7ca81aea34b135c85a51a39cba04d2367c6cf027d1bfe0de810d1fb60502362c6ff024a1b128d0c103035d18a63148766a33f059c0af83cc8edf18b44ee46eb8ede1baa747c02d1d06012474746c58d8a050a8cec01500f92ed601d8bb4a2ff040c8bf519b8e961c3a8ccc1cf076a039a860c0331cda43028bbc033000639b684881ec980f18048bb4bc9821a04ea0c1cbc917aa0a346034181a30211020bcce6d06a505de0bb818102f1051601b81ec828305140c18140a32f06240b951959dda0dca364c6770d9122fe1a280c704cd22ee45f88bb23270e6c45e4d0580b2083a679c29118e931ee6828c7b052233ca8c8ce810559463e0278416a31b26148c5c8f5021a24d28c4c16705ad461e02e820c9d873b0c03a517380b245ca8c2cbc917c5460e02391609f2b06847ca8266a303059c0ae82f4a2ff0b1c144517d8d4201ba8bdc3cd082d45e681b8242a2ef17e4268517580a2013c1565173854e083a8b8c1c50da945be1c2805d068945b637e9042a2d700ac5ee4f43839e3d0a7cac2cb012a3e528b4c2cb0489459e7988478a2cb0b741445163834e038236ac67f0daa0c4a056c4d91fc102a672586b30e464532001c0ad000602a28b0c02f22c127861ce89e0a2c301bc7618786a2bf02fc133515d84c215d28adc195034203828acc0ff050d455e0298344a2ab00d47aacf550655454e1c2912289f3136427c5151838e0382395c2a10e562d728a7c261048103d618f80f49fc312d47f04fefa0ca3fba82ecee520b93f2e0df8fca982b093c60a47a78a3a1e9a665c1c119952a9e0198aa6954312c4550514d806a0caa771c0291dc540ee223903a96d312d45b44f8b8cfa3e2a664c45719913db61db8f6c8f4741bc3d1512589ba449288fc103223d07be25b81ee951b00cc5464e8b86063a2a869c45121a539ce2588e72a1630bfc8584fb183823ec27c8c1c31f213d462268f509d530bfc75450f3898643ca89fc24f227d3b261d68ec89d0700b47414b1180762c42831c5db20c5452e0db830e9f5f06e47d7478d839a1e3237bc1d90ded1d860ea8760a2270ea488943b181820ec271ec4671c7945260ca81a101cd451e0f081df228b0bbc8a1c2f702b60b5a8a0c4b50f0d44fe0448511045944f67ca823ea27700f408d50078bc6401a89cc4dd09be19ca89bca5f11b20e74527513582ba10fa899c1cb08fd44c601f807ca25f19a433285bb1e1d44a630d9128a25b016c1a1512b833e065c0bf512982ba0f0421f5067802a04b483351278a3a0d82892c515098a12b2891c4e506893af602b81ae9bcb299c6f0c4211259376e6d68bf901a6314a665c30b1d7a1e3a659c1c7017a06ba652cca5051e0a346594ca5994a0a4c6ed4ca9999637841498ca899970a3c1468cca9bab37941478dd4a2432a0410a8a88a23f06940d1911d9f7e0a2288dc46b018206ba3e6c1bd027d1f2e3e587cd095944660db81c1037a228a49fc42108a6330a486c93f0226043c486493f91ce044449f5117877a113465f51158ad612b2889c35522233fe4241819503321104887c6651cad443629786750b01442e05a839f0ab60df2564c1d10d221202298cb790a1e0ddc5648530a21319743328646a20f1a043015105839a039a764c1c71d91440e0dc8172a08f411c3b1510188ca119c52f895708aa298a87fc5af16952b0e83d8ac2954f09445534ecf83aa1d8476786f6a1fb2e14394c7290dc143ee1f483dd172d43e600d8360a1ef0024723472b802a0a1a0f7c21b03dd1aa6354872a94df1144537508d8076423287ac2a1050943ce01d832a9c83135c73c45a78386390213dcfdb027d03d607a85a704f543c607d811489b70de426d50ef9fc602aa3bac7750e4a2de2741c4b71d053bfe25b81ec95b7146c1224ac98aee0eea335c66b15c22b6c1f88ac88cd72b8433583db15a919ae23484671dfd05b65b0865f08ca11a433584250c05034601a816d01a2029271dc39d016a070c71d80d8885710b42158768a1db00f410f90c8974f01045cdc4cd1c8d2d868578ac3211e43b45cd8b6107a6436c5d350eda1da2d6e1ec83d121b62d6a876d0af08ca11a45ab83e5084a2e5a875c51b0aa543a633d84191e99439e32285c6a1cb03ec1444af784a22bda58ec4c316392ef62d78bbca1c729641cd8a5a89b7012c26d8338a1c33cc423a4eff87923bfc00684951c8d0f3e25183cea1bf02642928360a1bb16bc14450db88ca) (ReplayFast.packedGroup 6 0x284c46792cf873e282a966c32506420dca965c4911c8d4b260e08310a58f424484a52c58aa60dca961c3a907254b066c18daf07e63252937d2a51e2349bc78851f1894247c2405c8071016009290bc49d242d4a469488d891b9a0fdc64d52bf8922126c2a95069873e41a202bc34700ae395a95ec05300fd4aee6c48db907c2326a95cc5170aa54ade33286590b29464609990071cce461c8c852b58a0613fc7594f858cfa3e1418652b38a0e4ac6343859aa55f138428452ad8a2e3b2a525c67b0cee292a4a7c453088a253a955cc5704963562954c4bb229918460e28610a2bb147c8ae525d8a524972457c1bb115d453e28f914ea0cf176c83341ef805a07ba546c4bd15194a9e30b8f78a30f13b48c35063825a418a1acc61f06b110ae22f842aa31f014c8c752678b0e499a718ca6514c211244ad4d65839e120a6adc00d002a0202687ce312516356c1258c5899a71374264850898c7334c6b28c630496343a952cf1107d60fb465049038836108448152a3801e005c04052a1873621ba94fc4dd0ae94a763d08cad07da0f4c660529b99ce370c10b8d36a5333bb41b6529782864a567a9830aa4e313941c49156a11b014493b4f0789864232752d2711d4a3c1a949cc57042e3102948d29119420fc4647529187ea0fcc6c74ecf84963b3a6b4cce31b62085c6994c45988a35a26b2ccd31ac94a3e05f80e0a4d3139c10546ef8a261bbc37b4f4f8cf63d3c2c049b1883a26c28aec4e722b9470e8e189da99a749a461a824f19a54a364cc8ea7134d4a2e718824d1ab54a266e78cd597fe086c6764c45988a33541278c369ad335a4636824b1a354a1e27283850ae94a164d089a7073626a2927d24f1ecd47e68fc892aa507492c520524f9eae493a5c6c08f17194a061eb83e91c2949fe1f783e707aa32fa60bc3f107b2305a93ecc2f18ee05bc674527b897e34927c9cb1d1f2643ca93cc4c11ba5388625b8e20a4ef139c106527589b2085c85a4ec19d8213042618d8e97ab49d45e58bcf07be2f5293ad27507ee0f8460b5275981a0f8c604526f9b8e0fdc64c4f119b1e361c1f78c8e9a7334e45fe926f17b134e669c8f11199934e610d82151a7149ce09b8c9aa4e33c1c1f183f71b0949be10d821717c9249e4948901123624644838611124d49b65fc8d3724d708546735269849a3542933c4dd24cb1314284526397f2339c10d8dc2a4c3108448d525f94b210744944c45849a311268cc4bd0962346292ac26124253abe1c48eae9d871e1c0178ec28dcb448c92a8015079903c607886e49ee709447b952458b7249120f4c089049607a26a2c0371795350e6a283791a85497625d8dfaa4b7352c1268cdca43f101421248eb91d6487a39bc7371f81496633d81bf1e99487e918921ea4af04041e452558cd213948e59226a4a707140de8928a20705342249102a49b29049268a42a183314c6e18ce71aaa12dc86052519b0e2ed4673524f8cfa1602752cea5192d04f60de813ca49b0e6c51d524b8cf63d3249fc10f127d48e61aa8390a183092c86048eba46206f40db88ea8c6718340a586328863182c0a6844f08611b36332815f23420b5a319c6cd0c651c2607e85ba8ce33ebc3848faa8cdf19c4337851f048e48e404881aea4930e7451d4e6f9cde089a923c54b23d9193622b864c93ff02d405989fe80df060c354806f18f522be0de81b3115d3fce0d9810d1fe548ce223894e9e4319c433792331e420842922c1070799490e90b8416976b130c5da51cd836a09c48e65241832a120a91fd1db05593fce1388ff2a3f347e449451a18ce219bc07f91a0a47b08dc04d43af839e03041d780e6a477087c1565239812a48aa1a4c4e5069148de2d78286a46b03041c84e91805a3a42919c059241948c60e281b9037e239a917ca151422111c507522d8ce219bc2ce522b8a3e091a914c44d148d489e2728340a2c7065c8b15225a41a089a4a9c95308922922513c127024a289a8dfd1c9237d488e12a922185be091a90fc91f036625428f6c1df04a905c60db91ed1fa205c2906c6710cca19bc32e920ca34f19c4337826104c6469a738c6710cde47ec8dc8e70a43b002400580cca437040c90cc2c70505485e02b8344a42b0ed407252138a3e090a7ffc2711ffd484616d8994a41f02540d7520d9dfa0842905c02109560f32904c02300420a047875207838e45240bf520583420b5a901c10f08ae19dc2109196a3b7065c8ed51e7a3ce1afa900c013068947fe1d98fd6a3fb05340c951fb8a3e09028fcc39b124540660ef81dd03c240628fbc421120147d640588070959438633b90e0a2df13948b751f389ba14228f8c017068947be332865d0b12191a8f6c1b7062147ae0e1839d08f147a62288f04a3cf053434e51e5893a128c2ba4f51821e06f422b830f0e221c5436186cb1ea1478e8918416a3c30edc2a3859706ea41d407251df864a0c842a3836aa3af199432e91d6a3bb19dc0868455232d476e0d380e6a3ab1994334827f23aa0ab28ecc3b701c9475e2a386468e07115c38140f583b603d2870c1bf0842044422890e0a3ab067c16b51d3838e03041d680e6a3a30e6407251cf8a2a154a8cbc1b308ea1d6c3ac86c31d6a3d468cb813e8caf11847a8860b0e96195a8e6c4571fe741340a58ff2a22b15bc88a4f2f88a6043c2398f2f0279)) (q (ReplayFast.packedGroup 6 0x115c7f8864c8887133c723800f09590f06541814f829e0e6423e8a52874b0c942658b22829f0e640a78ed0869b4bdc2d685a90352104a0a7c34d06aa053a1a6c0010732110c2d68669239215ac2b783c10959053e00084cf098e17ec0a78b51074a2d920a7c73d069a2e0c578857d029d1cf6392871b0e5e1cf454e90f3160517ee00084cb1679110e3348a9f08260e2422143c188ba444c4354001873217ec1e0847d000217ec1d1ca17168100061cc85fb07822c7c32d8a71074600045a08e470012010423f8197082a3bcc5604b1f88c611845268a718782444c5384ac197520fbc56e416182c2009250bcb1f15810f06231845d14a229c42fd800108ba0e6450b83271fd60f0443591151fea0cfc5ce84ad06be3fda7fad115071e0e541af81a7261a12b27f5c46108ba296250bca7106aa0e6450b8a708887067c0d3910f08853b461aa8e56953f104420781a70cd20e52538ca530bf60e6459445fb9556117c22e8a5f0bf62a7c1cc8a711556487c7684fb58c2e110a768c5fb153e39de1cc8a1694e30e3c1c886651fd5285e21d843d0cca3fd22fdc46308ba2aac5a085fb142d157e0b3855e8bf72aac54f83a300022d0430b843b0882068c230845d08c629b41e084070c2e21fc43e845b14e217ec32391250ce52ece3428bb29557108c52b8a9f073244442118aaa976749047ac4b9d8c36187c2564a9f88c2118c54f8355149a108c231845d153e0d545284b2d81820e5254fca571507117c22e842314bd29c65d783f107ea2d9483d8adc94a7117c22e8a5e942f29c42df8a1689bf137c2ed84ac874b15f452943a3874a0e8c54f8b410966000459643a3953e2d04259800115060e8c1fa8e4700822af2541c00116820fd41978a8296eb00fc7da4b2d865e2a5c1d18afc953f2a7c1d2cb41163612cc231845d07e20fdc55b8ad9006a0cac38d871d0d2a1cf48528b2d074a2dcc01e80531ced2b065608b58963f0fac58d4a9f967a0d9c0008b41163e1cec3928b75150a2adc1fa8a9e96eb2e041fa907b15992c7e000832f16822cb41fa8a9f163e2a0a54fd07b153d2cb655b8b1f152d2a0e83d8a82963f118c22e8b1e96531a2423e4b238a3212b258fc0d307491d0601a8a850e5b1cb419544fd8d0a11f21d1c21b0afa118c22e83a30e821dc427e4a5388c611741a683a300071cf439740018002294c0014ab988c6118422e8a6d0ace1a1c2c94a998bae180a529c4c9099a2a641cc85970afa294a54cc4cd1679294e231845f08ba294c532911314c1000e0008b4109922c0c55c8033099a2ecc128846308be118422e832d163e05ac5d7862d08b21d3c3a986950d661b8c0558ee300062a340028a99019e084c19b92bd16e92c7e1cc8ab908c6117c5d7837107b62e7458f895506aa255a58fc16f1c862b7258acb130b7e39d2000c00116350d3e39490a480032d041a78000953b118c22e932a869f1254231845f07d63b4438d87230d2a1c9437190a516460d2c542834f010e023c1ef8ae7153a2c5458f4a9d84921d8454e4b1587be0fac5948b2d0926101452b8f6b048a0fc458a4a5788be118452b4ed1a1e60fc457e4b23963e0fac5918b2d155e0f7c5944ab3852607ba557c45f08c21014555835514ad2aae231846114992a16231845f265900065a080011672131497d8a84953b2abc54f8aab21022aca542c4af0f0e2a74542803b1da14bee97d83f1152d4bee38d8695092a118c23083df07d60fc41fb8ba517322b64840932116e500065a0800100a60114231846107e24bec38d8695066e4cba97dd0f315f90006000900d0e7d2c161f58ac187e22e9239fc3f715810006067849508c6118422e83eb07ee0f7c39f92fb074a1cec39e86950e3a3b44000833715de2af457a908115f11cfe06784af08c61174582873f06552c1601d9331098a2c12998c03515714cbe1f88b72869b118c22f850f06994296231846121494cb6045834ea65715f41d1532981fa0092993c46308ba2942992c6891ef54c8e346847ca643012419b52fb88c61174879873f8e7e0e920a7c46308ba4bea046c6e9011a08bc0a78692a63f00540ff8282a63b143c1a9531b88aa3e4298cc67b08ed1bbe0ec86eea62f47ec85d8e56a62b170c2e29114a6270c142ec8672a61f15a4959405d80ba4c3a712c50309fe12b2678ce250421328e6788293051e328a988c90f00d6233a987c4ed06894c362ef8414a02b0b3480a4cf198f20a4467852fd8ad2047c97e8268a6170ecc24253099f7e0a12983c93500d623a2982c0130186083c08f53038b6a16c433953018bb619cc2da841699f30f6c67c52ff87be344a97ec0c304894bee879873f07454be6271820e8e7f1cfc38f52f78b5616a433952f5836a02840ba52f38c320b5a978c6871d193d1605c8f44a5df17542e984aca5db152483052eb8ab60e7c2c0504f8382413a974c1c100d6413e82780d89ea73d4c7b34c318cf630c2679c6810c8d30c60e183a108f1308e6118291186133466798cd0a5cf071c0bf52e58b86441a03ac5d7082901ce03a800100e54b8e2488495239646ac1e6801506894b866e38dcd07ca363a96fc51906c14b762748672a5b7124c1b052d986e22e6c1b652279fd209b42b992269c2f0f641f88e16a5af0ea481652d5a0ca009478d805104d909be0ee826ea5a7003c00b807ea5a3) (ReplayFast.packedGroup 6 0x130c0f6480b998e0f8470848018a524a2a3f4c325064e3ed23eac41925391f4e1d58323064a4cf200fc01f10ba00640088e99056a02023c4c4251c52105a3c0c127083e3e6a2afc325064e21142af8868803f1ed442e878105d20ad499d83070952006400f84a5093e1e242b4868f05ca0b6c122862525fa396c10782a91e4d1e261728497094a0c8419292c48f0321743ef82b50ff61f4c96693450f0247fc2a580230032007c00888731016218c43680a120391e060da87d3064a0c841b68399259a14a415a93450952008c24b801f094a154c16c82530f1218940b488010fd21f543c048018032125c24f801108ca0744348807f0a1234e41079173269d1e261928327200a10ec0d086651cb51e060da8323064e21fc44e884f08c602d42ad867505f6052c2c087890f021ce40c9906b221604842e48401267d1f563ea8885207621ea3f4c8a11062214c364889a8fab156c7a784550892225a3e9c2b5259a15449a384a9004619148b287d30faa2044400844d0faf35dc6e6828f19d11f560508325064e316c6248c4d18aa31446178429051e20b23e9c325064e1f543e987e90fae078c6748ce1085233929a7c2a919f54d3630692bca697156c92540eb9f5e1b2407551c98bae4722381c1130b7e1c0a9a4c5d7084647229a3c325064e3f4a9a2c57306460c940658396a6870c8c1928567072d4d067078df107be386a99fc41711154cf62b3838ea67705748024e59819639628f7c59723de1652555c491093a13fc55545b58b6a0f1a99cce3720013ce679c8372a66f2534522867114614cd6812914aa6674004891826ca66319cc21a932ca65f094c17b532da6060f32995d181059e3b72994cd0f0fd948f60b1923ca62f24d43648994a5f70e6c4d052bd88aa06e479f527b875a422a92dccf7056d490604b836089d313a42eb90a2a473148c16682469947014c81c4ac199462b0290fc5150a2e19ca497c5bf084224ba907c4cb194f16b42e34c7f998e31fc1478ca69ec7153c29f84ac93c33b94256851b1cb524be228892e936b145428d8f62919323244f089ea935f26bc1ce89b4a3d3106c8f44aff95fe33f285fc12d23cd345e2d683cc9a27170c2e284ac99031b6c24490be95ff320463f8d1701fa2bfa640c3d307ca344c07e8c8089f31a6427c51fd8bb20ab28f3c5d708250f0634383c0a21f146c88751a384a6408a892c03906553d5625a84d91ea94446341859aa21f2b6c120809104d943465c68e4d0ded426e6da8dad07d6360a842c0bf04d941a60dc844908ed409e4b888c300d6240267bc5e319ed3fde6be828d19412d8e5b1914095832b0468146ed8dda2dba7fac68509010efe024831f0d2a1a4c1df90849fe30dfc02e4ef1841e3bc402a8e5a96032c043704fed86ee2e127f5c0b5036e0be42318f6721a21c548fe87130f0a1c5439c86bb0cfa0704975855b016a12c41bd80d70a1e028404e85351c924c727b2c4531d4d03567b280d482eb052c0ba4fe3847e031498b4fdb8926128c2e34e8f84363a3a7ccc7150e720e7c2ad80b51f321c4c3c292eb0a520dc27e1c4691f853eee05f8f9d838e426a7c1c08525213dde1cf924e9edb02fc8cc41859cba046a06dc03d2651035606a818501b53da61f483e719412c3e33c814d089e2c3a7a5c0b520d13b4605a8f4b221539de7b4814b204d19462b383ab0b350b0632882c09bb301748034d61852233ba680c1cd1ed932c69348ef10b3532a605f915f1cb606bc2b88d0498bf124424e85c6976308fc048920e8b9f07d4059855d0f1e173c06c4ba98cf630c41d08fba973f05040de8fda9673141c2cb4b238a0214142564b1fa34606ba581c03506563f8c0524af186da4b7c1ba4ac1994637641468cb0957312d493d426f83be09ba555cf0f0b292a7e92d8d611a02092c62f4a9d897a2a1c5464a838036002c08a4a7f84a6427253bc6870b3129c672e913a915706f40e088aa94d70b5488f4a5783b202243494a1987fe3a4a50bc3ff1499258e1ff9084925f19dc6544889896e086c7418fb715151d2e34785948e8f112c3cc473d889a3fb232ac44d1db63e0c3cc45fb8bae103a2d4c74b0e8d116e8f3813e88870c1c2b8867287833c3c2cd4165884629aa000c001155605921c6c4e1068105961cc8b29000105860b2816086bf2e741d2844080034c9c1af800107323fe21afc35f14a50dae0e7847e86bf1a24000418d9f3e0c420c3cb9d095a0d7c220414f8b5616b489a400186d6053c230845d125e053c1b5845f08ba11845398001030e258c50c8111071a29e471e8b4714fe06321c6c62708c20dac22e814f00022864088818712c6117c539838d0b8e16ac7ce438d8002118422e8399099e132c2638ab914ee0e345b38adf168e2e7c1ec8bb0871b15f459c418d88c21174444888b08be29cc22d8617262a0f020c3c10f02d6118422e88891116117c539865508b606340c3864f071a29e430b9315010a29fc1e0c5e90ce50e362de85a886d7444c52b814f8732053c0cc836b14a6108c29b436b871a0e641aa838f067e0c8c0a791130356116c00092f708ba175c339861f08860dac265886b09590e360a781a7034200042de8655031a061c327845d0cd219941c68415084624a47ce8f7712b216a4533414f87820e6476883c1029e17ec20283891ced17ee1cc92388b53)))) (q (q (q (ReplayFast.packedGroup 6 0x16a6200881904de1e5c2d487b88f2f100440c826f07420e7c43e46578ab6493a2d4c39b0f6d129625584990b8d100e0e084a484df032c2b9826e8803206449c90650802005c32e81dd001e3cdc03e86010fbd100640c906503be077413381990cba12ac24c84a70942100424183650fc9100640c89390f662064832865d03be077413381990cca06842408419088219a480c81e105ae10043ee88370ba2219c4218403089a16a43cc46558956126425384a123e9100640c906503ba40040ef8e9504ce02bc0cc866920321264007865d0cca06847238017034e1204255802108820f343f4841903c20b5c2aa88750fc6221c226840106e6154440680a118a910063fd84010fb21f6c3f387470fd51006200884b106a214442a82fd0ba219d432b4401900614a4200884111221d1c44f4401836a100444a8655106510060a582fb036a118c306867520be1e743cb873903261d9c200910a9007077c68791ed101e204c40187478ba21d1a3fdc88f10921f8c44688870c1619d40a581b50e0620aa3f4c66923c51f9668791ed23e91f7e69c82270fed1f56627824b19c51f4e2ad839b21d11f36086806b02811f2675a870f06151ed60dd806b02750b06160829c8047059c01147ab839605fa31bc15b05dd18d631b86490c691e86007801700f91d3615a80828e8b09f416b46f3880a3fa22f8c55b003d179e2f385f10ce51b562c4859125ed1b465338959089e297a1ebcce707ae3392367c4d9096e085c27d46c1898612d467546bf99323da464d455f8cd2197430144f58baa13ba254ccad0f421f54405449f8332125e0d0817e88b728441d8cea7140901fe01f807e861b19e4865830c864f004430e86211c490c961f583d51bd50c8e1f383e507a237ba190c44d08ae114c53e41558ace4ac2032c1b9036e06d4469402383c2077c31182d6803f19f47ad4019837a3d4c3e6401190521f240aa801f092e00440df867b0032049409387e51e9a14a49664019837e125c0aa811122cd0046436801117b64d24011806480231a2424b8019002220b47a1807c82ab0e6400f849706460c9419081550d124d2443288310f921ed4093839f0376218c88983911ef621a4057845b0fbd05564368155003d0c861cc825d06420e6419183251f690c8600f839b10d909763448d6482ab401463a413f83860e8477740b98cf63222011d33b0022008c08d8321064e21943e4886902220ef46558cbf0bf20fc466040658fbe0044011811b2692125c19388650f92049c3d5810d222e04fc434855f0d824d1c41e8eb50c9a21ca00fc7c900ca097436a8839024a20a424b81bd003e21cc33c811104f5007e0de87d310c6118c36a8839024a21c400f881d0172055441440b9815e02e49a1886282ab0ec40aa87de876320c424b810d0d9e051c0a687e910d1055641486d5107220c419382e31c7a211443481550da23a8a12ec2b510b9007e0328871092e007c987839922e23c7208bc6871e3d019643881170ff6019400c86d5093e083c254832310721ed41d88f1710c6207405c856103ea09743798ebb0dfa1c34821874d10ca4d2443644a98032127c1078011003e20e440e81f501022f9208bc6d510721fec03286d5092e004400c80cf00fe20b424f820f0952008c2fc8117003e20740fa828710522fa45eb828f17cd045e24b80110032033c03f802306420c9c72981c110da4d243e48865144e050c2e88bd50d7e045c3a2933b080621a2032c893092e017c41680190daa127c10783230c0221c43fd87c910723c5c032881d03ea34bc36a883910e23c5c40e81f506460ec44318325076e34fc6a184b509e934fe19083251a7e0de46a044f583ea135c27a876d1e8a1a54379916d06751b5624b82b1056621747bb805f105a180443887fb0646224c1d8805f1f1e34e436a8f189eef0acc00880190102125c41685f900460c84008832702362f52449c7b50ff601ac3e446d5817e125c431886d24a645443ef91ad10e63c1436a844911253c761d9886c9ca71ed40e0849718ea19fc23c8e530eba218c35c93450e322072729c0b5073a3c748f54b6999c62da46c1483d82aa052c41e481f8cee11d222dc45f021e116a3a3c4030b521d1a34bc69700e1100e1de84028fcb156c2ae881f268a1f92663ce53151516061d08580991704348814c89837e459a63ac7b5073a0e8443187d38fa621c2449d34707320e6c8ef88929753071c94747ab836606ec3d548a198ea32241478c8a9117070c5d4487783863c7241ec86926761f7a418c2f905fe20c240fc323064e20f45a48876902b05447a047e586460c9c40a8b49103d125e20c91c9092d1c168da87048f970f5c6f544a58ab63dda24bc4191142331c4459053198e1f94252849f092e12a43e58023064200441938117021e388c657901387a232aa802c323064a0e641cd8fb5a46a218a793c679209d355612a82d9048d331e20e87c896bb404c7e890328b9f01ac2e748a190ca107c3e4489d842a2fb244dc1b7029a05ca44bc60b0cf218c2442d025209921fe6738d550496314a43dc1a50ce5214e3228372909f00b425e8a8703d920c600f881c905b2fe441683251b460c9c6db8829106235d4159883904e2157c2148dc0906312a401182b3050d20b600c849f0ff6339c935821b1a6e370c5ae85f71aea371c14788289023) (ReplayFast.packedGroup 6 0x119c2258a1b077a0b6c51c82b1056a402451789b304e2078c57443bd88ce11942258a470cf2119c232844b143616fc23441ad835a06740d2817e835b06b408490b908fe0bac1de882088ff42e4084847f089606b4414c829104305b44108601172d20861f385f7174511fe0d68465033a069423389e705ca0bac0bf8a4708ce119450d8a7d0b7e19e4234d0b9021211a41e88b61174511a6084846708ca11a45398931037a11fa0d6c46708a2111441081ad11c227a41728a4891c30bac17489cc904311a42338a7505d6278a0d6c445035a0bac23389d6835b106c8b881ad07323bac41043bd88ca11a423389e5077a279a421c44b14cd20a6232846908ce29e41de8a7c90431114233846b10420e74537482188a22382401c19d034a05fc084816c8fff071492746318b7e115c31847f78a76150c25647d18a7a153442f47cf80163b822edc4dd099243dc1a2412d8bb604b420847c587ea33a23d0c7ff05ca20823a2c803108509be050901a802f209400b92d3105209bc3a24017802e077428387a08f671aac84a447f824e09ea00bc0170f650a466b88db5051e338a03dcc2f18920a3c62d401780f620a400b800f00fa1d1423f87c703c200840ef800f0f8a33bc66d8291023631da3e2c7c502363fda3e2c067051e0a4c2608d49191a04540b58c4904964b1c0f6447f80d611fa3a2c1e1164511fe0ee8d3909e2084c01187d10f8a15740e082b70c02007c3a283990742065c23f87ce80f7005c00782b500f612640ee84a10a1234e43fb4829970e20a43fb4b87802e0774007807d0bee089a5bdccc31c4632ba06bc1c301ad2dc633d858296a71084789488d889e2232593c5f909f92c8e5ec901117d92bce36b8e490ed51956687865495a33284646828f18ed2ae675a92f49557141c113468d8d1a0ecc23e47a18f42089a549c4cb21cd292e0ae92e693c32c1c3018855120713142a948ab9206241420e89e480b7016c75e489f908205fa44cc1c7112b218c0bf489381321494121489181920092447c4670bde3c24339429b8c1a0a6a446c14d1e82466c8a54887a30e0e4c02e48838742070c79d4881873e464a2edc40f200e176c14342cf859e0bc243ec111083a049c652830a90f7141c0aa4879808241fa37cc02b0df10f0627292dc802300441e0487580222782439c0111a2521c60088f6290db004455540db8022036a434c01116450d7e008835e830f00440c3486780222e7226fc01109bd0586008816090cb004496a486380223f32430c0112569217e00892ee90bb004498a4855802238920acc01102b121460089114909b0044897484b80223fba424c01120a9211e008905c908b0044772484180223f7241fc0111e1d1e9600887a4907b0044766483b80223aca41cc0111cc104ae008812a825f00440974837802238ca012c011004912b600884ac906b452c7cf863485831c4438686fd0e020b02419d149013520c66118c3e905b18b4243482b9ac2336a414c5f7103b084c0ee92a31a7120662ae8cca90272184950886a902316fc2288630901f06f494b442b8856084c951480d887e2bc2405c6650b35200e011885910d6184443341a3834621ea3a2c1e103ba47f2381c4210e050c961f38324869b11a41a646f1a34e1bc20afc15f0e891ff601d88108ff7448457247eb89862ae23f4c1c511551f9e0e08f668fcb174c97247e38cfe292a3f0c00115a11f760008b268fb700045a947d980022a4a3eac00117211ef60008b8e8f77000457947b980022e4a3d8c00116f51ebe0008b868f5b00045b847a980022e2a3ccc01104ae008c78d47698372320a381c1b31e5d07a601981e88c9b06cc32646f18a3e39c22e8c3ef250116a62738f208b0306dc76d442ba3a210ac0ef83b708ef1f546a8442ba48e1952200c0c11cad04fe33d813e86f7157433d8ed70de21602198ce3f08ed0bf638a87391f810aee01a90948537052c381426f8f6609bc3fb429989321284284426f80d61f1a011c81903ba077c8af881904de100401187d90775008e40c829b004624e42d482bb073a1f643dd402385361e6440c802303ba077c49c90651d2a1eb42aa87bb056a077c3d881c505321ebc6a88ce3049a493a14cc7b105321ef415ec4511d4d0a661758f650f51008e3cc881903c207740ef906504ce19a433281a120320b5c01187f30fe21fbc1388d708047008c15a885880470a6c22e881904de07740ef867f00460af41898f9920ca099c3348555015e406414c883a857b0aec3ec80b5038607740ef906504ce19a42aa86650342069c80c88410cfe0be41898ea722e21c5420c873906fa0dec198834b082a110444688910ba204a4215402390320a6c01181e103ba077c8328e9504ce19949028850857709bc0ee81df1d2a2202011c67f04de3a9c1898f99108e008c43c8449088e1f8417188828537100440c826f10fa1e643fe87d91132156c23181e103ba077c49c906504ce1ee42d486690cca02bc0d0901905ae20fc4268299056a217a14cc2fd03c207740ef867d038235c46a88d3305760af414c829b0ed11f660ee81df1d291e6640c81dd03be3a543cc47b7a5e60bb23cec67925911e6640c826f12721e643ce85a90f760e74440479d8932128410981dd0a1235a23ccc8191272084c20081dd03be003c44c85a91e4a3ac23cbc0b5209d)) (q (ReplayFast.packedGroup 6 0x3af675e8ab08597408c165909d017606ba812c85f0c05406e22a9232a0331914265901195c2154a802d1d322ad3f362918fcc9fef149c2ee4fef8c4646227eec4cb0daa171a253c4a70932154a765c0131d953f3616682409f8729d477c4fbf86ae395a7dac19b03560382405c65910153e665c382089eef26cc5374f61a1860a1a5a1cb4303323d827b1d1a9078d3d868dc849b14dd1d2e2b485470e953d6e2b4825700460c1c29c86830a8218f47a9c5dd0ce509fe177827f22853d3618382691cb6015478c4f4580aa083a7a0c04300493cee4cc9171134d3cbe3408a469e4b2d242124f2184be0ab278ec56904ae008c18386871e37217c3394f199366083a096ce9b0259347675085178a2e33d630e84ac98ff3f0c2ef84ac975b31fc5d68cf51a393c4e2518244925f06fc4974f0f837e229a310c62109593c0e3408e849be30fdc1fa8df09dfb0f041a245dd8bc217742564eef82c21102775c5210ce53b9620485ba9dc317a42f986729db7443c1344ecd8a3612b2765c01b026931761478c5c9d8b0da40724e4984ae008c183851b04c2392272ec9e702fa05ec72e42cb8596025456d4ebd859606ba759c63d0c8619ca750c5ed0bfe19ca745c8371092026a738c20f10c604ac0d74e6d80a601749994e53898a146c7294e61891213ea72ec135035d394e2a9830704c2138c7224e498aa6391642f883c9c7f29cc2564e3388160d0a712c4b522a9382e1d583409bdf0a848564cfba06e408a653c9b3042131ce07d802480230edc2a1853b10aa0042415ccfb105530f602691b0915b133c65348a3915a229408988a2915b043c08888ac987731cc61e84b1187531ce25b84bd18e537ae0e3815b02fd377e340883b9076191a6eec86718e9368e251828499e333c44614d9582c210fa6b0c19b0356039a6a1c8670875350602791db00f934fe1dd83709a27126c1234cf199e2274a67dc2931fed33c61ce89d899af130401b90a6999740f45464cc1951a32fe743882c996700cc7368cb2996f04bc2084b2f8a362cba659c0331c9532be12888e0995b175c8e54cab84a2143c54e4ca986360c7c6ca41798a1e05e223fc56308fd29de81182432426126c53b8508994b342c705828f1bb9322652b86aa990727a41434c758a420d8221cc439034530fe45c839d134130e692488d09847237c52a839d14cd2fa6433844097cf185c0b44b4f9b8a40fc6298da31b82339c6e38033169d2f9618183270ce52f5e7b582f097ab339c64c828d1ae9238604588e097933a047b58ec49763058c0124bad98fe0a4c1468dde975732dc685828d1bb92e8e66b8c39049e347a5d0ca1314160e6c5084b9d88aa111c4ab4b978ace47ca39bc7371f5d2e5634385071e3d2e4e0e389e4972326a445c89a7165a4bea5c7c4c5255d2e2e1628e80971319cc02d9152970f016402a81ae9697041c2dc8b4a96d712cc7224803860e0c144018a8096c3159c1d58e57072646e25adc095035d2d5e0db8bc8966b33bc6e8821b18012cbe129907c963f09849154afb835e218c2ce4af7876e152c1ba416d897a07aa02dc16d00b50f060b683c0913f05b444f46d582da1b522f3c16d0bcd2ba60b6930895c305b490f4ad582da4cc2561c16d26592ad60b68b1e830b05b40c24ab182da2ec254cc16d1951110e0b6844294e305b45384a7d82da495a53dc16d260129e60b6911c94eb05b49814a7382da4bda537c16d19e129260b692ac948f05b49894a3982da32ca517c16d2271286e0b68e8a93d305b47df49e782da3d824f2c16d206104060b68100908305b442049e382da3c0a4e6c16d19f51e4e0b68792936705b477e47a382da1e8a4d8c16d1d9520f60b6883c8bdf05b42f748f782da3a8241cc16d107116760b6859c8f9305b472e467382da19ca0d7c16d035d16060db87c90b01106e20d84211361106e47b841b11f126b60b6805b0689259e0b681dd0c7218fc29e8efd095925963448423153116c624e85b1055a48ec7bf49618a36094c120895f91263daa0b6c16d16690d46244835092630e844d648e19cea20a601986f49043127424a8508900728a40fa89fa8cd700b485a4667a4be106c21089248cbf012452b447f8a761662235c2511769069626581a488d3093436b446784aa08e41784465807a0452226c2b1022a002410743cf89c61422190ca67033a24b20d6c3cf06c1069628d864504a6154a0cec41f14b905b60ce81a5099e05b41ee8ac2834b2d6c0b6c19d215e05b40d28b5707e6021456a41a5833a42bc26781a520f62b520d2c19d215e436c87d419d834a199c32f819d0c8d06960b6846508ce0c8488084450896259a0cec16d08ca119c0ce81a5035a0c84229854714f506b62338956834b1114225844d12ce151c4b2419d88ca119c0ce844d08a6297a0cec19d02da11940d2839b12b10696232846708d62584222895e833b06b40ce90b9034a0fd433541a595c22e541f981a4835b0f6c1ec8b95034b0da45b5419d97462e241f8836916ad05b60ce81a502fe200c0b681ad21a6106c86d8b2e877b41ec1b9416d82120ef40b681ada17206b423483d107b60f6423f909f0bea2daa23fcab5175a19145d5825115f511a685c81ad156211a45cb83e71746191457b8ba088d342e423443bda17204241de882888d317d484f8ba307e22d5a1dec1ad08ca) (ReplayFast.packedGroup 6 0x337c6708ccd19c6023c6674d6d991e33741468d6c95ef03bc00b8af6a28f363c66e8293191d20ce0128849106544b612a824721b30b1412a50cd907e291a85ac5b9233e3a02857c0332199416e53a84129f470b841234f9f820606ba7cec4a9251934be697821519bd3d7e7af8a409f1f0ad41784f5f94ce1b447d146ff94ce24a452089590dfe284263fca67148228cc9298a110c1a16fc63f4b0f94ce25645209335161d3c5e2de8c7f8cf23e7a587c9591f5628ca401c803134d2bde41f90ae92eb01e441b812f0202105a436c68310da16542b188730abd0ede04a82468023491c00840ef876e03ba4b9c66f04a925a60808ac2905748e412a40ef81ca0044077907515ed03be0778010901f037c06e81ae8fdb25bc4bc897523d225da008c3b700210b2e63f867283eb21844d840e38d0e21b2008c0111ebe08842cb85471f1e3d7c9878f5f0022088410f880b01c607cc54082cb0d0e0acc7bb81c7209207d2008c0110a0e3d7a13fc109105507d67ce89c0802300441138f5e802300440e681cf01be071c2cb8547059641244074011876e00442cb82b10566151c0fa82cb1e2e25a4343859b0ace25cc47687ed12de165c405897920661c3475d8fbd045209fa008c3b7002121ee8d08282814700d4051480f927627744ec91ad139500467af807900ee017c43d82b50b2e0b2c07380bb0a8e004482d8fa5161d004640585970a8e451c012801120ce0b2c455880ea0bb3edc3fe4f5f859607d44b84e8da2e2272a71cc56924d126d642f90250c7219ca44fc2c9050920765c3820c8773085c64241f5a3c20edc072821303ea0ee440e86870b32158c746903725464234909885523aa0ac4177481d8b1e039434385d9060a2b842c3858f09fe140c81b92a310aa227c4f48adb22ea3d7c106923e877307d415885d90d0e0c1416589b50f2638e42cb859507320ee42b2881d0abe10646804e398a8e26d61db89b497270bdc5c982ee9a6f106480388aa936b039434381f50b2e3ccc40582b1042640dc951902304ff09fc008481d903a21ca0fac3b71c72084c16589b503ea417418081cd0c0217dc40389c1042634dc6738dc7042a0a3c1498bf91aea326481b8d5b2432210282ed05d216907d62cb8547042626d471c929b0bf20b2c78b89dd138e26ec0fa89c0a16b0b2c4e541f583ea16fc69e505f83ea26fa71cc41920b60b2c8244b0f88322c3a4dac68703ba32c47af856925e226d47998e39113e42d282ec21306120ada824d1f713b116c692285b107993e7e86c83108dff19e437f4f9d920227744ec91dd12751ede3db82f6901f272c4e3880f12013d460f9820b13672a044d94a77a25a29da6a4d18709c247041a34d01939645c44ec4b9d99ee461c5a44b0f93ba24044e58f51127529de8c39049068121f64ee89cb12762c3c4eb47f39bd60bba3f8c1bd10f91fbe7f792090791164e32c86650b2518be33c862f1f3e40ca368c6d1173a25742248a62895326ac4d38455126905860b0843c88570f2c254428b85aa040c14542f39d9606ba165ca7720ba092417982cb056234040ef81e1076e151c405842b05ea0b5c95180e28857008c0f081df20ba0b6c21587f10fde1fcc138822b1a91340653b8547076e039416583b7039a41747ce90371ab6340401f884901cd340612482cb1a020bcc1db8a770d0e3ccc8d182f510160ac48a482d71d3620327ced05d05960edc0e683011f3a452405d905e8007333c66f800319c1459649a88f5135626148ee89a6a2ab23d44d58991130a269c870c12521c10b2e16591d8901f049440742cb85e61a1c1db8f3314ee151c82e82491016166c8ed908d05ee0bbc8a382b7059647540085139850e451253dca7b261a12b288ac5df09dd268e47a9115024e268a897cc5b19de092c6ae42f394ee163c17980e4913f217c5f242f394ee163c82e91491ac20bcc0e690371ab64a8c30085f720ea210493742f394ee14ec2c78d612292161c2c684c520ba092481b8d5b2546217c17981c7113d448666e8d8f051e35b2873c303035d3b1e7638bee9f77312c66e824b1a950b2e53b8249038e3eec1654a77876e29dc2cb44c3898608548c1400386f20e9c0018b8c89b7439c6e0408f8a26023c1bc8e5109b54476291824094ef0edc82e824901ca343c28192f1206e29da88ac999101e23d2719c05b1c6606ba881caa3167609445724dd99bb233da880d3050481432e120823f09364802815c249213a40aa82ed1d92196440415a8507049201e41db880b2566159428a91bb0a8e0bbc17b914720ba3e72865d101056a09241db91db25661bc40e390caa203141c8db502b961a40ac55150fb896a12c46c650f789a6136426b83451a5d43a625e9278a1cf49cc5fd50db86ca11ec7ac8a7ca1a7472c0d38e56a197151c99750c38a061a1c27f85eb107a2f9417750b9812a45a285ac24525fa138c9825017a02e047a11ec23d058a17762ee82aca15f149c25650a7898a0c0434585eb15c2154c31e8a2f0a11419604a8244a0bf356c44f505d895a0a0442449b7932e18344db4e7189c62e1c73842f389fe2f9441e82f2a0ab12fc261925d1a4d188616b861d0c41413e1408024a09b10248e25043a21220f281ec4e1261933d6181867311ee33d20d4c66d03521052818c61d05ad3fde3318ff6927f23d44d3893f1269))) (q (q (ReplayFast.packedGroup 6 0x4ec1d680a91d3e17cc15b83011526069428e826b22bd02a609d808325220ed41b292a3019e3a7c2f985f715a2191426591a7241e2c1c2a992bb093a16bc1248d43015248bc1f48bd4887310e44b44133860a04cc7338dd9216a203a596cf6b1d01040e08180ff21ce0a1251cca3917a91e8e78087a30922126c24e926b06e528e66b683e507da326a35ec6bd25d51d466298d871b8a32648b48ce7051a1d442354931858a343a3a8d29b054235d212ec751126209748d645b1a10a442492b413b8b6204ec6278a391b66338c65190751b6212dc6c984d7165a3ee45464b2d827616c483a803f219235a251cc5b106ce4922367c4b5210600d484445b1827616c430085f7213516c6041813b19c6476c8a48b250b6217e492f92908b6336c46c18dad21e61c7434c86cf1a6643b41f68c948a43154412a82e1217504ee09d830101064a8c81b8d5b229207348828841007e14842fc92908a43020c09d92a31ab6441401f830123b645240e6911b206e210476a92491d3e12145d0868b056241b42d88a3900ea148249fc51d0b8d148649f85f714f63c4464192670a4124fe553851d152624fa553c55f190629ea51cc4e9250124fe2908aa68b63224c16c90ba8a43343c12a88aa8a3b479453943a58a3a3baa12ec3ed243d04ee15b8083206e17649518d5b2292476c8e08a390a42492415b8083206e09741aa91db229217649518d5b238204ec1d285b108490e962fc8ca3252104ee92485211d3e04ec15b808304ba476c06792a30bb224fc5c89007205a15bc2af8f7f055a106c2d783a5154d24fe04182b723b645242ec92a3206e356c8e0924919464a2c9374521856e176404192a3206e356c8a491db23824924182825d02763a7c02f893f08321484939493f8106033c81b92491d3e017c49f8b91200e147420d9272927f020c02991232116017484285e31bd624fa1e1c3c323cd04ee15b85d901064a8c81b8d5b2292476c8e0813b147318042fb907524dd15ae12491d08773243464c413b856e17641828083254640dc6ad914923b6470412e813b007e02048ba90790106476c8a4803f010228e46ad92a310924324651903724923a7c1dc8b2d205a15ac1b39109225a2e4a1dccba123f23f7c90c810d077231da09dd249056e020c81b825d0bb24a8c6ad914923b6470474f927902764a2c596902d10ba423415683750b5e2c1a945c5f30bf2176418292711dc229cc56a8e671fd2428c156849121ba18642e3413b8be617e42ec830500be49345d091f9037a4a049458a4b1fbe04341858c77193a323c648871121e6135c361871b02761a54093812306754a2e63a9127148d4a06029912321162b548f35279856e176404192a3206e356c8a491db23824a422d8d02d0b62105a37fc6ff1e0a47765028a45123647744a65273a49a2e841b08a4b11d63f7c18587110d8647e40868140a3830c148e0526b86c2185c2e345218a3a148475051a7a34e00e401a8c24a4bf356c0418ef51472119290cd21919d5470687691c10559497684590a30ade10023a8ce4d0ea145ce22191731399487e90f8c76a4b318ec8ea52579f02494e11882f0a4930dc41b6803f1735491e3f288451369470601e91c121e148fe6708d6f051e36a2054cc8f184a324c36080a8a477436414443b9842e0ee469e47b58d861ed291acc95052636d2919c5230a3e3b8290fc217190a0a346955219993a0a4c6e84ad1860a17645704a7b84fe2b422c2c58514f5482603a88aaa40b06641cb4f53860a3d4a900c681204947f699c902ca3ef3d1c7768e58a33f00ec8cf51f589ae337a8f5c49b092614228f4d18907da45b28f0c45308a22572698ca4322e229923e2cc770f8a33ba470d29323c2085c94988e11a61478e6e98c9f07ea372a8f0c8e11b4d477e64a83f51b6947660299152a3ab198c32c8602a20b21248824aa798a637146e18d971b5a4a6c5538ce6a3a3224c68751c98a4a0dca8b4d03f22d147161ec8e10a383071c42051bb896e45da7efcfdf12b146c697091b11b0e0fc46e049b58d0226d28dbc8710cca13d28dac1df020e428411b8024a3630fac1f38d8887af0f5c63b51ad9f260fb463b4f699ed21afc1f78dcca0df00cc6124de7a0563aca685c55d24b126be24a8552926341bc6c548bb9bce3e4c6854881917626bc45d8881126146a6422826ca34f312c0188c8ea343338c7c98d82a33f00d46174d2d9dba26ca377c4d70ddd023e8b38f931afe36046968d83011e352a837cd2d042e33723a8cd8b1f2633aa357c7510d5d09ae837805120da02fc1354feb875a100274fc0ef0105393664e8ceb051a35e23b5c6f71c9a1daa3f6d007056222ac94d87ec81574254055808b1a9d2f963438be492cf15344b3466b843619aa408c677102121d649c88749be306f48c84b4387de37c244fc25f168511a625e8468908f24e442347a592721e922dbc5b7113d1fde1d98e9e802300443fb4f5d873e3d72145c5b7051500460088016927324e400b49b383e626ca246c39f1fd50efe24683be95330c1c54c51918aba493a046c1d9011909ee0de827a8ddb093c3764a9d84a22a72377c31d0ddd178e2f19190949314545244ddd98ee321c1258c24901b377440643b985260ee464e5193819a06ba8c4ccdd1b1a0944625516d98ee327c1288c24a2d3339c7c98d86a2cf) (ReplayFast.packedGroup 6 0x458c88d91b10996317c2f485f31fb620e28b4d1b118be2a4c2f985ab22d245d61138f5f03e62a028b4c2b70bc60c1474f8d3923213d7e11382b314dd0a96709817d0a523d1c94782a507a334e41138f10854b15443ef8e1302fa153c29f885f02f60924152920f152617cc2d591730426494485a83e507a23612152ce1302fa0b7c7a3928f0492157c72d81a71ebe0acc804805d11aa0eec03a866705493d7e709817d251e45a2709c5510fbe153c29f885f010a010c29482f11f06483c5498c1d0b5e0a040cf915b02c6479c0128e13044e07ec5aecb5d1c2d384e04282b722ea080c7098b5d8cce2f52446cf47077510be4758ea714ce22344ac8a5f12523d7c2178b5ca35b456c97351918836463e50f8f3aa2eb067c16382ac9f3b34e47ce470984d21e9413386690cca1e6407d8708a2d314a4873cf471e220eec46a90c999c636c410d8bf48fbf07743ef50b786ca3dac36890b599d22ed46c44ca599d2372410d8bfa85ab37e408d812b01f60ab2152cca51175068e15182a505aa068c0d750939416233c50284031425407e698917116f627d26fbd187041249a402a8396943f22e44d483a1134d22466fb8672818b0314448439580aa0e524f8d171143e46444f84fc5875214722e7c1bb0b9d37d64f78a13119e37d45024e6b8aba3e1270fca11142627bc4678fc51429385e5098df31c2b233c1d08a109c27284c4f788cf1422261480f89409bf3002c8494df7936615d255dc4c10b8207c2556caad07be2aea6fac1c1232137ce48789ef142637c45024911940e27c44888df1143d0b560d782d515a116d630b85b49a5b1fac26084b71bf1345646f8a69073e295267ecd2d041933e667e8d1519f1302610d8c089817302c67e821b182d37b621183429a4329d477d43259c2e3482191c323064937a650a8457128133e667c8d029a4337b41ed8df899fb348497f8cfc982f387c6fa83df1c25302660b8c0907b63032510ce6b22690c8e1918a2107e237a2510c323238a37ca2bfc57f1ecd251e32d90b487a707cc71b8a81082a196c2c24325a6820c946fb83d31c29250e4a1845308a215444a349439286115c2a88a20887b057421e428ba16e0a2a85ac6630cd20b2a7abc36d07122bc2145c20b1f320a2c4d94d1587e20f6468a457f9eae15fa84dc28523ca2ba2846c6630cd219b4165410382060a1a6f4c3db1bd12f9e10589b30c3207cc540820b04123e644d98013002a2f9a792d2451e4942264c19171131541b60098ada9de325641ce895484df070c1374e879de225c21acc359225212b25adc09116b505b62438e8702d93af68dc8ebca0b703ec53c4ad5880e2b5281ec4251dfa105a81cc2d30c4940de49491711235404e5ec8beb04962eea7fbcc2501a632527efcf07185d3ee664f8c87049e309261ccc3914813e7e30c82ec9eff13bc67a496f92de45c44bb4f53934e266449a89a508923a9a26fd03d095a137c82d4a87897a2a1c0f84cbf94ea0f1a338c98b131e24cc3388980871b12f465f81ec80af015c1c64d5f802a357a788c8b91332268420189a89e0344cc17b4ef19172028449a46258a461892775c9a90a5e26aa74fc9b3103930fe3f68286942f30fc4d343ff87fe285c52c839d11ad388e49882ec8ed710a43b54439887206ba6ebc4e31de12bde1ae8af69ad323d421089a69abf004c0b48b869ab713241e74d4397fe2f641288bba9a6714f42564cd98a3e148c2f74cd1837a3d9a651c4d916c5314e71b8d0500e92e4607788ce96f715749254b4f89924aba5a4c0bf23712b463f68288954f0a1c74d90be914321441c7426b914209ac14682931abd02a62ec80a88f97388c3e583e920251f2e71187cb16f528362f98a73141927468b889d08153211405449af894626ba223ca451482111c51f488d92b2297c4468a668dff1b4437f4a99888a11445314a4b949633f2535d23d0049292e6fb828f1bad28e61cd934a815302a441e4a0d8c4a3b8247dc63f0c723d4a1a4c573069110fe433843e91e315f46e548e38afa327a470c66d0cc2180a432c6691fed1fb607f8f9e8f8b13ac75992be8f4700443a8c56509dd107e15b86890bb2180a0c0c18111f109ae6688cd88303238c47788f10d9223ea09dc4cb15c218e42a940a9840a13d2040d25304a9013e81b80a91ab6119409d808301be00f4040804f060204ce0bd89e2809f02a46ad8465010600f4040804f25460adc2ec817b238102a609d80a92072356c01f90c906d241d404180df01ba033c74f83b506c60eb409990790bda17fc13582b70602278c5358a7b065e109424a918f08720f3433291091496060412491e30f8a2384499898b11de480c4c7426b826617fc2f6813b01060eb41da80a92072037c182917513c609ac212425d942245c45024133815204cc15b83010d1641e4041813b0152356c6519039009e01d41b183b506d241d45538b4f1422243c20f8a0c826702a409d903901060ed46ad80df060a17648ba89e302660b1c86e4133827640e42ec91751ab600fc8648369194641d42af910710ca0cbc2498495225a0a2449887ec81534a442fc80830276356c1d683b5252202a42f985f7026648dc3d18a3922d226148f4825c826704cc333875094d70a1c1418c83243647941628a9884d70c1485a918f1692454c5358efc81534a442fc92910106)) (q (ReplayFast.packedGroup 6 0xc0c68e41e999f22ed46c240c582be0d3406285f906d6057c062805303d20ebc6f641e982be031402782b3056a13a410f836b210a01e4067821300a610642a8805f049214a41e28d611d422384202840123e2153c0b581c7112a094c2db810903d247e49268141037a4a520f4c1e919f234b48bb8c5d18c907a648881e90fc645c42288fcb1241153e15a85ff08323e3c74e86fe880310648e9854f0801238620c805f211649748e9854f86aa1bfa1e2c36b02be031402782b509d217fc06782130aa2092406f80dd24f60eb4202840b23e20b3c0b58159101e2bac1e1cb19155a45dc67c41e998c234340f48d6286d7057c062805300fa00f42fc836b080a3a921b5c05300fa00f400690a3093a3be4752435b86060a0a062c0c502be0d3693891d906d903160af80530aa20d346ea815f009e2384029821300f2350429f854f06d613a4301894323ce03148ab849d23e2479c1b6835b00360f0a1adc83706b60f32062c33f1ff2482c25683c501890f0e1e18af09287033c3338253218123860af804f00f2014c06f80dd076a0eb48ab91f1093a0acc4708c3f02be29c444a92a5175a250c6618b431c35031601280c51f7d37560af80530aa237541a6c5f318be2c1c1a683469bab014c03e803d24dd170616c8284859f0bc418182ce83d7168414785c103d5365e5408b19166e2b9459f905d16d501b6016806c99fb22fc8564cf784420f3a167c1af059e19ca53bccf714ed22fe7a388be9947489c06380cb068522fe70f805d092222fa606c3a916512ec6606828f180529be6778d3d042a3002438cb8d17d5057e0af860110e1023e047916713472ed48a3487182be21662fb91b08f8f008c43788591be21f1a14dca750645057e0af89a305360ed4756429b82be0ac414d46339a7216ce1508a7a8537057c4d182e505ce0b6415a85290c660b9c16c81d10d220b9414d8a6f1a720a142d9887094df0b940428a7b0bf22b2214dc8b9135226ac49a89950cea06d414d4633942a233c5098a030cea25040da8a151bd218cc535c10f121d21ee8628ae904ca21ea4d1c15f05ce0b9418a82d9060214a45358e991d5a456c1cc82b5134629bc69c82b11f3129be4d59317134d29ae0af82e5062e0b64173825314d623547a382b5143e34e41588e1294d714a415a82b1134629ac69c90c91c6e0eec5bd83651bed29ae47a89ab132224d42548ff31329268e50a8a1112824d345014871a43616dc8b990c4909709844254819a2b629ba3efd0d308250a4670f9186840716fc4d541f99d7e09b20afc291242a0a442a881f902be080c15b830502c51e666cb8dc311122fe2101c22703e62a04148855103f2057c0b1c689160e17e47e2847c82bf0a442a881f90fbe132c12985291e8e1e642fc82b71e22414c69c82f10542081410186210a2e057c0b180851e811e66129822703f607f443885f920a60bc40428c1d0502010c5d841f985224854148852903f21e6453582b7083e106421188191a7222e467e8ca3134520660f982a114f6233c5098a05103227ba535d071056e1a246fc8085039605ec7bd8399075233f481b8d388f331e649484a219d3629ea3ccc22703f21544148808505be05ec15981cb03e62a045c38211241a1a248298f771ef6108c76e83651a4210f20fcc253052209242948f4703f23c447608d39125e467c19587230d660adc8498689054201ec53d808502d63dec1b280aa83f3153c12982911c3e3d1c2a887df0a52084c11381fb03f207f44388dd521261a242118a2100861e647bd8f828f33094c1b2847b112a0bc4140879914d528862a78249010a0b7c7bd817b20120d944468cf91a5a2c440f68bb50db61a645104dd58fbe0a442a7853f1ba927964f282469bab1a248124db7839e4a3a6c2cd851b1e0f6c6c44cfd91ea26644d48df112f931fe3e592bb1b6e0f646c34bc5805e00e45e24bab83be07f41308e448523094c1484b7b87760d9472c4a0996f628225aec227056642b2497ccdd1b16086c5f7442f85424312152cfe91cce42b2148c29101ca456c1528551125e4b9c1cc84190a520bc421783651ed524be2a8829101ca0e6415284190a52021416f8c7f22e224ba217c42f23ba2902217c6d11e0a10bc508429197560a42525c391071e032493b492f948a2814497891a944333e46968dd514962a2c192488d9df642ac24e8be885234a441528249010a05ec0be82eb05be2234148821316ba0db451088d5044e07cc5408b8706aa17fc1598f5f1dba329a510cf4711a90a4644682a5010a0b7c6fc9071056e17fc1488e8101f6416c5108f571e490a4615285ff056e41c4042888d05be0bac0be817b1bf20924294829106da439c67e8355206e34e44404cfd884a33dc5c38cfc85230a448d0488d87320a9404282df05d61064294888d203d40de5c382a72325407e81b8c7f037e407a70fcf4700ba1e9490b82669947034c6208c571946312a709c20b1bee26cc1aa8edc975717e41524b5d99c62ed46c148bb84220acc10642a58aa2384c16f82a5117646b4294926f18be483c54985af1756089c1598211215a01642088b5c97570adc2f191910cce2f5470f48bb854a154470982491e8e2ea48b48c5f241e17a454985af0776472c33388d5175622ea8b4c55f1f6b127c72d42a58aa2384c16f87df02fa05ec15291691f6a) (ReplayFast.packedGroup 6 0xf646df4bdf82f604525e4cf491e8a09a25bdc0171a652d0e18c831b1bc52bfe88c88e695f72b844484a6d88ba11842318a6c95d70da40474ac1983a0bc2556c3691411292e2b492769413152c047444390e6217c2214799936608421dbc79919cd0bce12383b701220bca503c67309de219a07bc11b20fe03da4f8cdb907be37324f6c54b0605167e2cf914c864b0c9460b47cb88321f2a4e8c9392351227e81591028943068444f40e38942038a3b0c51f0ec1250e0f08c729223077c766486f802e03bc43748e183ba39c2464c2b5214d223e03c8e8a889b0ad422647ef8d02223a2acc3cb0fdd08f60ef823c86bf132c1af45578aae15643b248c79f520b7487548c59ed6185c7fe8ada880f101c24a8efa9097232446288c7073e277a41ccc2b18e20f8c633422d81124254727822c90632f7c5f183f117b920be4e889ea904b4afc4d7887481ef03dc20b47c799f2302c60483248f6b23fc8b889048f23198469e476184c646e2336c8451cb5196e4f889ed1412281a2e0c65b2119167e01a90ee8a9f1fb414143af8cfa0c449748711031e1ed2181c08f099a14a4181855106ce153c3448369075e11f424186010bda108c0cc819b03960cbc7238ae105e20024252909314f60b2444883d0894b395c1c8856f068d0ebe2a7808f0606094c2a883690d120d9c00b84cd049214a412b8f47117e3dec23e8483065e391c1788601084606640068e5b108a3dac1e4859f075e424c33685bf1a290ebe6d783af07b612922a7c08f0aa20d9c1298303099a09242a783690f8e17043c886010ec120365e387eb85262f623b0c32f0ec210bc69c8227143d1e4604783030aa20924129836706d2170446a87c7099a391c006876105e2127c1418e5707220acc5c7855e8ec323541bb824905720b7c7b586d10f2117062e08daf192a36d46278ce302de02ac84887608f8f29ec37787c19c2a284a2a7c08f06ce094c18182571e8e0eec46a854f1aa11e967bb82268f23355c3c88da48f4312941fa83db196901fe159822704c24832028c05100fd1d367b486bf8d7e371c1fa8dc08dff38dc72c8df68ddf477c6d746cd8726461c525466d9ba235746778d9d1b5212dc3774661990a0a4c66645c18b8200c401b8c348b8331f40198c268ae32fac62180d31aa1153e6cf8c951b6a313c7678ce28a7f129470283e3197114765fd80d318a913a66dc8c9b07c63732252ccbb1c120f7470644399986386c1f18e0e83d307a46e44407a156057444643c398022fec1ed8bf6875f304c6848dff1112381a181cba7011d0b5e0fd884a859f01741c982a484d70a3c6bc41e997f633a44448d9882c736d46d783db1b55057e07e8cb6811f057c04780db844a013a062c5c114f5023e0af804f056a023c2a884a5018a036c2a8808f23a6057c10f825322be09242fc85f302c6358428e8b0682c705640e3816b00ee01e4067821301ba0d949738e8b021203dc57d8b1915d62a8c595917707ca2bfa062c0db011e154412982f1018a452460e8b06818b154404782f10a7e036c0af821f04a6457c06285290732037c06e8365075a48f43e382f10606132c10f88370be617a436684f51071036e0af808f02c60f1406d821f04260314124852904a60b7c86e85f9226644ec13581e91c2d09ae24f826682c7057c734808f0b7a084c0628551049214a41e2825305e20acc91b8fef234e058c5028a151282283c227883481b7023c0af821f042603142a8824901460f1412982b3246e17e41cc852901b6414c5bd8df303d3469c0b1cd6d1c9a2ed48fa8fe081b7132c178830301b6058c85b40db8f4a099c0d0903081470f1489d408f856a023c05181e9240e154417881e904a6057c04780a3043e0314159840701b6452416b41e982be023c1248079042641fc0f4408f82be1d3415980a3011e057c124826b05be14a416783c5050629ec9928e16859f084c6cb84e884d7057c734929081470ad415980a281b7078453d882481470b3c16f815f0872037c03b80790146078480488948147057c21c8253059e05ac06f807700f2033c1cc8213018a092429480db0146225401187a10f8237c441740a384d61aa463d8ac121061dc43b986b10dc61ff4051883081b70b3c0bd825302d6057c21c80dd01be01dc03c80cf07320ebc10982490a520d9404d87c71d16036c1e187c8859f154417883030872057c2a782cf05460b1c40742cf8a52023c1cc85710aa2057c21c807901be03741678a7a8ae3281450989411f1627ba2a7c55105e20c0c129815f087201e406f80dd059e0e6404785291be629ec0f0921b0fda0d9474542d785ae40c48db42cf822a03dc2ce922d0cda1984167443982be1d3421c8399011e057c10982490a5237d41598d97078a13a453d82df050513a6806813382fa04ca21cc08f02be39a415983990a5237cc53d84079d363a92047c15f043e094c8af874d02be087c129915f04ce01348068199034205fc203815f043e094c8af8267009a403406181a104d215c433290011272084c062855104920bc416b82b31d360f141438495101a023a203c15f043e094c8af874d02be087c12982690cba099c0cc915f20020eec24081a1009a40340bf83650cca154417882d708462f2475244018cca44d457843c5801a46721d7cd2d0fd6340c2598cfe86d710242038438869b))))) (q (q (q (ReplayFast.packedGroup 6 0x5c4e483729a830fc46a04d63a11e0dca6a0cd4104960f646b34d4187b231a2699cd33057534f684a8d339f8e1b5a696c68f1e3d349e42a91d49a4b3be41914d23856a013a0acc159009d3476159804e9a27133426591b09a1b08ac1bd41a38346040a395c49509221caa5fcce9b20ae403a5cec0ef002e430a4c8d01519e5227666d889d1a5521260278bf8903b021464c465994ca3c14521441b809e039205cc81d039a2644236804f01c23a6405d80bd1286106c07e80b9173a021417491548837013c0e680e101de045442482e505d2077c32c40b9809e073407080c1132211b408482b1083602e24c8c78d134d25e60278eac817303bc47a89a9132226844d38125073602e240ec085060200f48ad81cd01ca3a6407782e905ca0ad44bc92bf14920ed440e8d391a130ac48aa497985ca00f417480e5039a0c041da82b105b630ac2088d0f138241244bc8d390c0249b24bcc96d11da25e487089768043003c010811a9a070a0c142801b1e2532de83e8a7a995f26e482f896a845f14441174a499492240a442c8852295329e12990ea98c303bc5214bd784aa08dc1784bad8ad60dca5b0ceef07992c3e2628e4495f7216457d90ed2536494257dd26324a12bae01981ec872b094c1ca8ab18c8a4a4253bc1df13931f4475943958a362d848754211a15a0e5410849ad93b6230c1d089d88a931524047495f880a4452417c33f08291ed66bc8bed0436336a3d2c24b17d519be6178bbb0436315a272c9ab08962692208d16301c202fc55843bd961e45c499b42d199d2372c6d28caf18a9026e8c38a768087039416880430c020da48d8404381ca010c16883b507320acc1de853d0c7a153432184110136071c0bd87a481370b441cc83b5075a03bc57583bd0a7a18f42a68411056a026c11344118a520ad407780bf12724a3c923915103621064750855518c234c47c39282877b0b440778aeb05660ad495f841105ed0b4615982b5008604243da81c71d9205ec9478bdb077a140430085eb0bfa458c07289ad00ea0e6416882eb05be19ba168c4e51a1e24044e482d0894303dc21243bd89421a043da81c7251e010c0bd8ec922a23d7c05d849118ea0ef2250c82f056a0bbc02187b502f61282168c8ab05a112860e3928f1d920acc8a882271ebe02ec25084910936127483d8e3506e63fbc1b0482f80861ed40e3928f02f6454416f80bb04aa344c7af47b5810a010a208c1c708210b4607787b505a220ba4a7d0e3149921d62918242905719cc1548ca688234a3c208404380862066300874c8fe71fcc17b466f84aa458c7c781c722a22ea4337882b136108e620c82391155010e02180e481e30c7c07847ed892212547b047c5856a0bda3d0c42f1ed516a6266808e8597190c31e82ca8a7f253c3f644e59f9a1bc4339442f89ca3aba037c7a10a7d010e03780ef085e089c8ad92e7075a010c15782a905420bdc759915d0f6d010e0378227075a03bc217915b25ce010c04d81cd082216a43e2409b83ba03bc17b86430c7a1f4457d404380de03bc21780bf1272089c1b481fd03f63a648a8915b00860d9417b82ed0a9a392443a809b209d10be03780ef15d5104640c822685a3006405c89ce85470a8c16881ae876f257c7f7406f856a01ba11cc5d7220d08d68ea8cf280df458c113806f054216dc11a8239017e33cc5c9423980de089c15085b722b608e40e786891eed08e6113806f169608d42178b5d1262458c3c4841111560eda11ac22704aa46b486c82f1263e43d4340807f13d101be8b1915b00de08d405f915117260bb43db82cd19e508d6159806f22b6089c5ae8235039e038425092e70f6d08d653d91631382343c7e684a117261a04653801324aa3a8403a8667207d01be8d68255176e089c1cc8213019e08d46db823105e20eb402e8cf323aa106421283fd00de097211acb5d235a08d412a824922c6456c1da836303d208e45eb86d084733d647848cf3220e48e43098425003645ea11ac4d104aa089c0ee82b3047207f411a823104c23914178423984aa03bc68190ad09a209548b181dd07320ed465b8239059a217c75084150cce2eb412e4cb7996e0bc2681c3ad22b92fa67ac92bf17d12bce4f490390ce5289e7c29282924b10a45794129944e2494094891698eb3a1463a864697632ed45d84cff812a48cc1224cc3897a3dcc5464cbb899e17cc9198e3e868f0f041a3482b817620aa65bc5510a420dca65ac343068200249654c8581164c72641cec5011d31f68e18d0098e741546fd4c7193063c144c54c6794ce45c45224c659f3e191a630c95922e22532568c4530ed10b4604a82d11e262b423f6d22912a117062e0841686b71fb41ad4c3f9dd625c21adcc3f23ca0d6a32cc4a7265110de0478254835b17cc2f49010812f041404b413b8cc6196409d4097812e10dc0d64c5d98ba348c25c8d2498bb12dc25984b11a4d30d68748ced096233aa30fd0571dda091430f843a98570c048ad8e991f31309e86c8da3225930261b482548c5315e431447e98fd23022469c7e9184e06ec4694c278fd2302448f4953a036254a60ec6c119ba12dc6c54c17a55633aa096d00702592da66d88b691b25304e27e84851e011fae5e387eb18010b2e29e82ca98173f7c6254c0983863c3a1adc35b19052dee3f291070baa15345bd4be387e2) (q (ReplayFast.packedGroup 6 0x3a641de441784b21b421b7c0df017e0c1c0ef823b12ea1092106c259034a146c1b7825321d6090c7d48893099a002c00d836d1ed60e641da820d22f2084c3688d8919d237347838293022a326a106c51b0486004c95f8903213a06943578043039a08347ce436f8aa2146c121800b1f52069400d825906de119483e82dd112610642948f9711d629ec32d839925b10dbe20c851b0486096454181a51f520b7484e851b0a52010c20d86af073206c40e78cb70cb509661b7855104b20b8c7d4425984b20dbc2a8909d038e0b8c68e841084b30dbc17482b7017e154484e81c703be4a3c0ac807904b10dbe28d836f04a642e405f9151017e0c1c97389e7038e077c4f188411dea08ec15a82ee86df204c5cd836f12c2468c1da902910050dbe409851b084a105c1b748138a36002c9109022882f071c00980bd026227921b7c1df10c6071c28d825314fe46e412cc18525cd05860ef9057217605820a1c0bf13a105061599236825f3aec12c40f78282267407b80ef0732470c097856b06dd050602782b5009e0acc07791f9249a24e438886c301ee03bc1cc8143009e01e440991db00ee47e406d805f1742105c1a291230922126c95f81411ac226d20a0c4190222050220bc5d7082a105c2fc907f144126761cc91db0286175c197849122ae41e401f814301de105c83f8ba1009e0acc510494f817e211a07bc0ef009e2e840a185d7129e347403c80770732476c83c832f1736124412a9157082e03dc8da8a7a929f0e644a7412f8732050c05f8e6d025d253e5048374828703bc8fc8d23249a050c36187111271050e69180ef23f249340de894f024e017c3338142927333441898a6487fb2a0c4a1412f87fa03bc816894f009e3e0449c8079043e42148af8669025e006c119823b220a0bb2097c04f00f203bc41b91bf025e17e420b81071c8629ec5d0499b94820e845214947919e02844a049339f460952492cd39044e25c2227c5d1087105e60458a8d02f2143c128865f089e330a488c08b0052034c1a8917c91e7180402b48bf896e15f472f8a9c916b084c027488d81a63a42434c0d32305200e86f836c86030bb417a83011d650d46392869500920de41a883388fff199489a91268ff7089c15b44a5875212923efcce918aa09446e5460f8c1e0cbc2488bdb1c52109401e900501ed183e1e290d684ef183c13b8fe68deb458c15645d5825a0f2a131c26304a9174e2e983f307da37022e9cc9907ca326a2c6c6870c0617542e990590a86244229bc09115110e461c78761072103e607c8bde853703bc14d88f289c3146c5ad8244834727a40d1446f8066094437a8a8c8737043c0888932864f156c1cd87fe8537267c4ce899b037e28e20cdcecb16b5015e283805701de005c29d885480af066c2c3858d14e629d4191858f2646152c077907500ae163c14d819b0b0e005c4d8832706ce4cf4270846f05622e72270cddb24da443c45a8a1708ed11be97c906d1bad0a6e0779075033616342c384c5002e14ec02b8667128e103c53a88548337163c2838b250b1a066c29b8b2b100611bc598405789c2152c2f5858f0b1a161c434829b0ff60d9c53a87df00ad21a627080108537161c2c6854b0bee0a6c3fdc89f0ff625c2429c2211ab51dae0208fd8835b132c0d644c381a6130a384c03d1c851b7e25b86de8def087c02746df951a320454e46d7970e4be2357c51b2365035606a87e688d3211491542bb8b8621a2076c861256d02ae076846922121a1417180ab1f9e410423d817f223e191c30a82bb05d6343c53d89c088d317e482042bb81563f3c820847b05d6055e85c817e81db02ac15d80ed254e3f3c820847b02fe055c322842307923a9215dc3691f9d02ae7e780ab06ca3f3c055836301560aec17582e31dd90aee82086af0576108c5a342bb8d5e410431382bb0bea307215dcd0f02d61b7c15d8d0f189636346a58cdd0dae022401990968577343c1ec8ce518a2354c6de82bb08d11b7e0b58d891b96355c6998c5485773f1c15d46af8d0a191c30b86130d573444192cd8517c627c2076c3651f9d02ae17580ab01da4a9c1718627064a18ec31e86150c260dcc688909f1bf231741228ce119d233b46728925199d0c963428fcf01561aac1b48645047f33bc67483f119b903b607682e30d0a08fc32386151bf20914687423fa0823f3c05580ed02f615341da8369002e223467c40eda11e214a055c685064a006c7e7904108f60ed400b800d002a05ac17180ed078a08fc3e486af15120ea406680ab1a1e379c322854d04ca1c22357c6630fa21aae6b1864681573f3c1d483b5064a006c00a904108f605ac34282e301da0f1411f87c9019a095c07e846d0c4e2a2445f80aa8cbf00cc36f8aea815732a44e4876b01561aac37486af1b22353c32f8bf28d5f1bdc357476b98aa310c626876b18a12726019802d17751abe62189c900661abc0554a89a02a1d8433949c99aa6355c2148458847f0c1c5408aa3047e00cc44f8b2115122c34055831d008e3222192c3251662435c1b98b190c8a0fc459f4325a08217e41748fcf076a0ea47d282e3254e410423d868521ae0dcc4e485290cd219940bd8b891bf244ec56d83250f8f274c4e588c30806276a192c6011f7643cc38e869908460f243e383251a82420c6cc488d884622324e4cfcf076a) (ReplayFast.packedGroup 6 0x2e1e0f58d5e96d707ac66c4b6983d6404209dc1eb02752d260f59232874b07ac1d24b4783d640624b4c1eb12d107d60f581f4968b07ac759480f83d6203a5a1c1eb1fb926d60f589b4967f07ac71948e183d6238259dc1eb1cb92cde0f58efc966307ac7bb4b2b83d63c62592c1eb1dc12c860f58ea0963307ac7cc4b1783d63912587c1eb170d1fbe0f587ee80b707ac02d43c183d60f0236ac1eb0da9179e0f585e695d307ac5744ae183d62b82561c1eb15852ad60f58ab4830b07ac0c24a7183d629c253ec1eb14f929e60f58a7894eb07ac53a4a7383d629ca517c1eb145d27a60f589e893cf07ac4f3410183d604023c9c1eb0f2520f60f5883c8bdf07ac2f7459d83d616723e4c1eb0f9119ce0f58672835f07ac0d74b0d80d6246a0bac45503723ebc75b817495ff07ac8f28a7493ab27544ed425984b22702572cd0f11ca2b5663b8c91193a22245e34acf834e490a55fc1eb16b6091a4eac0a112b523664ea911713ad235e04288a311ae22c488b88d8954707448288ff50156021417385f915360da49484a9b8bf202ac2118cf30b6a021454d88e51c5a0fd42744a9b9942326c1ed8c9692cf07ac4b34a8986aa3962540c67904f526c60f589b094ff07ac347811f01862a2249fc1eb127d29de60083c307ea0fc45e3887917dd29ae0508bba94af084c0278d38872340b44498390917f22fc7db8a8c89f313e436d4a21808243c24f8c1eb1d7927966878db3189e338c6a88033097a34f24f1c04106e927460f5808f0359267e6d884d71b2525d687b8b6292e712f425b8dce81af02cc06b48af83920ada44fd07b092a4202157c2af115e2bfa0f5c89f167e17dc0f58abf15ca227c59f8acf162e0a3401b8a8124ea2cda44fc1eb157e0fd459841eb95ca2d1444f81ea8c1f183c04241eb95362c5c4b9908f167e07ac5d38b3b0c5a2cc24b9cb45113e2b945da8b1892c314446614947880a41da49cc16f1835086610c8b6a922336d40698c5a8ba30dd41b983ab21bd113e22785d107ea0f7470848fb91e64ac2469d3071161232653589408da70bfc3698ea88f07443429786750f05231e07789d91202276c68589ba81ff03bc141921b213603fc88d48c5821a0a52431c863193a229e30085f70e99218e4318c7690f71b3446a487580922442139c27314ad20be63b882f10c7084c10d8841809e2f1a417cc9b099e32842668c9f18ee20bc6498363192a30948b6857d198120be64d84cd193e31dc0bc8c248a6f42fc733828682f312f40bc41ab835614da234c1df08d11e7e43a879e8fd31a1474244a588a212922efc5df105d16a6469846d0fd115162a285a890730c745a1419b81de066a336c20f093a0774248866d0411207e714903c860b0c1481b48138492388a054c30501510c1e183924687a703bc46442d583ba0f4a010c02105a9161656a8fc2835306a42c248039bce343a3f7c6170fdd07ae26081ea8ec3431c43d4709899623ea2ddc87319e513865088a0b17420e745c844a5837e108440f446585b225ca20bcef70df10f460208e4284a7251c4e0420da22626920d2c20d08460692106c6850a9a146c0ef84170cca08342218252841b105c3b0820d0a9a066c28d85290486224c00984a522ba231c1e844178d0a153484e851b03be105c7d486191e35105e12986850a9a146c0ef863908850abe0d981b5036e229a129c1a504a64274342851b21720da42a680ab03be217c042853721b63a92129c20d0a9a02ac0d2909d0a36077c20b885f12ca3a84129823d058a21142dd82af06ce3e0a11ec51b0486224c11e44178c32094a1dec839077a32841ee8c68877b0f6c1fa8c2886df0f6c5e742af918a0f2400692d884a73bb456d823d80164b62106c601034b146c0ef820d033206942a684fd0d0a0da41d4823d04a6394c8018443236109664a38c0a84a7427428d81df1f524a7c30c8a2f161d08f60d284fd06ca23141d483690d0a153410681cb032e08f484e851b03be090c7d4801300362a0c30c8efd0b0a0f2463f423da13a146c0ef9246841b3fd40d2cd1321d5066e129823d21d608340cd81a501b6146c0ef8643204908f60cd8d12841b066c129851b16923a5c84e81a503be03840cb8b930a9a18f4321820d04862584072801300360eb41b48efd0b0a0f24191420d8a36094c5a48e9701c2065c5c9854d038e0bb412c820d04c208f212cc2530a362d2474b909d034a08ee02182b6841b09b41028e4883372f6c20b86f70476105c06f804f00ee0da41de820d017e0c1c12c81a5210a023c99986690cca15340a1836f0d5e2b6c27082af003641340cd441788ca105c1064465877a11941068261060e29da357c55105d9119610690851d3208ec1cc841924ce34e479d4417860e0694021423b841a0ef42a882591daa105c11d82ec882f08341de854d0836077c0728837060e146c42f84171756050c8338424882f0c1c2b98eb2877b094c106830704b210640d2851b120643ac26683bd082e0e642328043194a3a6479d44659b9a33a46c4804f00f2084c78387d7052643c464d44179b5e039407b86f720010ef687584cd077a4a641de90eb099a146c481820d04b206940ef823b017e1b447b7905701ca106c41b80f71cda1c24109810714f62da21dec3650732146c1068259083208a420b8f6b20ca11043328edb0dee))) (q (q (ReplayFast.packedGroup 6 0xcda000c09700b6118c22f8001039605fc0ae83348003085c5a6805b22562a94025800108c6117c0c8864f08ba297c528886b029e0574605817f1252236c0cc81c914824ba40c384cb098e2d9c5b28aed069e2a320c3c18710a2126c2ef83970b8210d42f34217812e016c025846308be118422e84cf042e0d8c19e8a5f14a22964435814f02ba061c428817f067e481219ec217066f072c0bf815d08c6117c19ac3a9149d085e5528335042e05bc599433586c60da42318ad915be2b3410b8457157a12f41d1409780b62a943ed87e1012e1ef4111c16f042f118c22f845d12aa25648898956812f05ac55287e1042e1ea43de804b20f21f6404b874f0ea61c9437183350f721eec19b85f50fa9025e025845f08ba116431383dd012d085e3de83e90fc1025e45687ae80b72c6c847804b954a088c5a0804b0f721ef43dd861307ce1ea41f887db00b61ebc04b889f0f59025e02d87af07e21f6c231909f210e1f541a087d880b70f6c3de404b812e2d04231804b00b62c145af836315fa2e045bc87330dc612e41288b1480b70cf40258b41012e12e45af873f07be2e6407e87f7006a1d041958b810e36016c34a821716e512ae22f845d264e0d5452f433d8096025c5a084ab0b7e118c57e8e750db21c945bc833c8957025c5a084b90096118c1b18afd07462e02025cb41012e12e4231862d07e20f6c1fa84ab00962d541b18af507462df2255c3e707e218b425c846316b20d8c57c83a316fd012e04b8b410c5a12e4231804b0bca1aa455e836309551aa6231836320f612548408aef07462db22f2c223169a016c1b9404b8c5a12e458d836308c6012c55e84ab959a0e8e1288b128097427c5738463006609445898b8300962c2c8768a91068343f419b409784462cf202dc40506fe0d0c536809708f6016a19ec36317010cde1288e82866b0d9c54287b084471aa43948b41067a17941d18aa90d5e2b1c5af8a850e5e1c9c11183db16a9088e3ed8341169a088c26290a516c9088e3ed8341169a118c23090a5066e0cd47498b650092134c584858f0a12088c5474341a1021014372849d094612542558341070a2c5a394c5e5168212fc3a087288fef44ec54b472996820fc455b43a38d520e8a2f2c6a90bca2d045a883f117011b968408405093a382c4d746af96821aa41fb83f516bd1aa65a08369099a1ef483d861387ea1f822f2c3650fb916ee73e90a4867b2ab43ee421788c61184990404b89ae118c2308217009607b4394833c89fb0ea47bd44e98a8214e44da448389e2295a1dec39908350a7e26a829e82d32c3c59540a98a5e3d3a03ec3bd1f2e1a140b4807d0906154400b84fd076617940548cd3057718ec33940a985762dac12a407d82d2120c170807d1c8e003486e800920f2170c7cb801715461a142fc85e909fa12041d48363032a065c0cc8f591a2e479c65a84e9056e02a4156863b24ee20aa274c5c30566211c31d8799044d124e1d985471f2e005c88884930aca158c2dd448382d201f47cb801701561a141de84fd09020ea41b18369032a423c7ac863b0b8617dc59290791c8e1b94422800b24262b92227cbd513810ef62fc8168873713a44cf8c9707b632820b4c07d0d0a391c006839b02d215441708e850d5105a61cd868502d241d40558aa318ca0da41b38547034a120c5d98195248a1eda1cdc0ab010a05a430083058736113c93f8ca082d3184c055808500fa3e5c5518685065e05a430c82e10c8e0da41b381a509062ecc0ca87b7248a0dbc0378965010a0ef20b4c7f712ca02ac042807d065e391c00686af0d520dbc00581691f2e0c141de806e860b1a142a8864724b201f47cb8017107644244b28e47001a002c0048aa3075211ec65a830509ea04d415b81af03fa48723fbc0ab15460bb2357c0ab15461abc3f446a981562a8c3428ac30d5e4422309c3b323ae4442182c613002e37b4054830509e9164e5e9893917850dbe76f8ca106de2f42249c3b30b250ef61de80d311ad10e63548183111231ea1cdc44f087232841ed8cbc847707bc0168b00818f2d6c80a407d8a9a1a14267864712d2186405591091d0a0cb4249807d048e006c561811d105d01f62a68685099e191c4b48aa30c3202ac176832d09923e5c1cd825f018e295c03e8227047626621cdc0ab010a0e6a290c2a10b6d0e6e34284950a9a133c7428f09221214841b887f7073620be26784c9133e20bc64e499f89d20f741fa8dbe8a43153434284cf0c8e25a4551861901560bb4742852121be1fdc96b49699546153426786850c8e1864055825505d919ae6718db117ea267c33548d394ee2fea3fbc4c9099e2594651439b972625a423d91aa84770b847b687f71352154412a822905d6265431388f5010a013c1cd8c25193e31dc5e38cc311a6143473b41eb83d608ea07fc1eb01fd302e0f591ae826707ac0994b5b83d62d6a0d6c1eb035929260f58a48973b07ac5ce46d783d61b5a165c1eb0595010e0f58042868f07ac1a342a383d60a8a0d1c1eb034510460f58410905707ac415435b83d60d6a579c1eb15e52f7e0f59042979f07ac65d4bab83d633fa2a7c1eb0a9d281e0f58a0685e707ac179436b83d60daa5d0c1eb1a4122460f588908b0b07ac2c244df83d6137a5c9c1eb197d207e0f5881e972307ac74f4a0d83d628325c4c1eb1f85) (ReplayFast.packedGroup 6 0xcf21a7c06f05d608e410980e7002e02ac08d912b069e0cf48ec85f900ea22ac928434f9f4e01ba19ec65d0cca089c4d9866906bd08e617182eb0cca1974334806f01ce005c055800b001a437411c8d0f069e089c4d9833d21ae0d7e1b983a510e50d3e01e833d8bf2412422742398cba19a40d5914f227904ce2b6844281870dc4776856b0265024634191ee80df030c04880e70156151c03782fd012208e2037c0c30a9a151c340833d0bda2b8420c806f0a52039c17480ab0b520acc04880170dde0da41b283bb072a3d1c1718b450cb64a1c4288a7b0506418c212433d867a030c0738b7a867b024440c42fd94f61f02061c06f01ce005c17e910901860bac11a80911642185c7da86811322006c561839a81874424175806f046a17b434082e3056602445908ae9223a29ec40189c0812301bc073801701223c2406182fd220d04ce42589e48187039c099806f0122442483080e7002e0bf4340817b02fa0b8c17582e90156030c86b801b13ce0cf463a8d3e867b032c8ba849120f5030e3408e85221241842d4841902120dcc1ba8eed0732030c19e8383035e048468089271a6200644688a41111627d219ec6811bf231d2061d1090186396a099c13320190bf628285010bd62f7a09ac6171ff902462a6853d174e039c048806f002e0b8c0be817b0c8618f44f38a71035e2ddc09a8227052f18048d8413584420a9c4d99009026a12b442f8ee5204902465d382970a9a14f42a380e70a92005c05582e301220cf41b6847711aa0e2c17e433d8a9a14f40738017015643541c382fd90be2d1214bc54d0a8e039c2a480170156190c14b90d5070e0b2c5d08324852f26b40fbcd831b6a075e1f88dae8353409c59140f1a04e2c8c4e0409181222b6a037c06f05d2075c334865d0cca0b8c0be817b01e2069c0d481a70cd20adc15680fb1d02435c19241a9939a2e42078c06f02f605f433481a901ce0ba405581af056e0a9c2a380f1220e295c20c918e83af0ba415b81d703530bac03782e902fa44240d48d0f056e3cbc34080c7054e0e5a0d4c04f05d6234c073902681873d1c0618c7480df206403740f18c7a499c4d8406f8d020bf417182eb01ce02ac19e80f1225606a47d48f5b03ae19a48a78573055a220474083bb00dd075e31e8f2e835303c419e82fd03520bac88486471c5a45b41cb85b3069d03c619e82fd0352305c02781a91bba44bc14b82e3176e0d3c53d85b3052619847408c2f199e2f640eb84d919ca022402380f103ed0d3e17480ab07de0fd4638433d83520b8c1758a57067a453c8978ddd009e0fd4652433d85fa295c15481a9168a1f7c71683f522d90bf617582fd03520b8c19e834f229e44bc1fa8ddc869f06a417182eb05d202ac52b88af02fe057490d8f9507450cf68958ce918aa092c6ab88af0de10bf60d482e305d6039c00b80ab05fa0cf41a7861506bd0e8e53d8983131626044c4861112f50e5e3318fcd035609b21afc1a905d6343c4578156869f02ac07382eb05c606a400b82fd0c8e0cf657485290c7a2d1453d833714ae3b6c4c588b7131a2604686897a866f3d44275820f20da3d3217ec595168a14e42a0885e835306a453d823985c63a041cd41a985d62702073c2e303520bac07381c705d202ac17e915122b6104405f817f06d2423c687909f00820e647848239008625bc52b9263230e128217ec1a905d6039c1b482fd03be195217ec0e701ba013c03b80790352071c44a89e721ad06a619b80e70732071c17480ab067a45448b1915b018202fc05e82eb05c6104417e85290c8618f429e854d06ca2cdc7ac834f06be21fc3a281a90ccd0d7e8a880bd017e03048b180ef103e2bfc688434f918e0d0620c920885fb03bc1b9834b1a1e0bf48248e8c85fb26f448289eb139e277c0de82fd1ecd0cf619b804f01ce03744f3807902350cde97382eb22b605640ef88071562343a073c1c7229205fc0e380e70176106c0728079066e030483f8e3d15e10cde0e380e70176030420d80e500f2452497388791c7a2e9c72392db06e10cd607280e7018203da194d1d301ee0392111ccf101de470a10bd1e114ce115c4ac41c98d0e17a457085f70bf2132c07780170b8620fc4da41918bf233e204bc6390bdd012e016821503d9000600081c900960fcc1f08ba5173206445b9809704462eba04bc00100960fcc0e482171749012e0e4809700022b6456b83d915a60644565822300962b720c8caaf0321088e00084b5154a00d42dd832a8097012c04b81c90bea2b5a0e4c097039200020c8c097000206440e4c3ed07ca2b620c8c097000206445c083f3159906460c88aa5150a1c9438d80970002072410b8add096a1d0210bc5f500950726000804b07e607242fa8bae8393000425a91248323025c0008ba507e62b5a0b2c4cb0c7e14f41e084ac812f012c0b2819100020ca404b837282cb06440b280010652012c7e9843b06e616ac583416594a61f741d4819100020ca4025846308be11841b980970d12021421e81651e6d06463ee84ab07520214255868908c6118479b84231499025e2d68a928003025c231846108ba000452c83a91499016e0ae87aa8003016c10b8ac7154a00041118b5e830f25640898a108003085c04b804b08c6117c22e8001030e297c528886b029e05741bf833f06be0dca0c3c09700b6)) (q (ReplayFast.packedGroup 6 0x81c5c38e8524ca0cda105c0f9159105a60cf8e37088647da07cc2130d160c540cf8157009e18042fc8b3502d206445958b210012098407c89c11a1e37745cd83f7125d067e105806f17cd06460d0819f0cca031c72d416984260c5402786010bf22cd40ab8e37163230ac0c891f702d2084c027868b09c243241dd8f1f06d2094e2308ca482d3084c18a8191161e083c027868b02d230ac0ab91ff04a601bc180d2bf0426013c467890f07a23ca2129c6650bda0bd41808a9a83230c5410982db009e30ac300825302af084c345831506d6055c16d8191010a29ea1b5c5b7243605a20c8c2130d160c540ab82dd05b6013c2fb85f906d605a4311819086d717e42fb82dd05b60c54109804f02ce064665290450da1055e18a82130d161d8422e806f032229ec10582130bee013c2fc9263062a125c2fc85e900de38dc0ee81570012004c58791bf175641147a481ad1a1e22aa0abc20f0cda126c0ab419184261a2c18a845d00de05ec587820f18be084c18a868b08ba05ec587820f02d2199402786d7194a1d843da8b190cde38dc59a91d5051e168466f831b08d22cec3e4836b21ae0642234cceb0966134c24882570cca01bc109804f1c5e333c60a8cd52572166c231c36908c30fc4497445d8ec2077402782f517ce117c53d8b231cfe11745958e2f017e18f4687902688bf17a411c85c30b8a211222ece7f15062cac80a866c84a7094c33743378c06157c8ea833688b323044df89c3137239544e244438dfe0b742218f470417082c58c932b1ea1110e29290b9059a05a21ffc20b14ad0a8e01a802f00762ee212cca7f1d2906961ff844311d10466811819b00160da45978645003601bc08a8a7b0232084c12c4119a046002c0cd851b2372006c03781150482186400981a505ba01bc15b85f902323cbc3008a7b24ee295c4c241a599f6146c120861900de408c04a80131126077c1cc8d1305460adc797858924ee06945f48f5324ce34e2151c51b05ba090208cc2b702320a8a227c0fb2069110e0878113121d0ffe087811112810d765ec8d431776066c3d2412d8ace15942b18aab09c2285c52b86010bee49b42218a6f16460d748e3812d17e20ffc5fb44438ace157c2838a1714de0d74697855f0ace141c50b8a6f06ba13842b28563088633341478d2b238e04b41ff8d348887157c2b38507142e161c2b28669042a110c8e583ff19c9110e2b38017107e13842dc8a7b20f610de1cc837486bb49b41ae842b87d63b1a1c5c60101de036c2fb804323d613749329163088619a41d685751d3207ac1c5842b055a098421b8d0f0b662702215c0bf0542099c2158b8b19590e2e2fb80db09ba03bc02191eb075a15d474c81eb076a02fc8a8882124ca458c22186691cfe454c1c582ad21ca204c86c834118f90e2e1308d0f07162bea221c5f701de036c0218cd28877102421243d1938228542978a12878317ec2d691aa87473ecc5799016872f174c64783e91b0d0e2e12a8d0f1a6d0916880824486bb159c2ed41f981de005c27f85030d0e291c43385d9107a141c2918af310aa29d47338d491fd207e2155c2f121b20bda143c02d1a8909f64f4923a820f006c13e824681cf1904322863b0b8a0a1c523835d04aa17e4143863b0c8a190452385c505560d7408380e71e86343c82441078c760a1c3208a470bf216bc2e281e1107e21141c581071d0217543d083cc871701bc04287cb05571714320863b050e291c1ae86450bf231142fc86450b8a190431d8287148e0d7403782aa86bb16bc1628bbd003611a2155c25511ca2072143c06f0c8a17e42d78e2b22b2426474d8bf923ce0b841628287188a24ec47288d8850f3a6c2d785c5050e00347238e2b0f95046623d81d281cf16bc07381190511039e0738119801a3e9a073c2ab0b5e133c0f0811910a20e8c073411981ce16bc14382c5099e078408c42ab81ce16bc14382c5099e078441f811984720d8c43240e78b5e0a1c26786410c76078486685af050e0dc403e82ab05c20b14267917f00de07841ae885101ce046468783d107150d762d782870c8218ec52342ab899e16bc320863b03c20e5c4d982ab095a08e447b885107460d721cbc2e1058a133c320863b0b5e07841cb8a2f07821784277883f10a20e8c52b8d0f0c4e01f44258c4f1b66338c4b08d50872f16bc26781e1095a0e5c1aec35d06e10e5e0f085af0c76133c1628397095a0d742938851074701f41dd439795ee12b21cacef111610e2e472884b19290e1e5da8cec81cf16bc0f087a7224e133c42840c381de005c41f402384ae008c422406f8186039c17482eb071601bc2fb8387002e21b42e185c50bd20adc05582e30472217442291fb0bc60eec46a8dad18c622aa1c5c5f900dd0e1e322806e818701bc32280c2870735ec676828d193d000600086d286bf0004314434f800241aa0c9c00103250cf6000869c857700043b342398c820aea061c0c300de18ec5924133993e0fcc6e540c38472039c055833d0186162c1dd40c385c60cf411c82eb00de039c055816b0a0e131c332865d002e189c09980c2847308e419ec0e7002e2174037423985c60bac07380ab04720e641b885971dda343c425423985c60bac037862702d60cf411c8d0f1dda453c1b99079044d0cf61b88eed13c908e6037823901ce005c1a783c51f4e) (ReplayFast.packedGroup 6 0x9545a483cd08be24ca1e6c5f900820e3c12a8b49007a002c04282df02fa488c829928f01e2278c1b983bb07020d5450643cb8a3e148c4d843a3913a0a3c53742a7854e097c0d741a7834e3c821c7c04114110dfe1bf837286d70eb486f4357943e058a151c2a316222f740148c32866b1a043e88672862f02140378fda839b02140e381848063073401842fb98ca0bda018cc77006230ba0e6c03720dd06fe48d88d1148228f403586770f0106ce80682268327049c00c418d95fe0f3207fcf310201031e2b485671e6102be33c818d112d00060e6800107320d5a000c0b900020b9406380ff056a013c15882d90f1a02bc0b181cd01de3a5c5568c2b1d3202ec52b91eb1aa902be1738937132e26dc4c981b305f6052c05e81251d2e1c1c057819281ff00043c68a10818f02e400081cd056a013c15889791d2e458c74c921518562ab405d88f904aa119469c9239136103061cc8334800302e415a804f05620b9434582d90002031c47a891701822462063c2b5009e0b9400082d90d160b9c06389ab145a030451b40c7856a013c172800105b21a2c9018949126a252c060c27105b2073474b80bf185603fc44e400185b20ad407789851402284c4878941140604940df814b1d2e02bc05f800113dd02f60a5900a817302e415a82b101d225c205cc2b5009e02f412481cd22c6456c74c8411062e031c37889f1058a2e444d88a5701722d2406043578f1a0cd20fbc28d178d02f605e8d0e818329ec4c240bd9a46073407080c1017a3f5c0b1824901de0ad415880e9250902f669181cd01c202f4060824906d20d747dd82b505620f4c0748c2b12ea305a0ebc36902c7075c64a816306ae36b20f7c5af01ce171a0ebc1631b5a075c6c183e51b5d075e0b18dad211e36d41f38dae82c7058c2fa81d7213e1bba0ebc1630bea07da0b1c1d707461bbc1c78bf51b62338c64a8163080a0f2c6b8828d03de1b844a3800d1f4e0daa1d1c1d719c60e8c1ef41d78bf236d41e8804103ae360a1efc38f0cd50f4683f8162874717e491a41638bf2058a1c7c38f25820e3c83c86ee871f00f42fc8db50c1e360c1ef907f1b550dae6d887211b0645045fa435787d236ba19bc6ab2521025e2e1854d0a7a005c42884ad12ce025c27a432f94ae21ec8644329a46201944a8430199da0a3c6bd4269987a44c2119c48b1575083e078850884172a241dd420782f605f40d740f58846414a04ac03b178900fe01c803722d500765ba8053007e006c00e8207046602541b4820a812b081c5ba823306e2013c103820f18b2200404a824916ea08cc626850f20ea315c61784b7043e310426c805301764ccc1d6880f0686432c2068df905720b146288c2518920a3407a420784d2007400d8b7500a600fc10383670417066c419420796ea013c05d9199010e033c10990750602081c1058ceb19c626741bb835719c21dd4739430196ea02ec027821f00a64ccc2b5837084d32dd41d68e7b065d083e0438207009e084c5ba9075187630bc1198c4d18aa37e461281450dba1de41074233817646641b18357133a313a107ce630c5a41e462d420b90522a32103cb75019e013c109907519da31644b990ae83f323c46e44105820a46f20b2c673059229e209dc13b0c7e29cc0b241f5972e0e3a078c5690d0e03c40778017136213fc28381f51792148c42a8a750bd62f9412285f703f20b94042830483f303c428382b703eb15a407882b1173a03c427f850301de005c2b489b110ce17ac5f285f703ea015c2838687041608cc0fc83a3040e2e4c182909f0ba1082e078805704a903c634385691e3e14ec077801701e24ac4343854316864092103d00718a504c6209840f02623bca0d4c4bd04a2197a0d1ce511709067e21690b08323086c45f4157998e258a096c5bf1941040e1cc832881f301bc63240f189d221b2074c0f9062a084c0278d390c021a2c2408213009e03e469c85eb01e205a434580e9035618042fb812d136209a42db8213009e34e49368103034e030405e8ef31a1e0d02096c213009e34e4669815681e303e4109804f1a721804077850301e216dc09689b081d303e4109804f1a72180418a868b01d203bc28180f1034604b62c58485025903c6109804f01f234e428185f70c0217ac12c8157261603c42c5856720f63ac453d84e081e303bc30080570bee013c4d88fcd1a1e03c20abc213009e3b1c109804f1a72180493685f707d629ba096c12d1d6103a607c8213009e34e4300926d0bee29bc074842a8207084c0278d3909e2040a074c0e90426013c07c8d390bee180418a84f10d16334c1b481a304da26c40708fcd1592040e6878213009e06a422c40e981f2084c0278d390c0249b42fb85eb062a03a42428eb102ae0644109804f1a7229bc18a88210f82040c53d80410855064610991fd009e34e47588485062a03a40b48821135a1f040818a7b0b3a343c16d8fe282d3292426291f31689055e109804f01f234e47588601090a0c5485e40f9841603e4109868b062a067c0ab804f02d215a40c89263121e108450841918dae06444d841698416084c345831502d203e40cf8157009e081c1078013161e06448c08301149226c48938d5b06e50c069178ca4841f084c18a8157009e083c6158300840f1a2c18a819f03ba0b7422f820716564be492c420780de)))) (q (q (q (ReplayFast.packedGroup 6 0x295c041800307320142001c0b90276285c0f4800306ce020c0c681e3073203444498a5703ba06c404940d187320634068808283e7161421a90f883d3020c0c681e3073202e40aa8cf08007020c0c68399000603462a1853b10163c72028c2b103b9000e09d80b9031a285c0f18cf10106295c2bb83990006468c009927711f5000e1cc8a57110e02e41b680510cde404c06880d3000504ee1cc818d02aa020e0c683990172235450f81e903c6063405c8a1f06ce020c4978ca511aa04ec26583f1166904ee1b385190172154c09d8253166906361cc80b9098a23cc46a860103ea0d9c0c641e38a8a0e6405c8a090a960d9c46a8a1f0d9a07d452b40b981de02e40278c82817300040cd80ef08360da405c834108b106360c681e3077a287c027822a83c70e645048c128363295c1508fef035d024e0c68fbb14ae146460e924125be021c00980930f9e19b4809866f0542034c581816b0f6d063693388f323d6023c481863d136103866218ccf17d6352c2618d2881a3404c12580d101ca058c2b880e11f76130c45c8d2904363564262818d079d03860b1824b06ce353c04580e11ab206c46a6837906a221d439d8215074e34a42bb8d5a836323cc5a740e1843622e2068c3690496404c0148fbb01a203842c78c1704363d5471285431a52135c1488d4c81a315dc068837b182e086c743806f035a080c89740e186f602e460b8fbb233e1b0418c89a9090607cc46e8a1301c2078c5218c2f199e2754195806f05b6013c38d89af146a43d45ec87b500c609ca070c9a911ba284c0e081e306161c44373821d00d624aa05cc37b182e3eec8cf8399019e02e402780d106ba26a44958a43043619bc65281bd199e450418580890e361c8c38a87250d660d941da875f014a33845328d310a260d4c238906881a3066c05c804f073214a406880bf1e8e396c07083690aaa06c47c2845d147503460cd80b908b20d041bd8c17009e0d741cc8529230e0e24279821b0cde329466f8ccf009202241b48fbb22821c6c39186950d660ce4068865708bb14a41da81690fa629021c4c529071111661bd80b9033614a48af8a5713520e264cc83991cd625f21bdc3690c0205a21a0c04f22c60e641da83ad00ba0d04680435782c61fac7fb80d312220a4c617433f944e34c2197c0bb24450c1e1cf8ed8848b108c5944221934222e41cf89a883bb1a1c65841c98c6e05fa07dc1691a2603ec11081c913a246c20e4c1dd0a7a1f944b3920081f728246898169056604fc42c81c9044e03ec32291b081f726bc95c82f722720bbc8a283c501f637aa0e4c1df0a36066c8758e6f060e090a0b4c04f141207242f5816883930724115c92f24c60f9465241c99412344c4d48399027e14a44cc81c91342156c7c241c993520d941cc85290752269c0e2924f0aba25f472c8f472002328c19f8e48827f14a45648001056a0ac40e4832f141203a4122807f13520d9437f900112e225f445c89a7027e0dec743822b24210cbe0e482b5009e0004564836706d213341ab832f00fe07d65c781f486af000456482b5056207241b482450aa2287c1728085231a12a465c424581d20d5a0e4c2b10a9603a415a8577087a0724122413b8aa2005c04b83890275110e04b83850275015e02b8a48872f174c1cb8d8885e700047f58a410be2294216ec98f130225fc4c38747131109160428971231a3772120cd09087a09042fc918d010a3284551820384062612120d30b135107268ff81c8826304c417941c98886342417382b103920f2c27f82dd048907263f2858d0b8a17a45a481c9018634b450d8240888717b430084430f260b9c16e874b0481110e20c9164887b10f4174c2e91a1110f67d289a888672f1c5f6828d17b1031e0638ae8885b16fc08890330e221bec14a870f0efe1c54365867908ae20d48c286310c122a72137c45504dd10ae0a6827c818f0a0c063854e882317dc2088d8b1b9217e41f28dc28827023c2f485f3168d104620885f70bf2370c84783e9193910462fb8dc8881f12f4710440d840e39fa1f9c4cb0e12154a186c60d061906362c388fa81ff03fc0c6424d849a3ee41f98a9e85ab1254251849d1a0a0b5213cd14b233610ca12dc78f04f2096a205c3a10e06063c4414409831e1c0a203c8dd11a20064454415f8036057a202c407087909365d181a7834e09341288c4687fb0c6c2598e40850f4c9404240d78742035a01dc03b050d031e07780c687bf2b844f043af837a0eba165c54d05950f4e0ef8bce84df09bc7d7818b15721d621e8c6ff20010e3e1d4816286bf39fc01e83fc854f4c444c2427da2963f4432640a98372115429780a90ca64af2131c5bd0cea13c41af85c90c0507a63668a56835f0bbc03782ec834f31bc1258d6a80ff0eec03f412199de374c6c78c5b166a11aa01ec04114120e3c020803d236101fe46a8162807b095400585ff0bda00f491c86730a3e488c042403d807a0b94042403d84aa08c43008419079a00f40058009021202040bd817d034e01fc58f826314ae06bc4cc89ab11ea048454041a7879a02040be817b0c0217fc2f68041180e09541c78249007a003413e81e91946102c0d7825f034e1fea0f4c00f007a07a4153822714ae281c27242a782fa05ec004804104be0a9c0d78b3b08120c921e6c06f01090e3e007800b071e) (ReplayFast.packedGroup 6 0x3bc00185072046004c02985910b1239bc7e6882a80a70134022823c809b00642b4804500a203bc00b80030a86004415a80f1009a07f41a681ae809b15a428380ef04da06cc24f40458a960062008c01900060134555820103f607fc008856707560842008c0450032000c0268aab0402004436a836900b201542069290808b004c00c854b000601340048aab03f6408c100801100b201540288fa5008a141c0778213173630740b184e119e23eec8099161040e0d5c0a78af0809b000c15a80030032141c029821f01de005c00980510a76150c04b804d023e152c121885f0f461d4434381af02b6188467a85b90ace1624200409780122e6a028c0190a960142047d30f0d0e0acc3cc40578006006428385770426104460e84f70ee61b8c77f8fe119b9014600c85470f8a000a00dcf6b1ef20bb200cc051011e0d9c00c8057000617dc0d6801b044d023e00c84cb00a2391c004808f0aa20d9c05c8057000617dc0688b070b560acc59280fb11aa0e4c912405780a20d9c068808f017209a403f40518826006200dc0d10172023c03f801912ce025c2d685f9059d006606881630036023c05c8051060626b446a800304261f0402b80192002224c7dd919f01920894051813f182d03260018213011e02e40288303135a006c3e080570032235480088930192089c15986011d360c8a064cfbb1d8229ec03d80a301c2404c12588691999006604780b900ae1f0400d80511d82000c109821f0192448413f8b2300f61f5c06988d107ca458476188dd02460062064c0b9011e01441818519035e235416282c705920a847a387ed0aa601bc32181d31661015e00d80d106d9006e047801701a202e446a84cd00a20c0c1b3801b020a068406481af02321f044d6800304d2089c30085eb0bfa140402b8ae105c61884510810282330e4c08a88a109da37bc31041159c4e40c2082c0b9011e235400b84cd01a2014418183671cae21448e7806f0ade145400d89ad035e1f041408f23020744bc53d8ddd238e0a4c67283dd19d1006e04780510606034405c88d506ce0e4c266851b194e408c83e806f0016006c08a82fc81f7058c068c003056a000c06880b9011e0eec10f9001023103461b480d10c0203ea068c003056a023c05c8aad020a0eec081836506d204a406590011cb220940688d128253023c05c811986d20e642948119083203ea08ccd31023239ac2ae8a4111a2070c19f411993ea45c44fd41058172023c55683bb02060ddc1b28369020a396408c815918ae312c5dd81290e3645020acc1591ab237446d38bfd1b162e3401484bf0e590566094871b02b245046c08d4b1afe022c28981a282b330045fd83f117dd04a634a872502522e144388bf2825336445c68d4c820b000c11380b9011e0eec1c2801705963fa2081c08f002e110c0d6408f820a023c1b481031f050416322808f155a06b2081c08f0336000c0378aad06ca129c08181ad0085040e03b807902b2037444c89e7111d023e00181030a8a023c07280791c8d040e0b19149033602e407280f71ee2040c001800105ee06bc3db854d0c7a078441b828110a20cd205ccbdb020a02e40b4812900fa04142fc80fa82d304a45938104825306b4082c12906d23f5c03e89ed135e2e9c17b81cb02fe04141cd412980060ad409d8128827f02b43c84129811e04a482982f682531a24047812909fa0bda094c13f0d12023c2f68423083226bc00b852905de0bdc0ad932503960e641b281c9080a042471a8b77156a06ac8a1860502521f1c203816914b624ac50987f1148505a60b48a3b0032248a0b4c55b0806291451f844b0f0504fe159800281070bdc0e581c880a30ad4001c00301061a14028807d027e17e40b4847c827f000c041807d027702ac7c1408380a2020c0d6808300a229244d780030d12259409d85ed16d213341928efb252104ee0018ac9083d020e0018083017317e45568b288107014400180b901060c0a049cc7704363272041c08f06d23f5a028c54b00060ecc7d285471fae0bda001c05100062ab40b140518106000c0b1836901f6024c00181630172020c1b2807f00a2396437f8f470a36005c2b983f306d20346379832480a3020c05c807f0126000c0b183650dfe0da40288529230e20e40688419009e0a8c09d89a9134e22e44be888b12e104ee20c82a1183a24bc3da832b03b61c6c2fc82b1166a16a42d0833f0aae34c2068c00302c6020c1b480fa8127020c049836901f6014452b800308323cec20c808300a202e40498aad14ae26a41dd900100060ac4068897711da409c351896c81a3269c45c888b12f9024e00181628107000c0b1854b031a03440d8804f00a2063406892631a2604ec05c80030126020c00b852905520a8457086730a8e181409f83ab0b52376481283211e2e06fa0c6c051009e063465285f9009e118c59a41b181d20ada0c6c003083215dc2a38f3b087a459209dc3690006152c041809300a2295c06885ed0ce625c42fc8425031a443c09d82d304b2496a0c6cfbb225e3e0c17483f1251904ee7e6867281a3151c68980b90006024c0418051002e14a429d813f056e409452388f5135626642de86050c5d024e2c48162810716440b14051800601442c7816280a3000c30081d702d2058a001c399031a020c001868f1e6602e409d8a17031a)) (q (ReplayFast.packedGroup 6 0x3fba021c4211b8200643408001000617e4632402788420064000802503d617e40378085077100863408001000603e200cc01900020bda00cc0010006002c1da80250732454405f8bad01d9003e53284210cb1002e007804120fe00948b183b50016003c2128e2920f612441d68789159e0d148a88e7e801f003c124800b083201cc1b483b5073200042fc80190fbe38b4400862d1f9a33cc6334019801617e42ff800f00020da401280bf0492454417d400f8032002c2fc80250002003c0058419076a0e6430082b70c663cea007c021001e002c20c83b5004a0e6400085f9008625ba010c0210015003e604800b001e0086300800b004a32942fc8b3507ea218a007c025235a08a41b183b50732003c01080190ce23dac4c44021804a456c1b18f59141d003e00782e70032002c20c83b507324222007c36306d2033c00782d08033002c01285f90085003e2138025235a0ed4368400b804a03bc007800b071613242fb804323d617f400c916309bd006600585f70bfa3cd4006909f07162e24182400b801e0004039836306d20eb401280210012002c0138041013602a415b81190be617a400080cf00321fcc313863b08be08e459b9213188a029200cc5e901de006208cc0a900020adc04d85e9004201041b483ad004a03bc08c8019a35a089c12a915d164a0b3400c4119876a008404d80010be617a4020800906c60eb43f9863b00362cdc1e086668153026c010832d00020da41d6802501de02a408f85f3023224fa08fc24901360084013807306c60eb41da8025019e189c0738dd9196a199c052cd19014a398c3bd877d0d621b8c7258bbf186e3a0c63540a980020ed41cc80a901db412468040a5814a341a054c021008200041b483b5004a1fcc03787df01da24a422988e881370084020800106d2475467987f3000200940f5802100820da48ea8cf30086002c1b183ad076a09248ad91ad0102119c89684410152026c21c86d119d102a61b18369076a0094067915b08821b4416840219c8e00947d38363075a475424a8491000207ac2ec80a91ec60c145bb8021039a02fc45d40a99cce376459692e2801f003c24c8e46814b38046fe8e8f181d01ce05280730152000407789a9075a0ed41cc88f5023e2664927855b1341047e0de81390535029605480a506c60da401280cf18422f0c5f08c110982350c65940a986d200949448369004a2ffc039811f01de356c1b480a91a3e08546a3411f8992009483d91ac81530e2c4d8860509e200041b18369075a0ed41cc88eb023e048c63080a905e628ec2108a388153239c48f80a908921fbc48e4123876a23ac1c584f106d20e64077857f14ca38c44ad92bd0fde29a208fc00100e61324077829923d620846ad80a506d200940f58107a2c609540a185dd020e48ea052c0730bee00941b492890bee02941da8d68814b17e48478369004a331468d8c6d1c32306470e816f04360292039c3690426047c84780730bf231b470c80a502de3312052c5f906d217dc70e8c6d019e346c81f91ba80e70da4000908f075a0ed401280ef00e630b45e181371256248c4948327123501ce847802506d217dc10980cf00e6307c5f085931a8646ea039d08f004a0da45db821306c601cc1b4908f193d01ce039808b07d2380a039c0cf026e01cc35286ad014e02940b787de823f009402141199752020208acdd307de327a05dc0bb1d2e2f5a082c50f09ae0c6c258876500920c6c3928693077e205498e410381020bda003c089000e44fa080c03d1285037e001837481bb02cc4414025804a01e406e80250006343c1da904881bb013c01281030426037406f80db01de033c00186f7056609546878267075a270486085ff06b629c453d407980060952012c103009e01e406e80df004a06141cd4025809e040c0128363076a077c03b807901ba037c06d8101106e2d6c21d8e47092a47545b040258206013c03b807901ba037c06d83ad0336077c1b980250132437c30d84350c3e0584268894e804b0eb41b9809921be00940808d94820717e4027807901ba037c0c28397009e01e47d340fda14242fc14140fb822204b2078c673085e1102054c92111fe02a447340eda2da350c09b903e81d7001405340e1838206dc459403f807e31e2068cbcb051a300a066c03319950326692832301fa49ba02ac055081902f62c7858b01de005c34180ed0bde191a05cc85d0471025e35e8306811f01ac4204059856a0b941588057836226a2029c1c30661014613780ea809b052c0db812504e20b0418886490c961c1405e40458c92194c2c1401984720bc2008c279086210a47d040038032000c283804d00a601442a1853b008a03bc00b82b511f605542b28057002239bc1b087ff06b215640d7401180ae0064001804d01de0db455580112261015e00c804d0006141c4058011011d01360298051009a0da41b2801100b2056c7b58097022a015c2fc833680af00642c8805100b203bc00180970a86005c0268589002220ac28b84d30a760da410f82a302b6014c08a821300ae349a04bc04d003203bc1d580110a86011400185071cde03342c8805100b2056c037853b06d2162400b885f0ce633d47bf861d0686025c1ef405788223f841b480531f76015a04bc5f912be2cfc0be8ea480b3011400182b5035d014e00c804d008a) (ReplayFast.packedGroup 6 0x3e1cc805101de0ad42d482b3008600cc28386870ca2003c185871515321ce45288a5f145224a47e08125033d014605280ef056a16a415980430066141c3438651001e000c5ca8213073201448b884511bc901460b58a6711b627fc5288a11145224a433c8f8d0b7e0c3c09287f102221c4438a870d14b209ec37d87391d76175c8948419052a3f047de86030b8e092c257865e808700cc28386870ca20ad40778c391482291422880ef056a23440e185070d0e194451d8a451f5a003c3ab87351f820d2c75d8fbd01661c0433b80530086253450280511396093c81d8f3f147e18147bc4051856a141c00192b71ef20acc16f8a3f144a3a8c518404381de15dc15a88d10386003c2b080b3148a216c42b87371f5e4074137845500a2022c3ab87590eba027c75d8eb50d723ef476c851304b6042c50240338a0e1a1c32882b501de01bc0198057187214fc52082b3008628945a9891a80af0ad4077806f0066141c343865100ae25641ca8957088a3a9a02bc2b501de01bc01985070d0e194402b91370b02138202bc2b500de00cc02b857710de0ad4283800310da10642c0825c80af3d9452f403380062e543438e850b86171406181ef25da0edc176400f856a000c5ca86870a0e03bc46589f5001e27f4037893d0ca227dc24989fb073a3d92007c003172a0ad44fa867901de232c0e0850701760c4438a875f120e0ecc25289fa8003003c4ad803314ca000452183130e2a1d7c49584a500f1003e0198a650002114c007892a800301644ad8a1302d6044c00088dd056a24ac042808f135100ce02b80c112b600cc521800105ce0b6415888dd142606945348a35239a28aa019c92b142600cc3f8842314b500ce02b80c112b606dc185870f0efe1c4437d82490d12000c4378a130b021fc45308a5b0bae00cc53487e90c2e3fd422f8195032e03c403a403392b619e422b803304fa16fc31888350042062c462850d11ba4ba44278f2681830b9449580f71485015e02b8a43018224ac07bca130fe203d452d40c192b6015c521800310de284c17b82ed0b0229843f481671ed6039c22f88930f6d015e15882b500ad01e60378a68806706f433c83110e2a1b2c4ad803300ef115c8c2403380660e640de867906221c44361895b17b623740698b29048a106452d810f024e04f2019d02f14c9007609285cd0576169414e40198032002e00e800300160dc200ec01d00f2000c01080db0a4a026401981f900ee002c903801d018201e404c852502020b3407b8b210e9903de00e80790a4a026408082e10016008432e8d6501ee0d5436841018182013c00e8079043e000c000824702020bc203bc0c1009e007403c821f0006000400580770b62091a080d109210901de00e82df010900ce060804f003a036c0018c35043e084c0108249006633ac6668cef19da13643bb81188067000c02782130182007412480db0066373c6e88c5719823722019c04f00060304109803318b61b7c6e940338182013c00e80db000630d410f8213049200cc62c8d3b09f22baa019c0c1009e007403c809900ee084c124811f071a18b4019803702da3094080807a823f013c10986df18a904662be882d19d1030683c8118803b046483c800b003a058c0608f9700024c9417b401d81de000c00e8d0f13b6071c005816301b602144e088e511c6486200ec04f043e002c0b181cf01ee40040cc81191f9200741c841198016037a083cf6b0f3e44747fd40f981de005c1e5885481cb000c2cc40cfa00201fa064c507017f000c79e40bb8006165a054c399014b000c59c409b99a6157a040c5b70c8d01ce260840e804f309c12a8237158900962fc85f31e6d008e00585308043002c0b1401981ca002e00585e90016000401285d903d5002e001800b06e6009c0018019004a00848a88ba9065d00860118073004a008400c80010006002c12a80810176134491c838b136101ce0118027004200640008003004a03bc2638255010202ec178923906d6026c11385f300e63a7204dc0190006095400080210556009405d8081247203bc15b8b250dea0e048ae4023804e0294054809906d6008c04d849d06d60264001801923da009400085f3056e041c27382051d3a091a04dc49d004e009400c894f0bee091c311822709ce2c92011c0a906d60264052849d004e0094000800b01de07ac05f820509da091c311809b0046032205fc003004a000405281eb093a009c00c91ed020d02a603c8018814b009c001801923da00948ad8021000212b405285ad087e0dac56040a5804e00948b1802100320004001800b01de021412a82ab010202ec91c81eb055a49bc04dc5ff164201ce1c08890804f000c00c800b23920952010c02100de02142fc80268087061c753890c80471054012916280430eb4000801905d6000c01281eb0bb20214005868122120dcc6798ea524de0e940f94019803201bc1cc8023004245c40428419004f002c1cb4021876a03bc53283ad0046006400083b507320084073867d00de23ac18887110df616f44ec8a51125228444ac80270ab604444628f87028e09440b8402780de284443589590b02297c3db845f026a1e7a010c0210031008e1da802300022902011c0011236006403780190d02000c000804318ca170c2e280270bb208e401180e705da0ed429f81350f3e))) (q (q (ReplayFast.packedGroup 6 0x3dd40a681730d8e1cd43a481052215006e007801b1b1218b45f7802d189646241198f7480370fc43ef8f92801f003c5ff80a30041003e00d8dd30042003c43c8dbd07b6372a00dc02f001f00ac02f92891b1a02e4687801b1ba6003c69d804b00aa01646e54055859a015202cc0211a1e0924083907307b236f202ac2611649012e015805f251202e468782492329003e62c802b00be4a240078dce803733b46c690f30e3a1a64015805f251202e46878f071b9e00841808219003500be8478020805700ac6c6802f0bee33b46e990f30e461b8c02580551af60c04859821302cd01566878249126206bc1588d02809700240158d8d19da43cc39186e30bee31cc6e987fd163a012c10983011a761cac67b402ba13e008601080371b9d008601c90fb0042363464f8bff224a1c8c371802b1ba62acc676402b804213c49448ced007243ec0108d8d193e449439186e317fe00ac5da8755070616bc01c802117fe3164498800f21ea34ea01ccc9f19da00e414983831ba601462d780e7032d00e664f80391b8a0fa46e5403980720084676803717fe373c02881871b36327c1f78dc5006e373c64f802117fe00ac1f18dbd0de649d469d4051993e00845ff81371b8a372c1fa80398bf2374a01bcdcb193e17dc1fa8dd2804300846e2803920f20452010c0db009e084c64f8dcf19da00dc01087230dc605143aa8cd7070601446e94021993e33b401b8dcf009e084c010800b20f2366c6e98293234901462d7814312620a2201cc1331b1900866c68c9f00720fdc6e985f51b9e43ec195401b889e34ea007c4d900523f846c640098012006c158800f01c6016200dc0090562003c34380bf09fe140c2fb8601062a083c0c6801b05b2031c010816308fe138417280031aaa2a0c53d40218012006c16c8687031a003c28184ff0c02083c18a85eb0562000c2c5825501f20f2c53a813080371a1c004818d0bd60ac402880bf001e15dc0d8843d02720bd40b1858b0251004e00b82348013002405d8399001e006c15b4009801e069c28180db004202fc2c581630272138430085f70ad2000c02a926d0012004c1b8856b0446095401e90bb0132250c16f8e43023d004e0098a6e8013003c05f8163027229bc93684e10ac615a40048013901a0fbc75c4009802a004c0048163017e000c1b8856b0446488c08e40558bee003c71c815f0a6601542d94021801e0adc01080e4834f1a1c0c640bf8d1a180405f40b181620362072c68701c9057e0078a4a8237057c08d41a393b6274c1cf80c0819b12f406641a1809e2fea046c08d0f660526059814b0292096a038c511011200a403886970d421ba43b28277045d015e78180178bf2067c02b85e9002d067e1e6807d072d066e03386ec83333f544d44017802e01fa0cbc4cf0b8d06561bf807e80670704019415f801a057a0c6c0031cc9061e10d823a830b1e546ae417f87324c920b8c3a110ee30c20b6cc2f19d633743678cde82d3266c075411b807a046a083c893020d00fe01f8c9c822f0a0c14280151dd1038e00180e3022e0ffa04ac92d135601ac064403f91c6058a01dc095007600fa0a2c973028902e61c38d8c802f005c05c401980324b42067c019019d038600c80e082cf0064153416180320882051c0190145057e00b815e81ff006407f415b802e101203fc01900fd056600c820a82ab00644d6414f802e377a0a3c0190f81050e00c83c4827f006468a413d8032287a09cc019142d04d600c8f10825b0064734412b8032228a094c01717c9019600c8064824f00648134123803222f208fc0171099046600b812a821700641dd41018032074a07bc019119903c600c88ce81df006445240ed80322302075c01911a1032600c88de8187006445c40c18032230a05ec0191195005e00c8016815326ac22b89348017002c5ba40a5801e0002048c57d0001023e18c8f0b255101e601680d301d6223203ac489154101662bb824100a3014402bc5f701de005c00185f910d90146001809101de005c00188611d11010e53787eb05263ae2010c3990037058c1d9801b0086003c0b18021056226644688a41123601ac0378a450cee0eac51d84211c75006e158802100860ca4468800f1332058c48d806b00a23b6400d40518086246c4a68a410042234400789990d6e1b0c50284210f99010e00780210612014402c82af0086269c46d892900d6015c35c871306150166028800f02c6008402189a711b624a403583ab14a202d4793806f14cd015e76c816307562942028d171083201440b1802100ad0146010867f057a014446f40578006005c05e886c80a301440b18687000603bc02b8e651845015e00789ab125a01ac0288fa512ba043c5cf805388322ca2028c399001e26ac1d58a55016a4ba449640438766058a019c1bb1235006e1d58a3a801f032402180330aee0ad4109800300362ce41cc800f08b63a9c4948a670b7e0c342168a3305be256200dc0c9008600cc15a8003172a03bc2d480a901da006c0848df9001e3a9c5338a110b7e0c3c057871114be1bec3cf81a70529006e15a80c90066000c5ca804301de16a4177816301da014400d8a991086297a00dc2ef0c46006c1b18893049901467538a67142216fc0578a5f05662fe41db400f8066085c07780330a0e1a1c3288051001e058c89b844b1845) (ReplayFast.packedGroup 6 0x114c98c875d0d721d5c380867b00060b9c16c82b1056a003c0038421021e465a003ca11037200040428915121603bc3e187bf121223bc0a5904b1f5605d40318275013e001a055c0f702563c52031c0630161025600b8e84811b1e3c023808900520232042c0f102124b3c1cc9113141e02147eb8a04810b01f40268003073205fc4a0827906960dc2002c2b1056a2b2402785f9084618040028bf9010a29ec0b380791801021607d8084800b3f5c1d4807d159217e420c804f03a21a4405580df019202542df800501f70b94029813681932b242fc804f01922b242fc90ab0785037e16d816705ba0f0c5c980ff14fa099452b40ab809e01f404280ab02ce0dbc1e483c7001a125472392908157021405580c986de3a6c0c140ab812a03ec66488e880fb01f406483690c8a04ea03ec19f015602143008685002e259403e86470b6a3a92064c07d01bd02e60898ad08143014c021811a80a7000c0078053009a14bc000405380de06941e6800322d90136496804d13ba05145228111083203a453380c9000204b44ae80a11e96303452a404d80a603240008145148a1f9c38987850e2a1aec33e82b3145a049408689fd2042013409c80b914aa1c647d88ee7091a066a026c053056628b40a28a45142a03a45338689022210640268f3712b904e60748a67027a00040648145148a04344fe8053056628b409287e70e1a06ec17c80b3067a03a409c8a66821b014c1598a2d024a28540a28a4501d2299c064800102422574246804d14aa3f9451b40539356051452280e914ce03240008a1500a60e6408683ae80a703a4533805302210516088841901d22b245334139829a444c531412d81d20484533410d821a04f2088c145146e044409c812d01d2299c064812112ba0b6453589dc825b285400180e914ce04844ae812d05b204348b689dc828b04e46918139022203240dd82b1145a1b1450a82b9022203a45338a2d04e23ffc52e842301fa301209cc11101d2299c0008a450cfa05145cf41118272291404a811114290516087813c8223000433e82b3145a0494088827a827b04844ae40e9827a04e449680010cf603241d080e908320512074c92d000219ec06483a101d205160b8818f1f3503a6496819d0bae04f4345846d019200041d082b513560ac451685cf13fa05140b1805501d20f44067838101963e241aa82d50c4a19ca0a2c92d1356000406483a1027a0ac451685cf13fa11b409fcf4700a904f652280c900020e846f0917082730ad404a412180de24b40908a450002285409c80f514b904e6088841d0325048603782e50006003c15a82b10362048209bc003001e01fc037802119de3cac4ee4135804233aa048c003001e058c000857d0bf2024203ccbc707ea2fea016c02d19d201541bb8003001e31543ef8a8d022a1b640b18725026a2de46d2402d80060154007824919d212f45fd802d03da1b8435886d90e4a0ddc62a8b791b4a04d403c8162826b0d8c85a40098012068a099c009033104c60048168825300240ca4121801230fa000c0090001026e004809a8033002400c40cf8012033a070c00901c1047e0048160823b00244d440ff801203fa08dc00913b5045e0048158822b00240aa410b8012214a084c009028d041e0048cf6820b002409e40f9801204d2073c0091041039600487e281c700244a240c78012244a05fc009144502ee0048a1c80ff021484785f920a6000c05d8afb0012199c03f90491e72046a05dc0090bf2000c1248d0f010a05f46fc8317202a2c9482282430ae601fa048c0911b8637441f38dc88123024467540b9801204fa04cc293000902460488003001d02466e88529003637241fa8c9c80db000c021c57d001d00de600862d17f5001601b8005008622d459a40438006003c6778d8f08d6316a01bc60124de00160489075000600dc025816318b6000c67790e914f6300465080d3000a084c02185b3022e0ae41628184800b0944546846f22ee1b84002810d0d4e01b2025c00919de41d4429836314de012c62d40918006003c6778ca10122058c62d8dcd02de02e459a80988173316c6e6816f0006003c67788b5013306a41b18da881230024001800f0122374203ac4d9008e105c27d405fa1b20a8408b40598012042a02ac00900fd00ae3c388308043028c001801b803600ac2de802100aa01ec3b58c4b07e2315202ac02b0036008414785bd001e12f430080550ed61ed46bc8b23010a06440b581630cbe0d8c6b740558c0200ac00d8021051e01541098a570f6a0a8422782b704aa03a202ac01b005618040078a8d0db61a6436e8779097a11ac6c590b51cc21e6a015c00f005617e402a860102410156600909f1ba22cd40c8816306c6012e6d4802f82f23732015c01b1392003c25e8bbb18b617d433781ed0dc21c8484787871895006e00d85f91c59006e2de800f04a21f7c015807b003621e41ed8c5080571f7c00788010ed62e2c5f18c4a804300840b1800f097227240f886db0d321b743bc801b213e00ac2be882d150e329403a402b803600840b1800f097227240f886e10d62427c0208bfd1b92315c771816b07b6390c6dd4021801e272400d909f008204241b180210c5a42a41ed907f1b41008625c89c903e21b6439281d517f632946e48da518aa06a46598cab0a1e32145bc808b036a)) (q (ReplayFast.packedGroup 6 0xbac16f804a805300dc016805500a627ec4dd82df005100de49e89fb005a02f40e080071ece1c4c3c2870f0efe1c5439c86cb0e221b0c02a867d022616fc3188457001a18d4304860702ee05cc296809d0316062401b80d316ae241a01bc653008a205c40d89f90d3e00da02ac04d00fa27ea023c4d5057500ae030802a805327cc029802902c602f41cf89f7222627e402393251279011e3068e7721a209e2014c0bd073227cc306867900a607043ce87150e1a1c4c35d87390e021e1402a855b08063d2c7ae802b1db2442c1a78817103614ac04580290092135c023822d0d360afc07982c2808f14b43068885008e39da02ac3a913ed012e02680bd005a114476987590efe27cc3068811000d00de88989f6805b0094052897c804b084c012890712fa01ac05e4025805a0094345804f000e0b944be8315056200dc52b85f70fd60d7c5914037809e001c104828b1cfe10ca016c0531375009605e897d004a01ac4834025805a27ec03e89fd003207040008025127a452c38a86bb060e27dc889800d13f1009601689fb00fa27f40278003001e009401b402d800200640168f65074202f2016c019127a01bc1898715017a27f43af84511da500ae2ad8730801b452c38a870b0d96115c30580af11360f8c39e4009805a084c015807d001a014c0018601213e41d401c804b090a058c00480c1009a272c89991131276275c43e827901a603345ec404b8006003484f8039005601f402990750bee1804025803913ba18b426d8900805b00ac0068053000641d42fb8601213e00e40168b2880570034029811502c6000c006805320ea17dc84f802b007200b6025812700f100ae0068053000641d42fb84c904261404007814f005600b2006c5f700c601642f585fd0006003415990d900aa180408582f1004e414c067400d8c02132404d8165001a391a031c007213e29ea02cc5fd00b2180484f82e1000e29ec03e80031d020204733866680b3427c30086be80ab427c2fb82b50562039c062800680571dbc025402180e607b200dc01b0146024403f8003001e00847968cef186a0164029802b0ed60d8c6178cdb19c2076c2d0831d0a1e2c4c73c83fd06ee136466f805d199900ae5ec800f1e5a30d466e802b009a1c6c03e8695025201547f68cde80b304d400dc003213e17d406d801b047d006600c92610109006600c81310032016403788eb010a018c4a6844908e605343ac8eb5121a05ca031c0590006015c51f405980b2253404280e500320164475806512a611d407580630eba1ae44cc891b00d6102c204813280c700640984059803204c40b58065010a03944cc805301d6000442b885b0066272c0748447147e30c430587570eba3aac38086b913ea018c0b180590ae6032c03a8069027e3e2411482c3146101d60758001161a169a034c18b02a605440b880690d3501964cc807500ca253400c813101120574067805502c6045c7be86f31091022604280eb0386039400c813108f21d7435c80d9016627d2032c0eb003204c400c8065010a039423c875d0d7203640c580e50172001a042ca41003300644cc8075961a03aa00cc0750d12000403e805301d6013442b8033139619d4042894d20a603d499282df09fa013c00c8a3d07322f045188a3b152a18342ad83071da2025c35a8333097614ac15d85cb011d021603e804d08ae068203ac04f00ea02140e5890d178d01d603a909f011101d603a8089211e107a044c04f17dd02168228075809e00045fd801981d600cc03e804d0896115c51f894d222628ec18386b50e6a108c00c8f5c80e3014c0d8897080330d2c00c405b8d92001a00cc15b00b5001e0038019000a281200cc01900e2282a00cc0010cfa03c4042855b0032160c3c58717259100664878823104e0064003807d142a000433e80f1010a4b24030c0b50ab619f40e082f90e2a1c3438986bb0e721e14183837d25d6018426b852d0a56123c27d86070eda0aec34a85cb067501c60008085071e001a00cc0710002006407882130cfa282c0b3879680e3001c344821322260ea427e8167009e0a1c038808511922f32038c00700fa02fc06380e3085602ea023c5a31829001e02989c1008e28440008085000e28140e290472631001e17280071281011e02989c11422114400380e905d62502003c001010a014c50881b908a64c643ab8ebb000e095c2ae80b1008e0b9c15880ed0f1e0ad465740479422114c00380b1000206e404293190cf602ac7558047056a263a023c0071422114c00080ab01ba06e433d808526323aac2ae875d0f0a2dc43ab8ebb0f1e13645b18ee70d72035c76b80df01621a2c17f875b0e86014c04484d916c612c402381d90e021064210807504c601c418f83fa8113114c06e81b926321d7435c80d7013e1e1433d8ee70eae3aec76b851101120764755855d0eb61d0c0b580c9021e0ad40c040ab81be284422981b90002021498c87591d6a05ac05540df9422114c058805301be0b6407640df857228442298007000215740dc808526321d743c286b90eae3aec33d8ed701ae1e3c7558ee716e22dbc26c84b10dd50326229876907f20c7c0a440b19422000404283b0800f28440dc8001010a114c98c87630e2e001c1898a04800f001c02980ed1422000433d88fd056a3c34035896a800f28440dc8001010a) (ReplayFast.packedGroup 6 0x20ad4001800180a6013c0158001024d000e00180090bee0a5a001c001000a000c00780530236272c060803312023d9c388870d0dfa000402980030236012c02181631012030440284b10af215ec02082130566271c00e800700760d8c00a8013005a143c026862b008e123a003c125000e019c01a80d4800f02b414f8fe0800b0004001801b000e003c15985f914f606bc02282b9004e008c01880570dd90006000807f000a00dc017800107da00ec00b8050800b17e4000c005001200ec014800100360fac01b40058002006c001800f0026001402640019032001c000800d14f5000600585f70001002e005801b000200248d8400b914e000601c8213009600dc01e8003001e12c400382b30002007c545876d0ee21a54353800b005601240ab86f9002221e4017400b843e008450c80111d3621e483c8a7a80030ad415980070096000401e806d02c600e4005822700aa45bc7f484ed19fa00641e980fd004a29ea01ec21300b2000402580030086058c007803b0426008c8cf92a9015a1c6c010872500ba3fc41bb8b79002900e600d802f007a000c01c82b3000e17e42ff827f000a0204026403d8096006c01782130076469c7f080ad09ae008400f86f307c20042012c03d044e00fc0124005800a3cb202cc00502d9015e002927c80ab095c5ae4051800a0f5a025c00519d501060028ae28077001466e4037800a339a017c00518ed00b60028ce8805700145ec4029800a33ba013c005199d008e0028c2e80430014666401f800a337a00cc231004900560028ce080233394002c00300420014029802300fe00540158007024e2c8a002c023000e01fc002801500562c8c10d8027003214cc271825507960044172831505b22afc12f87c90899006600a802b0745004612a8229004601fc00a800700f600140f2802b1646086c01380092242079c195871f0ef21c8c3598215007a014c0108019003e0b7c1188011004a1c3401b812e803f008400c807f002a001c03d8027001244840078053003e05ac0bd817d0b3e0adc1b980870bd6046415690bb04be238200fc2f10c4e01f4243853511d6142c21b801e8047001400380290bee0054015802d0f6a086c0fb4005800a00860108213000e008c03f8053002a2ed489040218042001c016c01514f617dc72640238042001c004802300fe009e00a802c804700240108007002a3932010c2b50056014c0038213002a0084011807f176201fc0298007002a3a0c370872122824482011c02100a6001c109802700a600ac01d8eff0dc21c8400a91411ad90086010807f0056001c011828f1802001c011828f004201fc0018213008202840b18015001e01ec1b1802f247d01060108053000e008c147888910f2010403f804b005613c4113803f054a367201fc00304aa097c16b89e70f92040c03e81008047012c010807f10f200546be8d7507aa35ca010c0550426001c02580290056014c5db8eff0db21b74392877900a20a34278800300a6046c01f84b7001e30941b180210046324a02ac007005200ac27882270006095402a81fd04c20f4a02ac00700960144146802b000e012c014801709e2089c278805300560a9456a4051802a35d464683e91aed009e5da80268097006c00385f90053005453d4027802a00ac0684021a11e009a00ac015056a008400ac015001200a402a807080530054004800d80520032010c01500960144010404b8ed60052013c07d010500860108015001200ac1138b4b060900860298015001200ac0018213176e008436c86e9000e089c1508027035e011415c800f0132321c5b78c24804f0a842908003004e09541308b20808b0b146814037816602dc0534015802a006c03f91b0802b012c02980370bee011400385af005617cc02a9237213216dc553801516560d1c4928a5715aa0b7c8c5405585420032025c0370bee01142d7802b044e148487a82c50bee00ac11390ff002a0a845a580530b5e17cc59285370f320d2456a81a520a604fa022c5f9006f014c003802b228e1fac04c8bb50126084c003802b01321fac75c872b020d00b61358dd08057028c0154017802e22b2015c02d20f200b40018009000e22d400792190132309436f803f06c600ac0bc8c9a805b00b40518053000e22d45da8d6c805b050c45a80050282028c45a80531346001a015cc931b4a0fd46d440298006017a008c30b219e0382006ca57000b0034002805312e200440068029020a269c026893500b60b644ca401180a625c4172800d91ea047400c81bd005a1a24061800d00223d9c389878509fa047c0154011805a0484006c93511ea00a400c802d018626ac08e81bd1ece004401b811f222600344d24037803200dc88992c3069609e44d240378e261e1400c811d00571fd43fc802b1341004602780c3005a23d4014804d004a047400c81bd1ece1c3475d8ed70e2a24d438580530022144408e80b3037a3d9c38a86bb0ff21c3475d8ed703b21b2c2ae80a904fa01dc046851d01b1004600c80f900220832016c1051ad23cea014c8f5000e00a40378019023a01f4091802d1ece1c5436589350d02000c04a8c8b134900b603e89a68053014c1738970804b00944be82b513ea00a4001802d017a00dc49e931b01d23e44224805713f100de02989bb0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28288 : (runProg 6 (evenMask 217) (s28288,get4 s28288 0) p28288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h70 h76 h82 h88 h90 h92 h94 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4260 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z953,(R (R (R Z5511 u36 36) u90 90) u100 100),Z953,Z953⟩,⟨Z2209,(R (R Z6805 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u124 (R u92 Z3117 92) 124),Z7809,(R u124 (R u92 Z3117 92) 124),(R u124 (R u92 Z3117 92) 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4638,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1280,(R Z5954 u70 70),Z1280,Z1280⟩,⟨(R Z2503 u110 110),(R (R Z7049 u82 82) u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u124 Z2682 124),(R Z7255 u82 82),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3589⟩,⟨⟨(R u15 Z726 15),(R Z5223 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2006,(R Z6615 u110 110),Z2006,Z2006⟩,⟨(R Z2883 u24 24),(R (R Z7523 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4378 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1005 92),(R Z5583 u90 90),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u42 Z2255 42),Z6883,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3165 127),Z7852,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z261,Z4728,Z261,Z261⟩,⟨(R u92 Z1369 92),(R Z6042 u70 70),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2533 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3351⟩,⟨⟨Z512,(R Z5011 u76 76),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6370 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z7289 u82 82) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩,⟨⟨(R u79 Z748 79),(R (R Z5269 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2050,Z6668,Z2050,Z2050⟩,⟨(R u49 Z2921 49),(R (R Z7540 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4458,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1071,(R (R Z5713 u36 36) u100 100),Z1071,Z1071⟩,⟨(R Z2345 u110 110),(R (R (R Z6918 u24 24) u70 70) u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u94 Z3216 94)⟩,⟨⟨(R u79 Z335 79),(R Z4785 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1470 u30 30),(R (R Z6115 u24 24) u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2550 49),Z7162,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3433⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1812 u100 100),(R (R Z6399 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2790,Z7355,Z2790,Z2790⟩,Z3694⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5330 u36 36) u90 90) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2121,(R (R Z6727 u70 70) u110 110),Z2121,Z2121⟩,⟨(R Z2987 u60 60),(R (R (R Z7557 u24 24) u88 88) u110 110),(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨Z146,(R (R Z4558 u36 36) u100 100),Z146,Z146⟩,⟨Z1168,(R (R Z5780 u36 36) u100 100),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7018 u70 70) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4897,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u94 Z1535 94),Z6168,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2623 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3495⟩,⟨⟨(R u79 Z657 79),Z5168,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1923,(R Z6556 u110 110),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z7451,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5394,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2145 42),(R Z6762 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3062 127),Z7631,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4275 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R Z5539 u90 90),Z964,Z964⟩,⟨Z2219,Z6842,Z2219,Z2219⟩,⟨(R u63 Z3126 63),Z7822,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4678,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1286 u90 90),(R (R Z5974 u24 24) u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2514 49),Z7069,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z459,(R (R Z4966 u76 76) u90 90),Z459,Z459⟩,⟨Z1606,Z6255,Z1606,Z1606⟩,⟨(R Z2696 u100 100),(R Z7272 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3596⟩,⟨⟨(R u15 Z731 15),(R Z5230 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2015,Z6632,Z2015,Z2015⟩,⟨Z2888,(R (R (R Z7527 u24 24) u88 88) u110 110),Z2888,Z2888⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5613 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2300,(R Z6895 u70 70),Z2300,Z2300⟩,Z3182⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u92 Z1376 92),(R Z6063 u70 70),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2537 113),Z7104,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3359⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,(R (R Z6379 u24 24) u88 88),Z1712,Z1712⟩,⟨Z2753,(R (R Z7293 u24 24) u88 88),Z2753,Z2753⟩,Z3649⟩,⟨⟨(R u79 Z752 79),(R (R Z5274 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z2058 102),Z6679,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2940 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4490,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1076,Z5746,Z1076,Z1076⟩,⟨Z2352,(R (R (R Z6946 u24 24) u70 70) u88 88),Z2352,Z2352⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z344 79),Z4796,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1480 94),Z6132,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2570 113),(R Z7169 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3452⟩,⟨⟨(R u15 Z619 15),(R (R Z5117 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1817,Z6446,Z1817,Z1817⟩,⟨Z2794,(R (R Z7398 u24 24) u88 88),Z2794,Z2794⟩,Z3733⟩,⟨⟨(R u79 Z787 79),Z5346,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2131 u106 106),Z6735,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,(R (R (R Z7561 u24 24) u88 88) u110 110),Z3018,Z3018⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z153,(R (R Z4572 u36 36) u100 100),Z153,Z153⟩,⟨(R Z1177 u88 88),(R (R Z5787 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7026 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u94 Z1542 94),(R Z6184 u82 82),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2634 113),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3517⟩,⟨⟨Z669,Z5193,Z669,Z669⟩,⟨(R u102 Z1962 102),Z6566,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2841 127),Z7481,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩,⟨⟨Z885,Z5411,Z885,Z885⟩,⟨(R u42 Z2149 42),Z6778,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u124 (R u92 Z3101 92) 124),Z7754,(R u124 (R u92 Z3101 92) 124),(R u124 (R u92 Z3101 92) 124)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4296,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R (R Z5547 u36 36) u90 90) u100 100),Z969,Z969⟩,⟨Z2237,Z6861,Z2237,Z2237⟩,⟨(R u63 Z3140 63),Z7836,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4698,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,Z5999,Z1298,Z1298⟩,⟨(R u113 Z2525 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u42 Z475 42),(R (R Z4975 u76 76) u90 90),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6314,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2707 49),(R Z7278 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨(R u15 Z739 15),(R (R Z5237 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2025,Z6643,Z2025,Z2025⟩,⟨Z2899,(R (R Z7531 u24 24) u88 88),Z2899,Z2899⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4412 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R (R Z5653 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2318,(R (R Z6904 u70 70) u82 82),Z2318,Z2318⟩,(R Z3200 u30 30)⟩,⟨⟨(R u15 Z305 15),(R (R Z4758 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u124 (R u92 Z1427 92) 124),(R Z6080 u70 70),(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,⟨(R u49 Z2542 49),Z7136,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3378⟩,⟨⟨(R u79 Z556 79),(R Z5047 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,(R (R (R Z6386 u24 24) u88 88) u110 110),Z1765,Z1765⟩,⟨(R Z2776 u38 38),(R (R Z7312 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3668⟩,⟨⟨Z758,Z5299,Z758,Z758⟩,⟨Z2066,(R Z6695 u110 110),Z2066,Z2066⟩,⟨(R u113 Z2952 113),(R (R Z7549 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4502,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z5764 u36 36) u100 100),Z1095,Z1095⟩,⟨(R u42 Z2360 42),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u63 Z3237 63)⟩,⟨⟨Z364,(R (R Z4849 u36 36) u100 100),Z364,Z364⟩,⟨Z1490,Z6143,Z1490,Z1490⟩,⟨(R Z2593 u82 82),(R Z7189 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3462⟩,⟨⟨(R u15 Z631 15),Z5144,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1894 u38 38),Z6539,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z7404 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3746⟩,⟨⟨(R u79 Z794 79),Z5370,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 Z2137 42),(R Z6744 u110 110),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3037 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4580 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1236,Z5834,Z1236,Z1236⟩,⟨Z2466,(R (R Z7033 u70 70) u110 110),Z2466,Z2466⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z415 1),(R Z4925 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z6203 u82 82),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2647,(R Z7217 u82 82),Z2647,Z2647⟩,Z3536⟩,⟨⟨(R Z692 u30 30),(R (R Z5198 u36 36) u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),Z6575,(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u127 Z2850 127),(R (R Z7494 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩,⟨⟨Z889,(R Z5427 u90 90),Z889,Z889⟩,⟨(R u42 Z2153 42),(R (R Z6797 u24 24) u88 88),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u124 Z3109 124),(R Z7759 u110 110),(R u124 Z3109 124),(R u124 Z3109 124)⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4330 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R Z5573 u90 90),Z980,Z980⟩,⟨Z2242,Z6876,Z2242,Z2242⟩,⟨(R u127 Z3154 127),(R Z7844 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1355,Z6019,Z1355,Z1355⟩,⟨(R u113 Z2529 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3320⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z4992 u36 36) u76 76) u100 100),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6362 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),(R Z7284 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩,⟨⟨(R u79 Z744 79),(R (R Z5258 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2030,(R Z6659 u110 110),Z2030,Z2030⟩,⟨(R Z2909 u88 88),(R (R (R Z7535 u24 24) u88 88) u110 110),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4432 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z5698,Z1058,Z1058⟩,⟨Z2340,(R (R (R Z6913 u70 70) u82 82) u110 110),Z2340,Z2340⟩,Z3208⟩,⟨⟨(R u15 Z320 15),(R (R Z4774 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R Z6091 u70 70),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z7154 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3395⟩,⟨⟨Z583,(R Z5074 u90 90),Z583,Z583⟩,⟨(R Z1788 u36 36),(R (R Z6391 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2781,(R (R Z7317 u24 24) u88 88),Z2781,Z2781⟩,Z3686⟩,⟨⟨(R u15 Z762 15),(R Z5313 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2076,(R (R Z6714 u70 70) u82 82),Z2076,Z2076⟩,⟨(R u113 Z2958 113),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4514 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),(R (R Z5775 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2372 u38 38),(R (R (R Z6957 u24 24) u70 70) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z378 u24 24),(R (R Z4863 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 Z1528 94),(R Z6155 u110 110),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u49 Z2598 49),(R Z7201 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3488⟩,⟨⟨(R u79 Z646 79),(R (R Z5153 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1905 102),Z6551,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2811 63),(R (R Z7408 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5378 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2141 42),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7596,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,Z4138⟩⟩,⟨⟨⟨Z179,Z4630,Z179,Z179⟩,⟨Z1259,Z5859,Z1259,Z1259⟩,⟨Z2479,(R Z7043 u82 82),Z2479,Z2479⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z437 65),(R Z4933 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6215 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2670 u36 36),(R Z7251 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3561⟩,⟨⟨(R Z697 u30 30),Z5207,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1978,Z6602,Z1978,Z1978⟩,⟨Z2860,(R (R Z7498 u24 24) u88 88),Z2860,Z2860⟩,Z3813⟩,⟨⟨Z948,(R (R Z5468 u36 36) u100 100),Z948,Z948⟩,⟨(R u42 Z2158 42),(R (R Z6801 u24 24) u88 88),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u124 (R u92 Z3113 92) 124),Z7767,(R u124 (R u92 Z3113 92) 124),(R u124 (R u92 Z3113 92) 124)⟩,(R (R Z4215 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4262,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R (R (R Z5522 u36 36) u90 90) u100 100),Z960,Z960⟩,⟨Z2212,Z6808,Z2212,Z2212⟩,⟨(R u124 Z3118 124),(R Z7813 u110 110),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4646,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1282 u90 90),Z5959,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2504 u110 110),(R Z7050 u82 82),(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z449 65),(R Z4946 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6223 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u124 Z2684 124),(R Z7256 u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3591⟩,⟨⟨(R u15 Z727 15),(R Z5224 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2007,Z6619,Z2007,Z2007⟩,⟨(R Z2884 u24 24),(R (R Z7524 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,(R Z5585 u90 90),Z1006,Z1006⟩,⟨(R u124 Z2274 124),(R (R Z6884 u70 70) u82 82),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u127 Z3166 127)⟩,⟨⟨Z268,(R Z4733 u76 76),Z268,Z268⟩,⟨(R u92 Z1370 92),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2534 113),Z7097,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3352⟩,⟨⟨(R u15 Z517 15),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6371 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z7290 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩,⟨⟨(R u79 Z749 79),(R (R Z5271 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6672,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2927 49),(R (R Z7541 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4474 u36 36) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1072,(R (R Z5714 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2347,(R (R (R Z6932 u24 24) u70 70) u88 88),Z2347,Z2347⟩,(R u94 Z3218 94)⟩,⟨⟨(R u79 Z340 79),(R (R Z4789 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1471 u30 30),(R (R Z6116 u24 24) u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2551 49),(R Z7163 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3434⟩,⟨⟨(R Z590 u28 28),(R Z5111 u90 90),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1813 u100 100),Z6410,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2791 102),Z7374,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3710⟩,⟨⟨(R u15 Z767 15),(R Z5336 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2122,(R Z6729 u70 70),Z2122,Z2122⟩,⟨(R u124 Z2992 124),(R (R Z7558 u24 24) u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R (R Z4067 u76 76) u90 90)⟩⟩,⟨⟨⟨Z147,(R (R Z4560 u36 36) u100 100),Z147,Z147⟩,⟨Z1171,(R (R Z5782 u36 36) u100 100),Z1171,Z1171⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7020 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z401 u70 70),(R Z4904 u76 76),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u94 Z1536 94),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2624 113),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3496⟩,⟨⟨(R u79 Z658 79),Z5179,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1951 102),Z6558,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2834 127),(R Z7470 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩,⟨⟨Z875,Z5403,Z875,Z875⟩,⟨(R u42 Z2146 42),(R Z6763 u82 82),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3063 127),Z7733,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4276 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z965,(R (R (R Z5543 u36 36) u90 90) u100 100),Z965,Z965⟩,⟨Z2224,(R Z6844 u110 110),Z2224,Z2224⟩,⟨(R u63 Z3127 63),Z7826,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4680,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,Z5978,Z1287,Z1287⟩,⟨(R u49 Z2518 49),Z7081,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z465,(R (R Z4967 u76 76) u90 90),Z465,Z465⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z6263,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2701 49),(R Z7273 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3613⟩,⟨⟨(R u15 Z732 15),(R Z5231 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2019,Z6635,Z2019,Z2019⟩,⟨Z2891,(R (R Z7528 u24 24) u88 88),Z2891,Z2891⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4398 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R (R Z5614 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2303,(R (R Z6897 u70 70) u110 110),Z2303,Z2303⟩,Z3185⟩,⟨⟨(R Z272 u38 38),(R Z4747 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1382,(R Z6067 u70 70),Z1382,Z1382⟩,⟨(R u113 Z2538 113),Z7131,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3372⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6382 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2755,(R (R Z7307 u24 24) u88 88),Z2755,Z2755⟩,Z3651⟩,⟨⟨(R u79 Z754 79),(R (R Z5276 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z2059 102),Z6684,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2943 113),(R (R Z7546 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4494,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1082,Z5751,Z1082,Z1082⟩,⟨(R u42 Z2354 42),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z4803 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 Z1481 94),Z6135,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2572 113),Z7171,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3456⟩,⟨⟨(R u15 Z621 15),(R (R Z5128 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1871,Z6534,Z1871,Z1871⟩,⟨(R u102 Z2795 102),(R (R Z7401 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3735⟩,⟨⟨(R u79 Z788 79),(R (R Z5363 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2133 u106 106),Z6738,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3030 63),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z4574 u36 36) u100 100),Z158,Z158⟩,⟨(R Z1179 u88 88),Z5823,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7028 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4917 u76 76),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u94 Z1546 94),(R Z6194 u82 82),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2635 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3519⟩,⟨⟨Z671,(R Z5194 u90 90),Z671,Z671⟩,⟨(R (R u102 Z1971 102) u110 110),Z6568,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u127 Z2846 127),(R Z7484 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩,⟨⟨Z886,Z5412,Z886,Z886⟩,⟨(R u42 Z2150 42),(R (R Z6779 u24 24) u88 88),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 (R u92 Z3106 92) 124),(R Z7755 u110 110),(R u124 (R u92 Z3106 92) 124),(R u124 (R u92 Z3106 92) 124)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4310,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R (R Z5548 u36 36) u90 90) u100 100),Z970,Z970⟩,⟨Z2238,Z6863,Z2238,Z2238⟩,⟨(R u127 Z3151 127),(R Z7837 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4700,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1308,Z6003,Z1308,Z1308⟩,⟨(R u113 Z2526 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3317⟩,⟨⟨(R u42 Z478 42),(R (R Z4976 u76 76) u90 90),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6322,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2719 49),(R (R Z7279 u82 82) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3617⟩,⟨⟨(R u15 Z741 15),Z5243,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2027,Z6647,Z2027,Z2027⟩,⟨Z2906,(R (R Z7532 u24 24) u88 88),Z2906,Z2906⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4418 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1052,(R (R Z5668 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2319,(R (R Z6907 u70 70) u82 82),Z2319,Z2319⟩,(R Z3201 u30 30)⟩,⟨⟨(R u15 Z308 15),Z4765,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u124 (R u92 Z1429 92) 124),(R Z6083 u70 70),(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,⟨(R u49 Z2543 49),Z7144,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3380⟩,⟨⟨(R u79 Z557 79),(R Z5059 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1782,(R (R (R Z6387 u24 24) u88 88) u110 110),Z1782,Z1782⟩,⟨(R Z2777 u38 38),(R (R Z7313 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3670⟩,⟨⟨(R u15 Z759 15),Z5303,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z2070 102),Z6703,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2953 113),(R (R Z7550 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4504,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1111 94),(R (R Z5765 u36 36) u100 100),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u42 Z2361 42),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u63 Z3238 63)⟩,⟨⟨Z366,Z4855,Z366,Z366⟩,⟨Z1491,Z6147,Z1491,Z1491⟩,⟨Z2594,(R Z7195 u82 82),Z2594,Z2594⟩,Z3463⟩,⟨⟨(R u15 Z633 15),Z5147,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1896 u38 38),Z6543,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2801,(R (R Z7405 u24 24) u88 88),Z2801,Z2801⟩,Z3749⟩,⟨⟨(R Z810 u76 76),(R (R Z5374 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u42 Z2138 42),Z6746,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7566 u24 24) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4124⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4588 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1241,Z5853,Z1241,Z1241⟩,⟨Z2476,(R Z7034 u70 70),Z2476,Z2476⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z423 1),(R Z4926 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u94 Z1550 94),(R Z6207 u82 82),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2654,(R Z7218 u82 82),Z2654,Z2654⟩,Z3539⟩,⟨⟨(R Z694 u30 30),Z5200,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z6587 u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u127 Z2852 127),(R (R Z7495 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩,⟨⟨Z917,(R (R Z5444 u36 36) u100 100),Z917,Z917⟩,⟨(R u42 Z2154 42),(R (R Z6798 u24 24) u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u124 (R u92 Z3110 92) 124),Z7762,(R u124 (R u92 Z3110 92) 124),(R u124 (R u92 Z3110 92) 124)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4331 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R Z5577 u90 90),Z986,Z986⟩,⟨(R u42 Z2243 42),(R Z6879 u110 110),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3162 127),(R Z7845 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z244 u70 70),Z4712,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1356,Z6022,Z1356,Z1356⟩,⟨(R u113 Z2530 113),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3321⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6363 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R Z7285 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩,⟨⟨(R u79 Z745 79),Z5260,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2038,(R Z6660 u110 110),Z2038,Z2038⟩,⟨(R Z2910 u88 88),(R (R Z7537 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4438,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1063,(R (R Z5709 u36 36) u100 100),Z1063,Z1063⟩,⟨(R Z2342 u110 110),(R (R Z6914 u70 70) u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u94 Z3210 94)⟩,⟨⟨(R u79 Z328 79),Z4776,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1464,(R Z6098 u70 70),Z1464,Z1464⟩,⟨(R u49 Z2547 49),Z7157,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3397⟩,⟨⟨(R Z586 u28 28),(R (R Z5078 u36 36) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1789 u36 36),(R (R Z6394 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2782 102),(R (R Z7318 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3689⟩,⟨⟨(R u15 Z763 15),(R (R Z5317 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2081 u100 100),(R (R (R Z6717 u24 24) u70 70) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2961,(R (R Z7554 u24 24) u88 88),Z2961,Z2961⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4515 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R (R Z5776 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2401,(R (R (R Z6958 u24 24) u70 70) u88 88),Z2401,Z2401⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z379 u24 24),(R (R Z4864 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u94 Z1529 94),(R Z6156 u110 110),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2610 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3489⟩,⟨⟨(R u79 Z647 79),(R (R Z5154 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1906 102),Z6552,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),(R (R Z7409 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5379 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2142 42),(R Z6751 u82 82),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3056 127),Z7604,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4142⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4632,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1260,Z5863,Z1260,Z1260⟩,⟨Z2498,(R Z7044 u82 82),Z2498,Z2498⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z440 65),(R Z4936 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6216 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z7252 u82 82),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3566⟩,⟨⟨(R u94 Z703 94),(R Z5208 u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2001,Z6603,Z2001,Z2001⟩,⟨Z2870,(R (R Z7499 u24 24) u88 88),Z2870,Z2870⟩,Z3816⟩,⟨⟨Z949,(R (R Z5469 u36 36) u100 100),Z949,Z949⟩,⟨(R u42 Z2161 42),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u124 Z3114 124),Z7768,(R u124 Z3114 124),(R u124 Z3114 124)⟩,(R (R Z4216 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4273 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,(R (R (R Z5532 u36 36) u90 90) u100 100),Z961,Z961⟩,⟨Z2217,Z6813,Z2217,Z2217⟩,⟨Z3124,(R Z7819 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4648,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1283 u90 90),(R Z5963 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2505,(R (R Z7054 u24 24) u88 88),Z2505,Z2505⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z450 65),(R Z4948 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6227 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u124 Z2688 124),(R Z7264 u82 82),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3593⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2009,Z6630,Z2009,Z2009⟩,⟨(R Z2885 u24 24),(R (R Z7525 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1016 92),(R (R Z5598 u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z6887 u24 24) u70 70) u88 88),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,Z3175⟩,⟨⟨(R Z269 u38 38),(R (R Z4737 u76 76) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u92 Z1371 92),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2535 113),Z7098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3353⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6374 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z7291 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩,⟨⟨(R u79 Z750 79),(R (R Z5272 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6675 u110 110),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2930 49),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3882⟩⟩,⟨⟨⟨Z88,(R (R Z4476 u36 36) u100 100),Z88,Z88⟩,⟨Z1074,(R (R Z5716 u36 36) u100 100),Z1074,Z1074⟩,⟨(R u42 Z2349 42),(R Z6941 u70 70),(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u94 Z3221 94)⟩,⟨⟨(R u79 Z341 79),Z4791,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1478 94),Z6130,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2568 113),Z7165,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3437⟩,⟨⟨(R Z591 u28 28),(R Z5112 u90 90),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R Z1814 u100 100),Z6414,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2792,Z7380,Z2792,Z2792⟩,Z3716⟩,⟨⟨(R u15 Z768 15),(R Z5337 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2125,(R Z6731 u82 82),Z2125,Z2125⟩,⟨(R u124 Z3002 124),(R (R Z7559 u24 24) u88 88),(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨Z149,(R (R Z4568 u36 36) u100 100),Z149,Z149⟩,⟨Z1174,(R (R Z5783 u36 36) u100 100),Z1174,Z1174⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7021 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4905 u76 76),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u94 Z1540 94),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u113 Z2632 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3500⟩,⟨⟨(R u79 Z659 79),Z5187,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1953 102),Z6559,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2837 127),Z7472,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩,⟨⟨Z878,Z5404,Z878,Z878⟩,⟨(R u42 Z2147 42),(R (R Z6765 u24 24) u88 88),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u124 Z3099 124),Z7740,(R u124 Z3099 124),(R u124 Z3099 124)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4290,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R (R Z5545 u36 36) u90 90) u100 100),Z966,Z966⟩,⟨Z2230,Z6847,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7829 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4682,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1296,Z5990,Z1296,Z1296⟩,⟨(R u49 Z2522 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z471,(R (R Z4968 u76 76) u90 90),Z471,Z471⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R Z6294 u24 24) u88 88),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2705 49),(R (R Z7274 u82 82) u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3614⟩,⟨⟨(R u15 Z734 15),(R Z5232 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2022,(R Z6638 u110 110),Z2022,Z2022⟩,⟨Z2896,(R (R Z7529 u24 24) u88 88),Z2896,Z2896⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4404 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R (R Z5616 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2304,(R Z6899 u70 70),Z2304,Z2304⟩,Z3194⟩,⟨⟨(R Z273 u38 38),(R Z4754 u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1393,(R Z6078 u70 70),Z1393,Z1393⟩,⟨(R u113 Z2540 113),Z7132,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3375⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1757 102),(R (R Z6383 u24 24) u88 88),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2764,(R (R Z7310 u24 24) u88 88),Z2764,Z2764⟩,Z3661⟩,⟨⟨(R u79 Z755 79),Z5288,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z2060 102),Z6688,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2946 113),(R (R Z7547 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1083,(R (R Z5762 u36 36) u100 100),Z1083,Z1083⟩,⟨(R u42 Z2355 42),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u63 Z3234 63)⟩,⟨⟨Z349,(R Z4814 u90 90),Z349,Z349⟩,⟨(R u94 Z1482 94),Z6139,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2573 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3458⟩,⟨⟨(R u15 Z622 15),(R (R Z5138 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1892 u38 38),Z6535,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z7402 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3739⟩,⟨⟨(R u79 Z792 79),Z5368,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2134 u106 106),Z6741,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3031 63),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z4576 u36 36) u100 100),Z162,Z162⟩,⟨(R Z1180 u88 88),Z5824,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2454,(R Z7029 u70 70),Z2454,Z2454⟩,(R u127 Z3259 127)⟩,⟨⟨Z406,(R Z4921 u76 76),Z406,Z406⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z6195 u82 82),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2636 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3524⟩,⟨⟨Z686,Z5195,Z686,Z686⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),Z6571,(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u127 Z2847 127),(R (R Z7491 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩,⟨⟨Z887,(R Z5420 u90 90),Z887,Z887⟩,⟨(R u42 Z2151 42),(R (R Z6793 u24 24) u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 (R u92 Z3107 92) 124),Z7756,(R u124 (R u92 Z3107 92) 124),(R u124 (R u92 Z3107 92) 124)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R (R Z5550 u36 36) u90 90) u100 100),Z973,Z973⟩,⟨Z2240,(R Z6870 u110 110),Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R Z7839 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4706,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6013 u110 110),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u113 Z2527 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3318⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4978 u76 76) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u94 (R u92 Z1644 92) 94),(R Z6335 u110 110),(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u113 Z2727 113),(R Z7282 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩,⟨⟨(R u79 Z742 79),(R (R Z5248 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2028,Z6652,Z2028,Z2028⟩,⟨(R Z2907 u88 88),(R (R Z7533 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4422,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z5669 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2338,(R (R Z6910 u70 70) u82 82),Z2338,Z2338⟩,(R Z3202 u30 30)⟩,⟨⟨(R u15 Z309 15),Z4768,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R Z6084 u70 70),(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,⟨(R u49 Z2544 49),Z7152,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3392⟩,⟨⟨(R Z562 u76 76),(R (R Z5063 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1786 u36 36),(R (R (R Z6388 u24 24) u88 88) u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2778 u38 38),(R (R Z7314 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3680⟩,⟨⟨(R u15 Z760 15),Z5307,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z2071 102),Z6706,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2955 113),(R (R Z7551 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5767 u36 36) u100 100),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2364,(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),Z2364,Z2364⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z376 u24 24),(R (R Z4860 u36 36) u100 100),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1492,Z6148,Z1492,Z1492⟩,⟨(R u49 Z2596 49),(R Z7197 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3464⟩,⟨⟨(R u15 Z634 15),(R (R Z5149 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1899 102),Z6547,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,(R (R Z7406 u24 24) u88 88),Z2806,Z2806⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5376 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2139 42),Z6747,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7588,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4128⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4626,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1247,Z5856,Z1247,Z1247⟩,⟨Z2477,(R Z7038 u82 82),Z2477,Z2477⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z6211 u82 82),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z7222 u82 82),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3540⟩,⟨⟨(R Z695 u30 30),Z5202,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),Z6591,(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨Z2855,(R (R Z7496 u24 24) u88 88),Z2855,Z2855⟩,Z3810⟩,⟨⟨Z922,(R (R Z5454 u36 36) u100 100),Z922,Z922⟩,⟨(R u42 Z2155 42),(R (R Z6799 u24 24) u88 88),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u124 Z3111 124),(R Z7763 u110 110),(R u124 Z3111 124),(R u124 Z3111 124)⟩,(R (R Z4213 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4332 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z991 u24 24) u28 28),(R Z5578 u90 90),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u42 Z2246 42),(R Z6880 u110 110),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3163 127),Z7846,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z249,Z4720,Z249,Z249⟩,⟨(R Z1364 u28 28),Z6023,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2531 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3325⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5007 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6366 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7286 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩,⟨⟨(R u79 Z746 79),Z5264,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2039,Z6663,Z2039,Z2039⟩,⟨(R Z2911 u88 88),(R (R Z7538 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4440,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,(R (R Z5711 u36 36) u100 100),Z1064,Z1064⟩,⟨(R Z2343 u110 110),(R (R Z6915 u70 70) u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u94 Z3212 94)⟩,⟨⟨(R u79 Z331 79),Z4780,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1465,(R Z6103 u82 82),Z1465,Z1465⟩,⟨(R u49 Z2548 49),Z7158,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3399⟩,⟨⟨Z587,(R (R Z5092 u36 36) u100 100),Z587,Z587⟩,⟨Z1791,(R (R Z6395 u24 24) u88 88),Z1791,Z1791⟩,⟨(R u102 Z2787 102),(R (R Z7319 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3690⟩,⟨⟨(R u15 Z764 15),Z5323,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u42 Z2084 42),(R Z6721 u70 70),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2965,(R (R Z7555 u24 24) u88 88),Z2965,Z2965⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4516 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R (R Z5778 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6964 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨Z386,(R (R Z4865 u36 36) u100 100),Z386,Z386⟩,⟨(R u94 Z1530 94),Z6159,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2621 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3491⟩,⟨⟨(R u79 Z648 79),(R (R Z5156 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1907 102),(R Z6554 u110 110),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2815 63),(R (R Z7410 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5381 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2143 42),(R Z6754 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3057 127),Z7613,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4634,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1273,Z5865,Z1273,Z1273⟩,⟨(R Z2501 u110 110),(R Z7046 u82 82),(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z4938 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6219 u82 82) u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R Z7253 u82 82) u110 110),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3575⟩,⟨⟨(R u94 Z709 94),(R (R Z5212 u36 36) u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2002,Z6607,Z2002,Z2002⟩,⟨Z2871,(R (R Z7500 u24 24) u88 88),Z2871,Z2871⟩,Z3817⟩,⟨⟨Z950,(R (R Z5472 u36 36) u100 100),Z950,Z950⟩,⟨Z2189,(R (R Z6803 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u124 (R u92 Z3115 92) 124),Z7771,(R u124 (R u92 Z3115 92) 124),(R u124 (R u92 Z3115 92) 124)⟩,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4274 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,(R Z5538 u90 90),Z962,Z962⟩,⟨Z2218,Z6817,Z2218,Z2218⟩,⟨(R u63 Z3125 63),Z7820,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z194,Z4674,Z194,Z194⟩,⟨(R Z1285 u90 90),Z5970,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2510 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6238 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u124 Z2691 124),(R Z7267 u82 82),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3595⟩,⟨⟨(R u15 Z730 15),(R Z5229 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2013,Z6631,Z2013,Z2013⟩,⟨Z2886,(R (R Z7526 u24 24) u88 88),Z2886,Z2886⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R (R (R Z4383 u36 36) u90 90) u100 100),Z35,Z35⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5611 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2295,(R Z6894 u70 70),Z2295,Z2295⟩,Z3177⟩,⟨⟨(R Z270 u38 38),(R Z4740 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u92 Z1375 92),(R Z6062 u70 70),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2536 113),Z7102,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3357⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6375 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z7292 u82 82),Z2750,Z2750⟩,Z3644⟩,⟨⟨(R u79 Z751 79),(R (R Z5273 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6676 u110 110),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4482,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,Z5743,Z1075,Z1075⟩,⟨Z2351,(R (R Z6942 u70 70) u110 110),Z2351,Z2351⟩,(R Z3224 u110 110)⟩,⟨⟨(R u79 Z343 79),Z4795,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1479 94),Z6131,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2569 113),Z7166,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3451⟩,⟨⟨Z618,(R Z5114 u90 90),Z618,Z618⟩,⟨(R Z1815 u100 100),Z6438,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2793 102),(R Z7393 u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3718⟩,⟨⟨(R u79 Z786 79),(R (R Z5342 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2130 u106 106),(R (R Z6734 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7560 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z152,(R (R Z4570 u36 36) u100 100),Z152,Z152⟩,⟨(R Z1176 u88 88),(R (R Z5785 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7023 u70 70) u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4910 u76 76),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u94 Z1541 94),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2633 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3510⟩,⟨⟨(R u79 Z660 79),Z5189,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1956 102),Z6563,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),Z7478,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3767⟩,⟨⟨Z879,Z5408,Z879,Z879⟩,⟨(R u42 Z2148 42),Z6766,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u124 Z3100 124),Z7749,(R u124 Z3100 124),(R u124 Z3100 124)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,(R (R (R Z5546 u36 36) u90 90) u100 100),Z967,Z967⟩,⟨Z2236,Z6858,Z2236,Z2236⟩,⟨(R u63 Z3137 63),(R Z7833 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4690,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1297,Z5991,Z1297,Z1297⟩,⟨(R u49 Z2524 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u42 Z472 42),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R (R Z1629 u28 28) u30 30),Z6310,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2706 49),(R Z7276 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3615⟩,⟨⟨(R u15 Z735 15),(R Z5234 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2024,(R Z6639 u110 110),Z2024,Z2024⟩,⟨Z2897,(R (R Z7530 u24 24) u88 88),Z2897,Z2897⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4410 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1048,Z5643,Z1048,Z1048⟩,⟨Z2314,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z2314,Z2314⟩,(R Z3199 u30 30)⟩,⟨⟨Z300,Z4757,Z300,Z300⟩,⟨(R u92 Z1425 92),(R Z6079 u70 70),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2541,(R Z7133 u110 110),Z2541,Z2541⟩,Z3376⟩,⟨⟨(R u79 Z555 79),(R Z5043 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6384 u24 24) u88 88),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2768,(R (R Z7311 u24 24) u88 88),Z2768,Z2768⟩,Z3663⟩,⟨⟨(R u79 Z757 79),Z5289,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2065,(R Z6691 u110 110),Z2065,Z2065⟩,⟨(R u113 Z2947 113),(R (R (R Z7548 u24 24) u88 88) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1086,(R (R Z5763 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2358,(R (R (R Z6952 u24 24) u70 70) u88 88),Z2358,Z2358⟩,(R u63 Z3235 63)⟩,⟨⟨Z353,(R (R (R Z4816 u36 36) u90 90) u100 100),Z353,Z353⟩,⟨(R u94 Z1483 94),Z6142,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2575 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3460⟩,⟨⟨(R u15 Z630 15),Z5143,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1893 u38 38),Z6538,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),(R (R Z7403 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3742⟩,⟨⟨(R u79 Z793 79),Z5369,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2135,Z6742,Z2135,Z2135⟩,⟨(R u63 Z3036 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4578 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1181,Z5831,Z1181,Z1181⟩,⟨Z2465,(R (R Z7032 u70 70) u110 110),Z2465,Z2465⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4923 u76 76) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z6199 u82 82),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨Z2645,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2645,Z2645⟩,Z3525⟩,⟨⟨Z689,Z5197,Z689,Z689⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6574,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u127 Z2849 127),(R (R Z7493 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨Z888,(R (R (R Z5421 u36 36) u90 90) u100 100),Z888,Z888⟩,⟨(R u42 Z2152 42),(R (R Z6796 u24 24) u88 88),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z3108 124),Z7758,(R u124 Z3108 124),(R u124 Z3108 124)⟩,(R Z4198 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4329 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R Z5562 u90 90),Z974,Z974⟩,⟨Z2241,Z6873,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7841,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4708,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,(R Z6015 u110 110),Z1341,Z1341⟩,⟨(R u113 Z2528 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3319⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4981 u36 36) u76 76) u100 100),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 (R u92 Z1645 92) 94),(R (R Z6350 u24 24) u88 88),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u113 Z2731 113),(R (R Z7283 u82 82) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3619⟩,⟨⟨(R u79 Z743 79),Z5254,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2029,Z6656,Z2029,Z2029⟩,⟨(R Z2908 u88 88),(R (R Z7534 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4430 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1057,(R (R Z5671 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2339,(R (R Z6912 u70 70) u82 82),Z2339,Z2339⟩,(R Z3203 u30 30)⟩,⟨⟨(R u15 Z314 15),(R Z4770 u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u92 (R (R Z1441 u76 76) u90 90) 92),(R (R Z6087 u70 70) u110 110),(R u92 (R (R Z1441 u76 76) u90 90) 92),(R u92 (R (R Z1441 u76 76) u90 90) 92)⟩,⟨(R u49 Z2545 49),Z7153,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3394⟩,⟨⟨Z580,Z5069,Z580,Z580⟩,⟨(R Z1787 u36 36),(R (R Z6390 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2779 u38 38),(R (R Z7315 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3684⟩,⟨⟨(R u15 Z761 15),Z5309,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z2072 102),(R Z6713 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2956 113),(R (R Z7552 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4513 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5774 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u42 Z2367 42),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z377 u24 24),(R (R Z4862 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1499,Z6151,Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R (R Z7198 u82 82) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3465⟩,⟨⟨(R u79 Z645 79),(R (R Z5152 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1901 102),Z6548,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2808 63),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5377 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2140 42),(R Z6748 u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7593 u110 110),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨Z173,Z4628,Z173,Z173⟩,⟨Z1254,Z5857,Z1254,Z1254⟩,⟨Z2478,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2478,Z2478⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z434 65),(R Z4931 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R Z6212 u82 82),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R Z2669 u60 60),(R Z7224 u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3553⟩,⟨⟨(R Z696 u30 30),Z5204,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1977,Z6598,Z1977,Z1977⟩,⟨Z2859,(R (R (R Z7497 u24 24) u88 88) u110 110),Z2859,Z2859⟩,Z3811⟩,⟨⟨Z941,(R (R Z5465 u36 36) u100 100),Z941,Z941⟩,⟨(R u42 Z2156 42),(R (R Z6800 u24 24) u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 (R u92 Z3112 92) 124),(R Z7765 u110 110),(R u124 (R u92 Z3112 92) 124),(R u124 (R u92 Z3112 92) 124)⟩,(R (R Z4214 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4348,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1004 92),(R Z5581 u90 90),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2249,Z6881,Z2249,Z2249⟩,⟨(R u127 Z3164 127),(R Z7850 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z258,Z4726,Z258,Z258⟩,⟨(R Z1366 u28 28),(R Z6031 u70 70),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2532 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3326⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z5008 u76 76),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6367 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7288 u82 82) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3635⟩,⟨⟨(R u79 Z747 79),Z5265,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2040,Z6667,Z2040,Z2040⟩,⟨Z2912,(R (R Z7539 u24 24) u88 88),Z2912,Z2912⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4454,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5712 u36 36) u100 100),Z1070,Z1070⟩,⟨(R Z2344 u110 110),(R (R Z6916 u70 70) u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3214⟩,⟨⟨(R u79 Z334 79),Z4781,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1469 u30 30),(R (R Z6114 u24 24) u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2549 49),(R Z7159 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3432⟩,⟨⟨(R Z588 u28 28),(R Z5104 u90 90),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1808,(R (R Z6398 u24 24) u88 88),Z1808,Z1808⟩,⟨(R u102 Z2789 102),Z7354,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3691⟩,⟨⟨(R u15 Z765 15),(R Z5327 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2099,(R Z6726 u70 70),Z2099,Z2099⟩,⟨(R u42 Z2984 42),(R (R Z7556 u24 24) u88 88),(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R (R Z4065 u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,Z4538,Z141,Z141⟩,⟨Z1167,(R (R Z5779 u36 36) u100 100),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6999 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3251 127)⟩,⟨⟨Z397,(R (R Z4867 u36 36) u100 100),Z397,Z397⟩,⟨(R u94 Z1534 94),Z6163,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2622 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3493⟩,⟨⟨(R u79 Z656 79),Z5167,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1911,(R Z6555 u110 110),Z1911,Z1911⟩,⟨(R u63 Z2824 63),Z7422,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5393,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2144 42),(R (R Z6760 u82 82) u110 110),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3061 127),Z7626,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4636,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1274,Z5883,Z1274,Z1274⟩,⟨(R Z2502 u110 110),(R Z7048 u82 82),(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z446 65),(R Z4941 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6220 u82 82) u110 110),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u124 Z2678 124),(R Z7254 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3578⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5222 u90 90),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2004,Z6611,Z2004,Z2004⟩,⟨(R Z2882 u24 24),(R (R Z7522 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3823⟩,⟨⟨Z951,Z5484,Z951,Z951⟩,⟨Z2191,(R (R Z6804 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u124 (R u92 Z3116 92) 124),Z7776,(R u124 (R u92 Z3116 92) 124),(R u124 (R u92 Z3116 92) 124)⟩,(R Z4258 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28288 ok28288)
