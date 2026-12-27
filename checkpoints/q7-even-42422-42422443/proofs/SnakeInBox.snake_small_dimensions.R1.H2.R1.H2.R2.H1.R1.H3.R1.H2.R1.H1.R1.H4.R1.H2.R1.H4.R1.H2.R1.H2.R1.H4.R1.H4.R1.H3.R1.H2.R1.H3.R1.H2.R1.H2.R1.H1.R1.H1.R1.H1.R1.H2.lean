import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30345 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (node (lf 15101141137) (lf 107758515585092) (lf 15101141137) (lf 15101141137)) (node (lf 1135043461781422260) (lf 127550328864804) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 13624369291) (lf 6863008536317934354460) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376486105234) (lf 860288693024784392) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 138003407855771) (lf 8117233999950018412552) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050861) (lf 1044936275599753272) (lf 17249050861) (lf 17249050861))) (node (node (lf 1237127) (lf 109963645616186) (lf 1237127) (lf 1237127)) (node (lf 855786745484361882) (lf 1004411578487455764) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906709733) (lf 765703198936973324) (lf 15906709733) (lf 15906709733)) (lf 3227913)) (node (node (lf 1564833) (lf 7896107278036934131756) (lf 1564833) (lf 1564833)) (node (lf 118210990497927) (lf 1004423674591936554) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057873069) (lf 891794094777925652) (lf 132507057873069) (lf 132507057873069)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3539327) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 117661166649416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133055538421906) (lf 1044943972181205062) (lf 133055538421906) (lf 133055538421906)) (node (lf 16577880247) (lf 8560172046994641551398) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 7896107269240841109532) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 1062954524547579912) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369885) (lf 8560090965708674318344) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 1044950569250865212) (lf 2105591) (lf 2105591))) (node (node (lf 87970997764232) (lf 117661166649416) (lf 87970997764232) (lf 87970997764232)) (node (lf 35738221977629) (lf 105015306240036) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 945857082320945164) (lf 16577781959) (lf 16577781959)) (lf 3391773)) (node (node (lf 6509830161) (lf 9298167914032467279916) (lf 6509830161) (lf 6509830161)) (node (lf 57729259986953) (lf 122607492595762) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 8117513229723985657876) (lf 16175194343) (lf 16175194343)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (node (lf 16174817455) (lf 131955757547606) (lf 16174817455) (lf 16174817455)) (node (lf 103367511432038939215052822) (lf 1044950569250971730) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456441) (lf 828760191998033970) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187977) (lf 105564659515436) (lf 1187977) (lf 1187977)) (node (lf 135802102669463) (lf 107764957872140) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843423) (lf 1044909887320457224) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 8707854102468317904964) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 136353804124246) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 6376063012) (lf 1581247) (lf 1581247)) (node (lf 9150666052579048063176) (lf 1062958370958917644) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260715)) (node (node (lf 10773348927599370608644) (lf 8265042163909842763828) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 58829174300683) (lf 122607895248952) (lf 58829174300683) (lf 58829174300683)) (node (lf 132507192107241) (lf 1062942977795899428) (lf 132507192107241) (lf 132507192107241)) (lf 3178845))) (node (node (node (lf 1188989884648439812) (lf 136349911810076) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 63225878454323) (lf 9150593986731289870426) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510288969) (lf 74769206706184) (lf 6510288969) (lf 6510288969)) (node (lf 16980599003) (lf 990893079265771576) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 127556167467020) (lf 12416639157) (lf 12416639157)) (node (lf 942187) (lf 81366276538380) (lf 942187) (lf 942187)) (lf 17249018049)) (node (node (lf 990879889489084564) (lf 7600869300864496861228) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15302459589) (lf 945860936248999974) (lf 15302459589) (lf 15302459589)) (node (lf 16040943819) (lf 6567788569145960087572) (lf 16040943819) (lf 16040943819)) (lf 3424567)) (node (node (lf 10994736874783114616842) (lf 9298276005921082507318) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12322920488879339945998) (lf 120959097602108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2056435) (lf 115454224334884) (lf 2056435) (lf 2056435)) (lf 3309929)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 33538124898317) (lf 9298059838636526469184) (lf 33538124898317) (lf 33538124898317)) (node (lf 123159128375440) (lf 1044942878508122180) (lf 123159128375440) (lf 123159128375440)) (node (lf 138555109966004) (lf 801731997163995174) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 15944059559941) (lf 7896044218846057807900) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339638579237) (lf 882780300131205128) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029609626) (lf 74770817515528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 891820483057057852) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429642899) (lf 136351925076026) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 105013293285396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 93462515236876) (lf 15906676933) (lf 15906676933)) (lf 3244301)) (node (node (lf 1564827) (lf 113261241024556) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 860288695843356722) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104127590573) (lf 990873288056471572) (lf 139104127590573) (lf 139104127590573)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 8855139796094808195088) (lf 4630618117) (lf 4630618117)) (node (lf 11745419407) (lf 136352864600136) (lf 11745419407) (lf 11745419407)) (node (lf 5973368853) (lf 111063492919370) (lf 5973368853) (lf 5973368853)) (node (lf 9150697582724241866934) (lf 828755793951522858) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 117658213859356) (lf 13892706443) (lf 13892706443)) (node (lf 101167217918100) (lf 122605478772748) (lf 101167217918100) (lf 101167217918100)) (node (lf 139103053766813) (lf 7453313342881852227592) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 1044956066809086012) (lf 2056439) (lf 2056439))) (node (node (lf 101165808386184) (lf 138551887888456) (lf 101165808386184) (lf 101165808386184)) (node (lf 68723839311901) (lf 12818284580) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 1062950674377408524) (lf 1908841) (lf 1908841)) (lf 3359007)) (node (node (lf 12953329821) (lf 7379535397975390371892) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745161) (lf 1062954527366152242) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 1044916484390453268) (lf 16040943791) (lf 16040943791)) (lf 3539279))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (node (lf 16174653585) (lf 136354072559706) (lf 16174653585) (lf 16174653585)) (node (lf 135804116066455) (lf 120959097602136) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 97862440943666) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 117659287601196) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 122608834625548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 882780299661443080) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 1062958370959065158) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 127556167467044) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465800) (lf 129749620555788) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3440943)) (node (node (lf 1324114368627269638) (lf 119858847760436) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1486246157188947978) (lf 107764957872188) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175177961) (lf 1044932977064558628) (lf 16175177961) (lf 16175177961)) (lf 3375457))) (node (node (node (lf 9731907717) (lf 7084324429206577840156) (lf 9731907717) (lf 9731907717)) (node (lf 11289668611578937106450) (lf 107764958093380) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 12691900407449987498056) (lf 882780298318807048) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846250203) (lf 7453367412465659838520) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931262867980292) (lf 123157382692916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136902151184565) (lf 129749620613132) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990885) (lf 882786895388639244) (lf 1990885) (lf 1990885)) (lf 9482761497348356702400)) (node (node (lf 120957017759892) (lf 7084369473998944649260) (lf 120957017759892) (lf 120957017759892)) (node (lf 15302434948) (lf 1004423674323501094) (lf 15302434948) (lf 15302434948)) (node (lf 15772246187) (lf 7231925398996240449556) (lf 15772246187) (lf 15772246187)) (lf 3359035)) (node (node (lf 129204361732267) (lf 8855301948771138011194) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893197967) (lf 129755190755388) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 129749620326436) (lf 16577880243) (lf 16577880243)) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 138551351017536) (lf 59927477723173) (lf 59927477723173)) (node (lf 131956429357200) (lf 1062957271447494724) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121147447) (lf 7231952430489609371686) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652997286160605194) (lf 9297996768450533867548) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 29140480991253) (lf 1004411577682149384) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057755) (lf 1044909887320260616) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 1044942872669356092) (lf 1056863) (lf 1056863))) (node (node (lf 10134659209) (lf 117660629778496) (lf 10134659209) (lf 10134659209)) (node (lf 68723839311931) (lf 1004423673115541524) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 990885382684229644) (lf 7047274535) (lf 7047274535)) (lf 3375377)) (node (node (lf 1826967) (lf 131952938975276) (lf 1826967) (lf 1826967)) (node (lf 1035945575462789254) (lf 882810542271004722) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1135039063399415980) (lf 7748515297854340235284) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3227975))) (node (node (node (lf 10000343173) (lf 102264245534736) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 8265105225299742343240) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241853509) (lf 1044946177043005514) (lf 6241853509) (lf 6241853509)) (node (lf 13872528070710259417176) (lf 990885382684377130) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 7600842263877932630150) (lf 7896134290838605381660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 122606686879756) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 8560117987306438590472) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 8707755023276515573828) (lf 2023663) (lf 2023663))) (node (node (lf 3959644179) (lf 1835104) (lf 3959644179) (lf 3959644179)) (node (lf 68723570745373) (lf 122608700391460) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282160193960349040712) (lf 120952453562380) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260709)) (node (node (lf 1843361) (lf 9297996781644673400884) (lf 1843361) (lf 1843361)) (node (lf 13490512009) (lf 882810542673657912) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 1062940778772611108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (node (lf 131953073684624) (lf 138553498501216) (lf 131953073684624) (lf 131953073684624)) (node (lf 1108007568553853078) (lf 127558314950744) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 882803389405626418) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 136350985551916) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 115455096930316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450662432) (lf 891787498916200456) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969217) (lf 1062964968028831826) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569877) (lf 6715398563727063498796) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 860280998456541222) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 801722100888141844) (lf 7315742763) (lf 7315742763)) (lf 3162419)) (node (node (lf 127005338427527) (lf 8265105214304626065460) (lf 127005338427527) (lf 127005338427527)) (node (lf 129206509461643) (lf 122608834625596) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974509) (lf 945857082320945188) (lf 1974509) (lf 1974509)) (lf 3490145))) (node (node (node (lf 1138699) (lf 9297933718055750565916) (lf 1138699) (lf 1138699)) (node (lf 102816619602099) (lf 860268901815189512) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733439179) (lf 1044909887320064008) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 8560172056890246201400) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 105565330604086) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 860278798225293332) (lf 1531963) (lf 1531963)) (node (lf 133056612319460) (lf 101158828146700) (lf 133056612319460) (lf 133056612319460)) (lf 3219847)) (node (node (lf 221207) (lf 9297996777246626889772) (lf 221207) (lf 221207)) (node (lf 12027664488512367419398) (lf 860285396771553322) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 62129722712109) (lf 7231952420594004721684) (lf 62129722712109) (lf 62129722712109)) (lf 3277117)) (node (node (lf 102816082649227) (lf 113262180548666) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 891820484734795844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582643) (lf 1044942872669356068) (lf 16980582643) (lf 16980582643)) (lf 3408241)))) (node (node (node (node (lf 80273610948740) (lf 3359103) (lf 80273610948740) (lf 80273610948740)) (node (lf 15839109290) (lf 9298167925027583557696) (lf 15839109290) (lf 15839109290)) (node (lf 133605361344659) (lf 108858027212870) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 945847186716327974) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 8855301932278463594524) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 122604674023432) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605853) (lf 765686707470549000) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 1044943972181000252) (lf 974943) (lf 974943))) (node (node (lf 12416458901) (lf 136352327729216) (lf 12416458901) (lf 12416458901)) (node (lf 33539064438813) (lf 1062930883168428052) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257863) (lf 1044932977064558604) (lf 15638257863) (lf 15638257863)) (lf 3522833)) (node (node (lf 2214830097) (lf 8265069181109560524844) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 1004411580500721714) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211023) (lf 8707745989688981749780) (lf 7584211023) (lf 7584211023)) (lf 3195211))) (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (node (lf 12953444525) (lf 123159127523406) (lf 12953444525) (lf 12953444525)) (node (lf 1531274456747098180) (lf 115455096979538) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 113643749955258445145505848) (lf 8707746001783609655338) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1224996691971784716) (lf 95669054717996) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 105015708942348) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 909801896486076424) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 8707809066472044118084) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 136353267253326) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 111063492804644) (lf 532543) (lf 532543)) (node (lf 136904835915977) (lf 107758045659148) (lf 136904835915977) (lf 136904835915977)) (lf 3227943)) (node (node (lf 1315079681447600132) (lf 8855301945472603127860) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128106595131529) (lf 909832140437930040) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657386792662171752) (lf 891806189405683748) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178841))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9298122896727891165262) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 1044957723861254236) (lf 8120901719) (lf 8120901719)) (node (lf 8255266907) (lf 8707908135768241799218) (lf 8255266907) (lf 8255266907))) (node (node (lf 12013756563) (lf 1425454) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 14965997580) (lf 66524816023607) (lf 66524816023607)) (node (lf 876645) (lf 990866690986934280) (lf 876645) (lf 876645)) (lf 17249050849)) (node (node (lf 85837127663781805736280076) (lf 6862999537914772619308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 882810541465698342) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040960235) (lf 945837291111481364) (lf 16040960235) (lf 16040960235)) (lf 3326259)) (node (node (lf 126456052375686) (lf 9150422830154240180278) (lf 126456052375686) (lf 126456052375686)) (node (lf 128656686538890) (lf 122609640030268) (lf 128656686538890) (lf 128656686538890)) (node (lf 2105585) (lf 1062950674377408548) (lf 2105585) (lf 2105585)) (lf 3228003))) (node (node (node (lf 5033517067) (lf 98966515908636) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 74773166325768) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 6789068426640514777096) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498287898684) (lf 909828285704781880) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 810733704834072708) (lf 123157516910646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 882810540257738772) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 5905874956) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 9150449846254446313516) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 882810541734133802) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314407980) (lf 8117396136133673811988) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3440961)) (node (node (lf 1053944579064430763) (lf 7896134307331279798330) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16175079631) (lf 1004413780731969604) (lf 16175079631) (lf 16175079631)) (node (lf 16980582581) (lf 1062958370958917668) (lf 16980582581) (lf 16980582581)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 33538124898341) (lf 7896107289032050409536) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174882961) (lf 122608700555332) (lf 16174882961) (lf 16174882961)) (node (lf 138555110080692) (lf 129749620555812) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 13624500363) (lf 7084387479601361141788) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322962) (lf 105012487749640) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 8559955857719852957704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 1062950674377670712) (lf 17249050845) (lf 17249050845))) (node (node (lf 1499287) (lf 1523770) (lf 1499287) (lf 1499287)) (node (lf 1126004372998078634) (lf 909808494965243924) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1908965) (lf 91263491948556) (lf 1908965) (lf 1908965)) (lf 3293449)) (node (node (lf 1826977) (lf 8043681230626878980140) (lf 1826977) (lf 1826977)) (node (lf 127007083520135) (lf 1044940128319766570) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127639725) (lf 909808493555843092) (lf 139104127639725) (lf 139104127639725)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 6862891436130552741904) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113170) (lf 1044957722384859206) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577781975) (lf 8707745999584586399782) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 8265042150715703230492) (lf 11745239183) (lf 11745239183)) (node (lf 12416622771) (lf 1062972116733624328) (lf 12416622771) (lf 12416622771)) (node (lf 12839492374438441861148) (lf 828737102253850632) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105583) (lf 120952453791804) (lf 2105583) (lf 2105583))) (node (node (lf 101165808402580) (lf 119860189937736) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723839311925) (lf 122607492284452) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 101160975794188) (lf 16577781927) (lf 16577781927)) (lf 3473693)) (node (node (lf 6510092321) (lf 8265069182209072152622) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745221) (lf 990896933328093234) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194319) (lf 8560235087493820203028) (lf 16175194319) (lf 16175194319)) (lf 3440975))) (node (node (node (lf 4765048839) (lf 119856431841296) (lf 4765048839) (lf 4765048839)) (node (lf 16174669969) (lf 136353804124246) (lf 16174669969) (lf 16174669969)) (node (lf 135804116164807) (lf 1044957723190165586) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018089) (lf 7231952437086679138354) (lf 17249018089) (lf 17249018089))) (node (node (lf 1319057) (lf 109962706092076) (lf 1319057) (lf 1319057)) (node (lf 135801968418983) (lf 107758515421196) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 1062924286098374664) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 8707908145663846449220) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 138552827412566) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 14965997604) (lf 1564859) (lf 1564859)) (node (lf 1117024664621465828) (lf 115454627168268) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309867)) (node (node (lf 1368103) (lf 9298059832039456702516) (lf 1368103) (lf 1368103)) (node (lf 1486246157188972619) (lf 1044940129259290680) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175194349) (lf 828760191729549348) (lf 16175194349) (lf 16175194349)) (lf 3293533))) (node (node (node (lf 1188989885118226436) (lf 138548935098396) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 32439284424723) (lf 9150666047623862812768) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120967257) (lf 765686706262343688) (lf 8120967257) (lf 8120967257)) (node (lf 16980598971) (lf 1044936275599523896) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946329107) (lf 109963242962996) (lf 1946329107) (lf 1946329107)) (node (lf 12953526455) (lf 127550328922124) (lf 12953526455) (lf 12953526455)) (node (lf 1594336947366314084) (lf 765693303332175884) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 17248952545)) (node (node (lf 990879889489084564) (lf 8264952087519248678956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13423386756) (lf 1004418176765280294) (lf 13423386756) (lf 13423386756)) (node (lf 16040943787) (lf 747678906030800916) (lf 16040943787) (lf 16040943787)) (lf 3473719)) (node (node (lf 10994736881380184383498) (lf 7379562422871689527354) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12322920488879339913230) (lf 122610311200828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990867) (lf 5906071588) (lf 1990867) (lf 1990867)) (lf 3342697)))) (node (node (node (node (lf 1161938600137375748) (lf 3187075) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59927477723179) (lf 117660629778496) (lf 59927477723179) (lf 59927477723179)) (node (lf 131955221397648) (lf 1044942872669577284) (lf 131955221397648) (lf 131955221397648)) (node (lf 2023543) (lf 7231925408891845099558) (lf 2023543) (lf 2023543))) (node (node (lf 24740957921293) (lf 8264979100320919928860) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 1004410478170505224) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 882780298319003656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 945863679390810172) (lf 1056891) (lf 1056891))) (node (node (lf 12282159239) (lf 138550948364346) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 81370236518420) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876165) (lf 882798990016725004) (lf 1876165) (lf 1876165)) (lf 3260685)) (node (node (lf 1826971) (lf 117659287601196) (lf 1826971) (lf 1826971)) (node (lf 1035945575865450695) (lf 1004403883919212594) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1135039063399416036) (lf 1044916484390223892) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 94567664025616) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 138551887888456) (lf 16040452263) (lf 16040452263)) (node (lf 6241804357) (lf 111057050468426) (lf 6241804357) (lf 6241804357)) (node (lf 2039929) (lf 7231952432688632627242) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 119857237147676) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 12818087948) (lf 1499191) (lf 1499191)) (node (lf 139103322218653) (lf 7748461248061741924360) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 1062977062656868412) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 1687630) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 14965768228) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642343) (lf 107756703416332) (lf 66528037642343) (lf 66528037642343)) (lf 3178789)) (node (node (lf 15100813469) (lf 102266661453876) (lf 15100813469) (lf 15100813469)) (node (lf 13490512069) (lf 1062972119552196658) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 1062930883168370708) (lf 16040911055) (lf 16040911055)) (lf 3227987))) (node (node (node (lf 13355786375) (lf 94568469331996) (lf 13355786375) (lf 13355786375)) (node (lf 16174817425) (lf 138553095848026) (lf 16174817425) (lf 16174817425)) (node (lf 1108007568553951430) (lf 120952655151192) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315186360) (lf 990889780730888242) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570453523) (lf 119858310889516) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 111063492804620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600517664) (lf 8560172030501967134728) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034785) (lf 8707908146763358076998) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129505521677) (lf 138553498501216) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806208975238779568160) (lf 127558314950692) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1117024664621449416) (lf 1044956066809085964) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3457327)) (node (node (lf 1324114369164140550) (lf 131953475846196) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12175328519692063694858) (lf 107758515421244) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175177961) (lf 101159096746020) (lf 16175177961) (lf 16175177961)) (lf 3408225))) (node (node (node (lf 13490004101) (lf 7379472334386467536924) (lf 13490004101) (lf 13490004101)) (node (lf 11289920815357227335731) (lf 105012487356424) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1794139) (lf 891787497707765768) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 7748515317645549535288) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 131953475846196) (lf 10537312403) (lf 10537312403)) (node (lf 16711622837) (lf 105013292859412) (lf 16711622837) (lf 16711622837)) (node (lf 1925351) (lf 81369766199308) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 270363) (lf 7084387488397454164012) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1044940128051331110) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 801722103438393364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391803)) (node (node (lf 102815948431499) (lf 9150449853951027707962) (lf 102815948431499) (lf 102815948431499)) (node (lf 16040714439) (lf 129749620613180) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 891820483057057828) (lf 16846315731) (lf 16846315731)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 8265105220901695832128) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 1062972120760156228) (lf 6107619411) (lf 6107619411)) (node (lf 7986896951) (lf 828753596807315494) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887652997285959254020) (lf 7379562406379015110684) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538930286629) (lf 909832137216704520) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555816989) (lf 1062924286098178056) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 1062957271447273532) (lf 1007727) (lf 1007727))) (node (node (lf 12416376981) (lf 119859653066816) (lf 12416376981) (lf 12416376981)) (node (lf 33539064504365) (lf 1044940126843371540) (lf 33539064504365) (lf 33539064504365)) (node (lf 6912794663) (lf 1044928579017981964) (lf 6912794663) (lf 6912794663)) (lf 3408145)) (node (node (lf 1564815) (lf 136350985551916) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442438) (lf 882803389875388466) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1135037413930598572) (lf 882786896731209748) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 1179664) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 8265123239698251857992) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241853461) (lf 1044957722653294666) (lf 6241853461) (lf 6241853461)) (node (lf 13872528070710259417144) (lf 1044928579018129450) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 9298167905236374257692) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 105014769303564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 8707691939896383438856) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 8560199085085080240196) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 1966192) (lf 6107389979) (lf 6107389979)) (node (lf 95509714830349899919622172) (lf 108864469516324) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13282196222757368004680) (lf 127550328635404) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309861)) (node (node (lf 12953329809) (lf 7379562419573154644020) (lf 12953329809) (lf 12953329809)) (node (lf 128106595147913) (lf 882806688410271800) (lf 128106595147913) (lf 128106595147913)) (node (lf 1974385) (lf 828755793682972708) (lf 1974385) (lf 1974385)) (lf 3408215))) (node (node (node (lf 13355901063) (lf 105563585773596) (lf 13355901063) (lf 13355901063)) (node (lf 1080969475363537040) (lf 136355548954736) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 9076798001593970114710) (lf 129755190755416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 8560172053591711318066) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 138550008840236) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 122609640030220) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 8560181037701221892104) (lf 17248821469) (lf 17248821469)) (node (lf 8657838145) (lf 1044956066809086040) (lf 8657838145) (lf 8657838145))) (node (node (lf 51131384569869) (lf 7084333445201925619756) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705568800) (lf 860285396503117862) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960491) (lf 828743699055018004) (lf 7449960491) (lf 7449960491)) (lf 3227955)) (node (node (lf 100067236438150) (lf 9298167918430513791028) (lf 100067236438150) (lf 100067236438150)) (node (lf 129207314768011) (lf 111057050353724) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952553) (lf 101160975794212) (lf 17248952553) (lf 17248952553)) (lf 3514795))) (node (node (node (lf 1006739467) (lf 6862999529118679597084) (lf 1006739467) (lf 1006739467)) (node (lf 100617462112403) (lf 666607518017028104) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139091) (lf 1062924286097981448) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 8707746009480191049784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147990677) (lf 109963377180726) (lf 12147990677) (lf 12147990677)) (node (lf 33539064487979) (lf 1004396185324437524) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 4026826764) (lf 1876069) (lf 1876069)) (lf 3227907)) (node (node (lf 221199) (lf 7379562415175108132908) (lf 221199) (lf 221199)) (node (lf 12027736546106405347334) (lf 1004400584847409194) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 68727060930661) (lf 7305739396888977145876) (lf 68727060930661) (lf 68727060930661)) (lf 3350935)) (node (node (lf 129205167055019) (lf 117660227125306) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101190345) (lf 1004411581708681284) (lf 15101190345) (lf 15101190345)) (node (lf 16712097973) (lf 1062957271447273508) (lf 16712097973) (lf 16712097973)) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 9298239982621621616704) (lf 1433647) (lf 1433647)) (node (lf 133055538446547) (lf 122608834773062) (lf 133055538446547) (lf 133055538446547)) (node (lf 16712130775) (lf 91265371176998) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 9150449837458353291292) (lf 5301739535) (lf 5301739535)) (node (lf 11363464596172608782356) (lf 1004423672310235144) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8389402717) (lf 8707628889501600137224) (lf 8389402717) (lf 8389402717)) (node (lf 909407) (lf 111056580591676) (lf 909407) (lf 909407))) (node (node (lf 12416360585) (lf 138551351017536) (lf 12416360585) (lf 12416360585)) (node (lf 68723570860077) (lf 1062972117538930708) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257831) (lf 101159096745996) (lf 15638257831) (lf 15638257831)) (lf 3277077)) (node (node (lf 4362346525) (lf 8265105209906579554348) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 945860937054306354) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 891794095985967124) (lf 7584210991) (lf 7584210991)) (lf 3244363))) (node (node (node (lf 1006706695) (lf 105562780467216) (lf 1006706695) (lf 1006706695)) (node (lf 11745468561) (lf 138552290541646) (lf 11745468561) (lf 11745468561)) (node (lf 1761367) (lf 122609640079442) (lf 1761367) (lf 1761367)) (node (lf 13872528070709319761976) (lf 8707755008982864412714) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1224996691971784712) (lf 98967589650476) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669491) (lf 101161445556236) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 945830694041911304) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 990899676335767620) (lf 1827007) (lf 1827007))) (node (node (lf 14698127515) (lf 119861129461846) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 115461539381284) (lf 516155) (lf 516155)) (node (lf 136905372803301) (lf 1044942872669356044) (lf 136905372803301) (lf 136905372803301)) (lf 3309863)) (node (node (lf 1315106070263595045) (lf 9298023803242437673012) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 15638012041) (lf 945860937456959544) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723052) (lf 93464394285092) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3293529))) (node (node (node (lf 1188959098322862084) (lf 119857237147676) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 32439284441139) (lf 8265123242996786741326) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348809) (lf 1062977068226936936) (lf 53332287348809) (lf 53332287348809)) (node (lf 8255135803) (lf 882806686598266936) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 136351119769646) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 120959097602060) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 1044909887320686600) (lf 942181) (lf 942181)) (lf 17249050817)) (node (node (lf 121506572230805) (lf 7084360466799689891884) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 882796792805621798) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 81369766330388) (lf 16846266603) (lf 16846266603)) (lf 3375413)) (node (node (lf 1035927981531652230) (lf 9297996782744185028662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128657491845258) (lf 12818513980) (lf 128657491845258) (lf 128657491845258)) (node (lf 1990771) (lf 107756703416356) (lf 1990771) (lf 1990771)) (lf 3309923))) (node (node (node (lf 11476787339) (lf 8264952078723155656732) (lf 11476787339) (lf 11476787339)) (node (lf 837769598330101906) (lf 122604673597448) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 138003542139035) (lf 666607515668217864) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599021) (lf 945857082723811384) (lf 16980599021) (lf 16980599021))) (node (node (lf 3691175955) (lf 136351656640566) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 882786897200971796) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 120952453365772) (lf 7315693637) (lf 7315693637)) (lf 3326211)) (node (node (lf 1319067) (lf 9298023798844391161900) (lf 1319067) (lf 1319067)) (node (lf 127007486189767) (lf 882798991828877354) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788191944845590572) (lf 8560117993903508357140) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473729)) (node (node (lf 1053937981860438154) (lf 9298167921729048674362) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15101190289) (lf 945863686705791044) (lf 15101190289) (lf 15101190289)) (node (lf 16711983285) (lf 111056580591652) (lf 16711983285) (lf 16711983285)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 8043681241621995257920) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079569) (lf 990899676537126980) (lf 16175079569) (lf 16175079569)) (node (lf 136355684057268) (lf 1062977062656868388) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 909820593553129611) (lf 7379535384781250838556) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1482805) (lf 74773166522376) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 765686706262540296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 8707854095871248138296) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1761431) (lf 123157785346106) (lf 1761431) (lf 1761431)) (node (lf 1126004372998078618) (lf 945837291984273428) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241477) (lf 1062940778772611084) (lf 15638241477) (lf 15638241477)) (lf 3326217)) (node (node (lf 1269911) (lf 8265042159511796252716) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 1044957720505810986) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091621) (lf 945837291111677972) (lf 139104396091621) (lf 139104396091621)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 85771570872336) (lf 1409392645) (lf 1409392645)) (node (lf 11745452175) (lf 123158724870216) (lf 11745452175) (lf 11745452175)) (node (lf 6241853523) (lf 1062972120894373958) (lf 6241853523) (lf 6241853523)) (node (lf 16577781943) (lf 8707755006783841157158) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 9298059818845317169180) (lf 13892722831) (lf 13892722831)) (node (lf 12148170901) (lf 105013292728332) (lf 12148170901) (lf 12148170901)) (node (lf 139103322218715) (lf 7231952413996934955016) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 127550328864828) (lf 2105567) (lf 2105567))) (node (node (lf 101165137297544) (lf 123158724870216) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738221912093) (lf 105015708942372) (lf 35738221912093) (lf 35738221912093)) (node (lf 15503777959) (lf 990893079265738764) (lf 15503777959) (lf 15503777959)) (lf 3490077)) (node (node (lf 1319069) (lf 100067638165556) (lf 1319069) (lf 1319069)) (node (lf 48933166948361) (lf 1004423675128807474) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194287) (lf 8707809040083765051412) (lf 16175194287) (lf 16175194287)) (lf 3457359))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (node (lf 12953428113) (lf 138552827412566) (lf 12953428113) (lf 12953428113)) (node (lf 118211661586583) (lf 1062964968028889170) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018041) (lf 7748461271151486107698) (lf 17249018041) (lf 17249018041))) (node (node (lf 1204243) (lf 1409068) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 122608700391436) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 7305793433487435923464) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 990900775847395398) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 123159932829786) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 120959097602084) (lf 1564855) (lf 1564855)) (node (lf 1080992019110461640) (lf 120952453791756) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359023)) (node (node (lf 30239724199943) (lf 113261777895476) (lf 30239724199943) (lf 30239724199943)) (node (lf 1486237360290619402) (lf 1062954527768805432) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16175194345) (lf 97860561813540) (lf 16175194345) (lf 16175194345)) (lf 3342685))) (node (node (node (lf 9731907719) (lf 6641602571436743295004) (lf 9731907719) (lf 9731907719)) (node (lf 63225878470707) (lf 9298240000213807661152) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120901705) (lf 828737101985054728) (lf 8120901705) (lf 8120901705)) (node (lf 16846315739) (lf 1062950674377441336) (lf 16846315739) (lf 16846315739))) (node (node (lf 3556941843) (lf 1474612) (lf 3556941843) (lf 3556941843)) (node (lf 16711622839) (lf 127558314950668) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 828743699054886924) (lf 1892581) (lf 1892581)) (lf 17248952513)) (node (node (lf 120957017759898) (lf 8855247897879028072492) (lf 120957017759898) (lf 120957017759898)) (node (lf 125357748953220) (lf 105014501244966) (lf 125357748953220) (lf 125357748953220)) (node (lf 16846250187) (lf 6789167512429386874900) (lf 16846250187) (lf 16846250187)) (lf 3522871)) (node (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 127556167467068) (lf 13893198023) (lf 13893198023)) (node (lf 1990835) (lf 120952453562404) (lf 1990835) (lf 1990835)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 131954281152576) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429406352) (lf 1044957722250641476) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147507) (lf 801731999043043366) (lf 8121147507) (lf 8121147507))) (node (node (lf 80999653353768227677749252) (lf 8855274910680699322396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538661834789) (lf 891817738707189768) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810525) (lf 891787497707962376) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 107758045659196) (lf 1056887) (lf 1056887))) (node (node (lf 14429642887) (lf 109964048269376) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 122605479329812) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 891806189405683724) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 1237135) (lf 119858310889516) (lf 1237135) (lf 1237135)) (node (lf 963883583378350214) (lf 105015306321970) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9298240007368016167084) (lf 1062930883168141332) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (node (lf 16040452239) (lf 7896134315027861192776) (lf 16040452239) (lf 16040452239)) (node (lf 6241804309) (lf 122609103208522) (lf 6241804309) (lf 6241804309)) (node (lf 66528440295513) (lf 828755795830571050) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892706439) (lf 123155772080156) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 14965571596) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553499295962) (lf 828737104132898824) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056415) (lf 891820484265033796) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 1753174) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 107764957872164) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642341) (lf 108856349261836) (lf 66528037642341) (lf 66528037642341)) (lf 3195173)) (node (node (lf 1319057) (lf 8264979113515059462196) (lf 1319057) (lf 1319057)) (node (lf 110514274869385) (lf 105015708975160) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 828753594659684388) (lf 16040911023) (lf 16040911023)) (lf 3342675))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (node (lf 105564794618000) (lf 131956428636256) (lf 105564794618000) (lf 105564794618000)) (node (lf 999917328870719638) (lf 122610311200856) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 1044932977064640562) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 123156845821996) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 111057050353676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095537184) (lf 8707745983091911983112) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 990902974870650954) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537050976269) (lf 138555109113976) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601592) (lf 129755190755364) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 1062977062656868364) (lf 1925227) (lf 1925227)) (lf 3506479)) (node (node (lf 100617059360903) (lf 136351522422836) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 108864469516348) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 882806686598234148) (lf 17248952557) (lf 17248952557)) (lf 3440993))) (node (node (node (lf 13490069641) (lf 94568469331996) (lf 13490069641) (lf 13490069641)) (node (lf 11289920813158069854226) (lf 74773166129160) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 51133398278219) (lf 74772696367112) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 882806687940509752) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925139) (lf 138550545711156) (lf 12147925139) (lf 12147925139)) (node (lf 16711688377) (lf 81370236092436) (lf 16711688377) (lf 16711688377)) (node (lf 1990887) (lf 91262015537164) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 270351) (lf 102266124582956) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 1062954526560845862) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 8560090972305744085012) (lf 1941613) (lf 1941613)) (lf 3506491)) (node (node (lf 129205167038635) (lf 9298023806540972556346) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165199) (lf 129757338239036) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 945863679390810148) (lf 16846315699) (lf 16846315699)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 9150548936441364922432) (lf 59927477723149) (lf 59927477723149)) (node (lf 7718232147) (lf 945864779774967878) (lf 7718232147) (lf 7718232147)) (node (lf 7986667575) (lf 882796790993616934) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887652997286160605188) (lf 105563585773596) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538930286613) (lf 1004418174752014344) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389369947) (lf 747672308961034248) (lf 8389369947) (lf 8389369947)) (node (lf 1007711) (lf 108857557303356) (lf 1007711) (lf 1007711))) (node (node (lf 12416376969) (lf 123158187999296) (lf 12416376969) (lf 12416376969)) (node (lf 33539064504349) (lf 1044916484390510612) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 1062942977795899404) (lf 16040927463) (lf 16040927463)) (lf 3457297)) (node (node (lf 8191210140627507527822) (lf 138550008840236) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646665) (lf 1004410480989077554) (lf 1646665) (lf 1646665)) (node (lf 1135039063399366828) (lf 8117450179329202356244) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 117661569302606) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973254165) (lf 1062972121162809418) (lf 5973254165) (lf 5973254165)) (node (lf 13872528070710259286072) (lf 1062942977796046890) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9346855575561) (lf 9298239962830412316700) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 93464864047116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 882780298319200264) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 945863679793578052) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 2031736) (lf 10537361555) (lf 10537361555)) (node (lf 95509714830349899516968988) (lf 108858027065380) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 136905372803303) (lf 129749620326412) (lf 136905372803303) (lf 136905372803303)) (lf 3326245)) (node (node (lf 15100813457) (lf 105565196386356) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 1004410481391730744) (lf 15638012101) (lf 15638012101)) (node (lf 62129856946281) (lf 93462515236900) (lf 62129856946281) (lf 62129856946281)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 109961632350236) (lf 13356032135) (lf 13356032135)) (node (lf 131954281660560) (lf 138554572243056) (lf 131954281660560) (lf 131954281660560)) (node (lf 6510288983) (lf 129749620613208) (lf 6510288983) (lf 6510288983)) (node (lf 8255332443) (lf 990889780731117618) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013723795) (lf 98967723868206) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 12818513932) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304993) (lf 8707754990291166740488) (lf 15101304993) (lf 15101304993)) (node (lf 17249050873) (lf 1062977062656868440) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127537679366701088780) (lf 95669054717996) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953526433) (lf 1004400584578973734) (lf 12953526433) (lf 12953526433)) (node (lf 8255266859) (lf 81367887282196) (lf 8255266859) (lf 8255266859)) (lf 3277107)) (node (node (lf 126456052433063) (lf 7084387493895012302902) (lf 126456052433063) (lf 126456052433063)) (node (lf 128657491869899) (lf 122609103093820) (lf 128657491869899) (lf 128657491869899)) (node (lf 17248952553) (lf 990893079265738788) (lf 17248952553) (lf 17248952553)) (lf 3539297))) (node (node (node (lf 2885787659) (lf 7084360458003596869660) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 1004384089891045384) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510733439131) (lf 666607514057605128) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227422780) (lf 891813887195267128) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12147925125) (lf 1490998) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558541550665754) (lf 1004403881905946644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 107756703219724) (lf 7315726437) (lf 7315726437)) (lf 3285391)) (node (node (lf 778267) (lf 105564659515436) (lf 778267) (lf 778267)) (node (lf 12027736550504451858438) (lf 860288695306485802) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 68727060930605) (lf 7748461254658811691028) (lf 68727060930605) (lf 68727060930605)) (lf 3375425)) (node (node (lf 129204361715851) (lf 123157785346106) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174932169) (lf 909834889686761540) (lf 16174932169) (lf 16174932169)) (node (lf 16980533429) (lf 108857557303332) (lf 16980533429) (lf 16980533429)) (lf 3457393)))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 9298276011418640646208) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119861130453138) (lf 1004423676470984774) (lf 119861130453138) (lf 119861130453138)) (node (lf 16712130743) (lf 1044926379994873894) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 9298023790048298139676) (lf 5301985295) (lf 5301985295)) (node (lf 11363446580124630417428) (lf 1044940126038065160) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6510321693) (lf 6789203534629336137736) (lf 6510321693) (lf 6510321693)) (node (lf 115457138689183988937637950) (lf 1044946171204288572) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416458889) (lf 1638472) (lf 12416458889) (lf 12416458889)) (node (lf 68723570860061) (lf 105014500835364) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 882806686598234124) (lf 16040911047) (lf 16040911047)) (lf 3293461)) (node (node (lf 6509830173) (lf 9150548925446248644652) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745223) (lf 105015306551346) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449731119) (lf 8560181044298291658772) (lf 7449731119) (lf 7449731119)) (lf 3293515))) (node (node (node (lf 1543577607) (lf 8265006115321614434320) (lf 1543577607) (lf 1543577607)) (node (lf 16174669997) (lf 119861129461846) (lf 16174669997) (lf 16174669997)) (node (lf 48934106587207) (lf 1004423677276291154) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130793) (lf 1062942977796276266) (lf 16712130793) (lf 16712130793))) (node (node (lf 1224996691971768328) (lf 100067101294636) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107859607) (lf 12818284556) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 74772696760328) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 1044942872669519940) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 123159664394326) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 122609640030244) (lf 516151) (lf 516151)) (node (lf 136904835899593) (lf 108857557303308) (lf 136904835899593) (lf 136904835899593)) (lf 3162411)) (node (node (lf 1315106069726666756) (lf 109963242962996) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1044945627757707400) (lf 101160975851576) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657395039200723048) (lf 990885382684229668) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 123155772080156) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30240126951443) (lf 8265123247394833252438) (lf 30240126951443) (lf 30240126951443)) (node (lf 66526963769431) (lf 1062977070374420584) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599027) (lf 945857082320977976) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 100067638165556) (lf 14161436819) (lf 14161436819)) (node (lf 1405189058262908980) (lf 120952655151116) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 876647) (lf 1062924286098604040) (lf 876647) (lf 876647)) (lf 17249018097)) (node (node (lf 121506840682645) (lf 7379508371979579588652) (lf 121506840682645) (lf 121506840682645)) (node (lf 6778593349) (lf 1004410480183771174) (lf 6778593349) (lf 6778593349)) (node (lf 15906726091) (lf 1044916484390027284) (lf 15906726091) (lf 15906726091)) (lf 3424565)) (node (node (lf 1400875) (lf 7379562420672666271798) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212746) (lf 6376063036) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7718199347) (lf 108856349261860) (lf 7718199347) (lf 7718199347)) (lf 3342691))) (node (node (node (lf 13624270987) (lf 8855247889082935050268) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620331187) (lf 860280996443275272) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 138003407855819) (lf 7231790284410349322248) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599005) (lf 8117513249515194957880) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838921751) (lf 138550679928886) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 1004410478975811604) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 127550328438796) (lf 7315693605) (lf 7315693605)) (lf 3178761)) (node (node (lf 1319063) (lf 109962706092076) (lf 1319063) (lf 1319063)) (node (lf 113812943986823) (lf 1004411579963850794) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314358828) (lf 8707691946493453205524) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3506497)) (node (node (lf 1053944578930204810) (lf 9298239979323086733370) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16174932113) (lf 945863680263340100) (lf 16174932113) (lf 16174932113)) (node (lf 16980418741) (lf 115454627168292) (lf 16980418741) (lf 16980418741)) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 9150485886046581620800) (lf 59926403964965) (lf 59926403964965)) (node (lf 131956429406408) (lf 1004423676336767044) (lf 131956429406408) (lf 131956429406408)) (node (lf 138554707312820) (lf 8707628905994274553894) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 15944059559947) (lf 102265050841116) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538930286643) (lf 882810539452432392) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 828737101985251336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980484317) (lf 8707908139066776682552) (lf 16980484317) (lf 16980484317))) (node (node (lf 12282159251) (lf 131953878499386) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 1004418175557320724) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1941733) (lf 828755793682972684) (lf 1941733) (lf 1941733)) (lf 3178765)) (node (node (lf 1269903) (lf 9150485875051465343020) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 1062972119015325738) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091565) (lf 81369766526996) (lf 139104396091565) (lf 139104396091565)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 8264843985735028801552) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 131954818023496) (lf 16040452267) (lf 16040452267)) (node (lf 5973368901) (lf 1004418179181199434) (lf 5973368901) (lf 5973368901)) (node (lf 16577650871) (lf 990883183661350950) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 113260167282716) (lf 11745222795) (lf 11745222795)) (node (lf 12416622741) (lf 81370235961356) (lf 12416622741) (lf 12416622741)) (node (lf 123709890977949) (lf 7305739390291907379208) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105535) (lf 129749620555836) (lf 2105535) (lf 2105535))) (node (node (lf 101165808402568) (lf 136352864600136) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723839311917) (lf 122607894986788) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266164902) (lf 1044936275599491084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522845)) (node (node (lf 10805813393) (lf 7084387492795500675124) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 1044940128856637490) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 990873288056700948) (lf 16040943823) (lf 16040943823)) (lf 3490127))) (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (node (lf 16174817453) (lf 123159932829786) (lf 16174817453) (lf 16174817453)) (node (lf 135804116164759) (lf 1062972121699680338) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712016057) (lf 882803388063383602) (lf 16712016057) (lf 16712016057))) (node (node (lf 3422724115) (lf 113261241024556) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 108858027065356) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 7453367386077380771848) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 1044943972181147718) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 131956428636256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 122610311200804) (lf 1564847) (lf 1564847)) (node (lf 1117020816129425608) (lf 127550328864780) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408175)) (node (node (lf 56628540203047) (lf 117659824472116) (lf 56628540203047) (lf 56628540203047)) (node (lf 1486246156383641610) (lf 1062972119954849848) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1974511) (lf 97862440861732) (lf 1974511) (lf 1974511)) (lf 3318163))) (node (node (node (lf 13490004103) (lf 6862963500321660567580) (lf 13490004103) (lf 13490004103)) (node (lf 63225878437907) (lf 9298276037806919712880) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526963769417) (lf 74770817318920) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315707) (lf 7305793459875714990136) (lf 16846315707) (lf 16846315707))) (node (node (lf 3557007381) (lf 117659824472116) (lf 3557007381) (lf 3557007381)) (node (lf 12953526453) (lf 129755190755340) (lf 12953526453) (lf 12953526453)) (node (lf 1925349) (lf 81367887151116) (lf 1925349) (lf 1925349)) (lf 17248821441)) (node (node (lf 120956816408724) (lf 9297969755648862617644) (lf 120956816408724) (lf 120956816408724)) (node (lf 125357748953220) (lf 122606687289382) (lf 125357748953220) (lf 125357748953220)) (node (lf 16846250155) (lf 765693304540315668) (lf 16846250155) (lf 16846250155)) (lf 3277113)) (node (node (lf 96218878664843) (lf 8265006138411358617658) (lf 96218878664843) (lf 96218878664843)) (node (lf 16040714443) (lf 127558314950716) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 127550328635428) (lf 16577880275) (lf 16577880275)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 136352327729216) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069697294480) (lf 1062957277017636932) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 8121147479) (lf 828753594928267302) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887652990688889487364) (lf 9150422815860589019164) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538661834773) (lf 891787499385962504) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510321755) (lf 74772696563720) (lf 6510321755) (lf 6510321755)) (node (lf 1056879) (lf 990899676335603772) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 1572928) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 990873288258060308) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 93464394285068) (lf 7047274567) (lf 7047274567)) (lf 3326221)) (node (node (lf 1564823) (lf 123156845821996) (lf 1564823) (lf 1564823)) (node (lf 1035941177416278150) (lf 122607492366386) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1080994218402152620) (lf 7305793440084505690132) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 8043744296414825070664) (lf 96218744414351) (lf 96218744414351)) (node (lf 5570600981) (lf 1004423676739420234) (lf 5570600981) (lf 5570600981)) (node (lf 66527500640313) (lf 93464394432554) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892968591) (lf 138548935098396) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508531) (lf 105014500835340) (lf 65424767508531) (lf 65424767508531)) (node (lf 123160135155868) (lf 8117396129536604045320) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056383) (lf 8560181070686570725444) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 1785946) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 107758515421220) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642313) (lf 5906071564) (lf 66528037642313) (lf 66528037642313)) (lf 3227941)) (node (node (lf 1581217) (lf 8855274923874838855732) (lf 1581217) (lf 1581217)) (node (lf 15638012103) (lf 122607895019576) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 91263491948580) (lf 16040714415) (lf 16040714415)) (lf 3490133))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (node (lf 131954281660588) (lf 136354475212896) (lf 131954281660588) (lf 131954281660588)) (node (lf 1108007568553951382) (lf 127550328922200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615731) (lf 7748515314347014651954) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 131952938975276) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 115461539381260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 7453376393276635529224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 1044946171204403274) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237020685) (lf 6641611587432091074604) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 129757338239012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 765693303332306964) (lf 7315742795) (lf 7315742795)) (lf 3522863)) (node (node (lf 127005875364007) (lf 138550545711156) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 108858027065404) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952557) (lf 909828284765110308) (lf 17248952557) (lf 17248952557)) (lf 3473761))) (node (node (node (lf 900799099506311300) (lf 8264916049926136627228) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920815357093109778) (lf 122604673400840) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 104576584825608357357961242) (lf 990866690986311688) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 8117450199120411656248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626131) (lf 102266795671606) (lf 99516339626131) (lf 99516339626131)) (node (lf 1116998273120780468) (lf 122605478903828) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 93461307228172) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 778273) (lf 8264979109117012951084) (lf 778273) (lf 778273)) (node (lf 12027736550504854519879) (lf 1062972118746890278) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 68727060930667) (lf 828743699323617300) (lf 68727060930667) (lf 68727060930667)) (lf 3522875)) (node (node (lf 129204227498123) (lf 109963645616186) (lf 129204227498123) (lf 129204227498123)) (node (lf 16040714383) (lf 891820491177246788) (lf 16040714383) (lf 16040714383)) (node (lf 16309182643) (lf 107758045659172) (lf 16309182643) (lf 16309182643)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 15906218155) (lf 8855446067257749012544) (lf 15906218155) (lf 15906218155)) (node (lf 12470512453668972421138) (lf 1004418178912763974) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16712130803) (lf 891803990382575654) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973575) (lf 8265006121918684200988) (lf 1140973575) (lf 1140973575)) (node (lf 31339638464533) (lf 74773166751752) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241869853) (lf 6789167505832317108232) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 990900775847247932) (lf 974959) (lf 974959))) (node (node (lf 10805747849) (lf 131954281152576) (lf 10805747849) (lf 10805747849)) (node (lf 68723570860085) (lf 1044957719029415956) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577798375) (lf 97860561813516) (lf 16577798375) (lf 16577798375)) (lf 3490065)) (node (node (lf 1318945) (lf 8043708252224643252268) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 891817741525762098) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 8560172037099036901396) (lf 1957999) (lf 1957999)) (lf 3162443))) (node (node (node (lf 107762072748165) (lf 94567664025616) (lf 107762072748165) (lf 107762072748165)) (node (lf 8781505959233624260750) (lf 119860592590926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241689621) (lf 115461539430482) (lf 6241689621) (lf 6241689621)) (node (lf 13872496543862660726840) (lf 8560172049193664806954) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1224988445433233416) (lf 9298275991627431346204) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957927) (lf 105015306240012) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553499295900) (lf 891787497708158984) (lf 138553499295900) (lf 138553499295900)) (node (lf 1958111) (lf 8117513256112264724548) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 2064508) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 122608834625572) (lf 1564735) (lf 1564735)) (node (lf 132506789404873) (lf 891820483057057804) (lf 132506789404873) (lf 132506789404873)) (lf 3162407)) (node (node (lf 15101075617) (lf 8265006135112823734324) (lf 15101075617) (lf 15101075617)) (node (lf 13490495625) (lf 891817741928415288) (lf 13490495625) (lf 13490495625)) (node (lf 70926084186217) (lf 882798990016725028) (lf 70926084186217) (lf 70926084186217)) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 1277980) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281644176) (lf 8043744299713359953998) (lf 131954281644176) (lf 131954281644176)) (node (lf 5973401673) (lf 129757338239064) (lf 5973401673) (lf 5973401673)) (node (lf 8255332411) (lf 1044932977064869938) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161207443) (lf 109962840309806) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 6376062988) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564941984) (lf 8560199052099731406856) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050865)) (node (node (lf 85837127663781805736280084) (lf 6715425585324827770924) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17248559289) (lf 105014501015590) (lf 17248559289) (lf 17248559289)) (node (lf 7181262891) (lf 882786895388770324) (lf 7181262891) (lf 7181262891)) (lf 3309875)) (node (node (lf 126455515504774) (lf 102266795671606) (lf 126455515504774) (lf 126455515504774)) (node (lf 119860593516682) (lf 115461539381308) (lf 119860593516682) (lf 119860593516682)) (node (lf 1974505) (lf 1044936275599491108) (lf 1974505) (lf 1974505)) (lf 3162467))) (node (node (node (lf 5033271307) (lf 7379508363183486566428) (lf 5033271307) (lf 5033271307)) (node (lf 133603213615283) (lf 105012487553032) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139083) (lf 6567707497755597504520) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 8560181064089500958776) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516339626117) (lf 117659958689846) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 122605479100436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 108856349065228) (lf 7047258181) (lf 7047258181)) (lf 3293443)) (node (node (lf 188431) (lf 8265006130714777223212) (lf 188431) (lf 188431)) (node (lf 12027736550504854511622) (lf 122606955495466) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13429734148749317144620) (lf 828743701202665492) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408193)) (node (node (lf 837765199746654346) (lf 138550948364346) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893181585) (lf 909834883244310596) (lf 13893181585) (lf 13893181585)) (node (lf 16980582629) (lf 1044943972181000228) (lf 16980582629) (lf 16980582629)) (lf 3482023)))) (node (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 113263120072776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133055269986450) (lf 1044943978019749958) (lf 133055269986450) (lf 133055269986450)) (node (lf 16577880279) (lf 1062940778772791334) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 109961632350236) (lf 9731956875) (lf 9731956875)) (node (lf 11363464596172608667668) (lf 1044909887320743944) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 68725987057693) (lf 801715504489578504) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 115454627168316) (lf 2105595) (lf 2105595))) (node (node (lf 828750302433935496) (lf 113263120072776) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738221977645) (lf 122606955348004) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911015) (lf 891813885987192844) (lf 16040911015) (lf 16040911015)) (lf 3375389)) (node (node (lf 4362346513) (lf 9150593961442522431532) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964745) (lf 97862910935090) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194347) (lf 945837291514511380) (lf 16175194347) (lf 16175194347)) (lf 3342667))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (node (lf 12953444497) (lf 123159664394326) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038939215151126) (lf 1044950575089516626) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130745) (lf 8707908131370195288106) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187983) (lf 102266124582956) (lf 1187983) (lf 1187983)) (node (lf 135802102669479) (lf 14965768204) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 990866690986704904) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 1062957271447437380) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 131955757547606) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 12818513956) (lf 516143) (lf 516143)) (node (lf 136905372803273) (lf 1044943972181000204) (lf 136905372803273) (lf 136905372803273)) (lf 3244331)) (node (node (lf 1315106070263537668) (lf 7896107282434980642868) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1663051) (lf 105015709204536) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 1044928579017981988) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3391835))) (node (node (node (lf 9740205138888510980100) (lf 131951865233436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 63225610018867) (lf 9150593984532266614870) (lf 63225610018867) (lf 63225610018867)) (node (lf 66526426882121) (lf 666607512983797768) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599019) (lf 101160975827000) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 102266661453876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 122610311200780) (lf 106115288719541) (lf 106115288719541)) (node (lf 942183) (lf 8707908112678497615880) (lf 942183) (lf 942183)) (lf 17249018081)) (node (node (lf 87971467575444) (lf 98967589650476) (lf 87971467575444) (lf 87971467575444)) (node (lf 1459221259681832964) (lf 1004411579695415334) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15906726059) (lf 1062930883167944724) (lf 15906726059) (lf 15906726059)) (lf 3359031)) (node (node (lf 10994520702001000833034) (lf 8265105215404137693238) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1695823) (lf 14965997628) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 111055640952868) (lf 2023667) (lf 2023667)) (lf 3211625))) (node (node (node (lf 11476885643) (lf 9297969746852769595420) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177462849682) (lf 860285394489851912) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 120410684874907) (lf 7305577260705321746440) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 990893079266000952) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237139) (lf 105565599039546) (lf 1237139) (lf 1237139)) (node (lf 138001260044443) (lf 891794096455729172) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 129749620129804) (lf 6778560549) (lf 6778560549)) (lf 3211529)) (node (node (lf 1319055) (lf 7600959372857044434988) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 105014769680426) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091627) (lf 882786895388966932) (lf 139104396091627) (lf 139104396091627)) (lf 3522881)) (node (node (lf 1053944579064422538) (lf 9298276008120105762874) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16175079625) (lf 1004418178778546244) (lf 16175079625) (lf 16175079625)) (node (lf 138555110080740) (lf 120952453791780) (lf 138555110080740) (lf 138555110080740)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p30345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0a509c46308b2284a268c4b909a13fe6231845912793fde01983669feb16842cf84f09fe30d1408182c899031f34400c803100131be25c819d093a133262fcff118de05440a98c5e98df32040a68c6e9fe7146c2a14ff198f6319c0a78cbe9fd717bc7f54fef826e057a7f6c1b102453fae06e841e9fd312e436984cd1eea0d427f3c56909e13f9626081b10db2135a182c34306093f8e0bd8185023d3f860d884d69fbf06940c281629fbb034c2104fdb9fa63f5a7ecc283003207c40a083069faf01240ec4fd58986131420d4fd38a46147c35e4fd183ca0c0a7e7c0d3083d3f3633183049edb1b5c7b643598db60d627e5c50f008214cc03087e10e071f1c3814fc982060b3a7e3c51b03a93c6e1a081af06b11d1678d87449f8b0264110430786860c1a7e1c3430cc60c1a7e0c13902c93efe2b4808303f93ef627b85329f7716b42d484f09f7301d40f14fb7877a0fac1c94ec7907e227c045897c9d5b3b1c75e83a11d593b1e1d3839b1d8d3ed6354869f0c953ece36186749f6304142274f0f8aae3c3c7d54faf82f606140904fad868617842f283029f5701e40f147898f8e1e227d4c17b030a049a38ec7c70e393e9e2ea85c50d793e9608080d503b213b413f4fa389d613b43374ef38a4a3bca3ecc0e702ad1cfe35786ab03a208da39cc3410dce06dc1ac47158db61a22326c1a10d9e12e42cd833f01320bc43e487cf10361fdc394874510321c543fa8fa1044202e405d85bb0b7a0774288803f00ea00742a884f503c61d0c39f87c70ffa1bdc3ec87390016138c0e580fb0c2605e434e812b0c9a0c1a7d0c59b067e026410f47f19022204c3f84f9f89721b3c2674f9d89fa154403a8f5703c23c5c3954f9b9f061b5435e4f99898e13141c946498c82192435e4f9780f207823a8c80b0ea13e564c7857514a104a627885f10b150496092817d02513e4e06e842285670cf41594f9180460d7c02e8f8f8dfe1e127b9c3391ee53e36011835e9f171dd47c4c81b0e891c8640987209f0f06bc7c2c105024d3e0e32f865d09e13e062b085b09eff15941ea866509e13df61a083589ef7140c32385429ef305cc05c4f778972068c7b984cf1eeb1df43e8c7d30fa13dce0d183529ee3040c0d782e3024d3dbe1a1866b1edb167c35e4f6b89860d0c33686bc86cb00d41b24f698bde037413f41698bbe13c430c860482cf059c0bd81689eb3138c7ac857a9ecf13e40df4f658a26010c1ba4f63835a049a7a3c05f101b1cb437fc80d0dfd1bb63768f469e7b3cf46e94f61808201827afc14908d619c425a4f5d8fce1cba7adc78d0f053d663f2880b0fad3d5e013821303813d562a785769ea7034400c4f51834a048a7a1c35f0af61e1c3f3c7fd0fcd2f06060840a8ddb13cc2858dd31cda00bc3768bc10df31ccc37c878906bd2f066e9850b1cda00bc2798bc103791cf67a1873c9783374c2838f3d1d051bb65e08dd30a1639b401785071d0613cc272839507320e9c73a8cad00960e3c1f28e790a9e1bb479e81bc9e7f081c0de4bc19ba6142c736802f09e62f041af83951e7d2f066e985071d063cf42858e6d005e13cc3cbc7890df21ccc0de46ed8e661be43c48dd30a1639b401784f30dda35dc3cb835e977f01041b947978a1639b42818e8109ca2efc5e0839507320e9c73a8cad00960e3c01883ed0032045c79146ed8e661be43c4872b0dda1e5c6e9850b1cda00bc2818e8109e613947a88e7906be0e541cc83a71cea32b4025838f07be0f1c03b8d229ea3142c73684e707b610bc21b8e7f08e239ea7a5c627021e0b3279fcf4b1e7e39e27a5cf4d1e953d3e060806e9e9b00a46914f4b89e6139403880130a0e140c7418e811ba6153c1cc8f3d1cea0e3c1ef83c70f2e1bb47a4c72b03793cfe79f8e7507323d1e2818e809e8b11c42104f3f89ca004c79f4f4390161e0a7a0c22303ad3cfe1f2838e9e7b084c6914f3b8026003c0374f398f2e202c3954f3789fe06f279ac11702220652799c627021e113a38dc7ed0e351c1e3cb880b0e0d3cc631e86430d793cbe33084869e5b146c795c2bd0afb01440ec45798afa13642bc4f298232044c0ca4f278ad2020c1ec4f2589e216c42f086bc9e47033c06681949e43131c2d783f09dd70a9477547938f8e1e4a78fc22304a13c7634e85bd10323c6e40d87ee9e33202c3cb478d8dda1e3278bc80b0e793c5600b80f89e2714241b44f118f1e1e623efc10503291d5628783728de31bc43ef46f58dea1d523c7c6f10f1d1eae3cd87fd0f553c3e1e38f0d8f3a1d0a785c57b0f2e202c3f24f098d8616f2783c3b506c93c1628583689e07175c2a24f0181a203e23cec6f90f393bfe36486348e6f202c39b47538ea63bf63fe873e9df71f3c77cc7f70e291656084810d003116462ca84e70b213bde085810700313bd608080ff00313bce02a81d886a30ce41a84ef180f608940ff4eef85421826068827e8c071824274860291f73bbc16d82d511f53bbe48c88f185ae23c2776ceed084a10c47354eed9cda10ac73d4eeb81a23ba62f2827e9dcf05f40c281649dcb069408181269dc704dc09d83da9dc305fc0c3816499a30e641d383a319a13b7e353869f03d60c1a76ec04d00a206526d0c4270862368276dced91db600740108ce09db73b6463a802718bd3b6600f80250056318276bc1a3069d) (ReplayFast.packedGroup 6 0x4fc00c50f9821e114a87bc60f0c6943d609a815ea1e7036c06b8194a1e305947e0813703f943be1db90c4a1db0eec2a45075926e240c83a8856a1d70d0c09c8194a1d304e418350cfa19e0d7a7c5cf8b043d40c60d19030a1cf04e47e650e58bca18123ecc12f092e1f62852c18720320c1a2a5c7d7214915262a484e50a953c3e0cc87170e4a3c3a83cd0791df73bec05c50e383ca0c1a86dd0db027e09ea870c5070c01437e3558486a1b73da486d827ca1bb067483c46fb8df6055a86dc5ed090d43663d287cea1af034413d50d5821e1142835c10508a11d9615987650fb91c6636181990aea022c38c47a1a0d61e8a3b6c7a101751bee392876c87c30f8c1f0850f0df60f22098c13105e9434e04790d18e1e1e2a867c533219b1bc43c250cb8cd643260f68306a12b0d0c84a50c78062011c00c50c580660d8a861c521072143060818122a17f04ec2538164a17b07ec85dc4e709de1812856c1eb215942e628186048b731fd42dc50b78f7e1f2a85ad0331f5542ce1718738a1630d440ac90af8e4a1df2856c279003117a62f48628a15707947e15073825a41ca854c135026e0062839c31d20e5429e2f18fcea14b1fbc2dd50a382723f0a850c50b0c09427e35086a90d114276049857b21371c3c3f5509983fe086284bc61f0d7942563338305212717a435e50918b3a087a847c1a91f814236299908b8de21cb2844cee307e1421e3be87d109a11bee3ce86faa10b00a404950838cd60c1a840c661094a1a2283fc3311a69416618e9058a0fb026405c507b8d6208da83cc49f0d8a133a83bc32920bd41d609690738ca60bda838c55f03f141be28583668fbf13143ef467786a219dc3f68776a0db03c40758018a0d71ed42204f7783463dda7e5cfcb0b75414e3689052a0d31cd43c550679f423e24388506583d215aa831cef7059d418604e83e2a0bf066c24f8f76a0bb19b4245505b88b60db430a80fd08814166329849f0d8a1f2c3f68674a0af040c166505586a240cc05c5053a0721fec2dd47bd8f7a1c7a828c727102d413e68782131c7941360bf818d0241412e28d90498092075a823c50906c1411609d8488a08714941c8504189fa40fe1098f57207b3d742bd503b828a19b424445bf8d6211422dcc5bf0d1e16e281cc19b206f1b441a850358bbe1812819c7170ef940c63698350a05f1f443a64f778da63dda816c1252057040c177501d8a06151a7fdc7f50b793f4633084888ff71dfc3fd4fcb9f4a13427e4c04700dd3f162678fa58fa21fe23d0c7a10e213e7628d8fd69f2f06340934f79a04a3bec05d4f7786a21df43e884ce808f011402381949edb14042a14f0f9ef2056238cc0b90b761c643fd4ed7813602ea3eac76f0fa9208606e85ef0501207e006801501f119361a1864c846b0d1c11a41298a0e04a240ec3451f91206e1d08fca90330ce47bb481386864072099c4bb026520461a38ffa9017197c7b6480380f23c3a3fec33f1f891fde1a38fd08fa7040c7d247c784263e723d7c5571f2d0d4e19c8352843f0cfc10f44cf8972133a15ac33d0569088619f8220843b0cfc10e478186723b5a1a7c339069d0d3619c834c86970ce41a543e1897e0f823bfc7810efd1dbe3c0876e8ecb1e043b2474f8f021d3a38cc7810e311e9e3e987ae8e4b1f4c39247738fa61e9a38bc7d30e2d002e3b9800a8e6b1dcc39a470f8ee61c3a382c7730e091d663b987588def1f1c37b47c38f8e1f0a3ddc7c70f751c363e3870c8feb1fdc3fa47a58fee1e923a5c7f70e951d76401875c8f6b200c3da47ed902620423dfc8130f7d1dae409876a8faf206c3eb4179903605e23dec81b0f791ec640d87b08f43206c3d0476990361da23afc81b0ebd1dc63f687708ecf1fb43b3479b8ffa1e6a384c7fd0e11138e40584e28dd7202c375469d903e1a723eec8210d391f6e40e869c8faf206434e44e38fae138a394c7dd09c51bee3ed84e282f31ca40bc400b8df6002a37bc6f700151bce379800a8ddf1bbc00546eb8dd6002a814c03506d10bd619d82f485ef0cec17b443f897a10fa220c4bd08810f8e25f83e2899b12e426644cb8972132a6d0c4351b4140462619010a013068c8044ffd86863ff2797c4c31e5d0d661a083589fc313047f04fb1898a3ec27e6c3431f99409e1738f1aa04b06847cf4fab8da63dca39fc5571f5502ae055873e9f2717bc7c94f5789fa3d5a11bc347046d0fc626383f08907130c24142cb868a0b2a167c345059d0b461a282d086130d0c184430386860c0a180c3430601114e262845288a31314228444f898a113a164c34505910b361a282cc88971314225444d898a113226bc4c109ad122e261848a890f130c243448589861212244c4c30911402e172900a9e6713147994f4b868a3d2a811c0351e09408677981d90a360ef280fc4ed0c011d864018760a03b0794180501b8272057a80cc225202f01ec0fd5015809a029c0eb50138362049a2c2c57f0b0a13c2808c1431e5d403e0248055077908d635e82350329403602a85250725029e05580a70031402e1a2861d02060b32804c4b90da6133276fc1411dbd401e187846f893a11ba802c19b061e400e0968156a0031b2c231849d18de3ffe0ce87d502ae1c9e3c087269fd3055c10a815488df068c7f441338266196c209846e9ffb198c1814ffb83e6)) (q (ReplayFast.packedGroup 6 0x2f5e1a28347037e06ec0108201150e164c0249186968b2abc5b28a7f04c22dc45a287e30e6a06fc0dd802f040241c45bc820317912d165578b6514fe2d645a28bef0a1e14c45f08a8700422f5a5f0d123155d2f5e5578b6514fe09845b885070b661be45d485f50d0e2f245eb858f040206ec399870316b23d845f74bd78d5e0d0c0c48345068e13ac2ae855f03b62fd42448b79007200540248079040610841418a8703762fec5c880210e56032c3754ba98a0e17fc5d1c4ef0b152d165578b6514fe09845b88b9a8e8b447c3a287fc966716cc2984a7f965a2d2453f8b5916660e645a2878b0e0a448c7b08a76968b0d7c53fc023230529f628386870bfd1be613086f9168a2cb24ebc02f1e7e06fa37cc26116e229f44eb86f90736010401791168df300bc5b88b59183e0e9c37c49d796b22e8c53f89d69747448c54e4a7f94fe29f25cdc02f0df129f65ac8bef181229f401083a10082445a5c6c4ef0c012dc6142919516e22cb48c28b9096e32dc41428b458a0e2cfc5d1868708622d125b8c28516e20a342838b8d17352e8e1a283471752181a5cdcbdb084e181c2f18bd6971b1a1c5f0843117b52dc68ca8b59231e2e9c5b8802f173606f25b8c20120e22dc41018b8c9737141c39686f1226e18ac30286030bc61a1c5cd842b17453cfe39686f1226d2e5e1a18345068e3cfc0e94a7f805e0e6437cc6f9037d09861a18345068e09848c58a7f172e3cfe00a8283175313b40ea4b97868a0d1c0e94a7f96b20d141a38b91172e2c845d481d3232e13ac0178343068e004c02481ff14fe2dc48c08f3ea32f0d141a381d4a32b0d0c1a2834704fa09ec2769193802a076a8c8c343068a44945c8518f86860d148928b96a31b46345f783a114f946365ac8399074e275a8c5c343068a30245d391530bca09f41528c3f077f10bc589426196b20d0c1a28347077e302460f8b4918b6448c54e839b15c23e343c1878b0e6a3d5c13081d303aa004c275850d03fe138c2a88b82979b01d404743bf979a462c1df8a7da2462a1a1dfc3bf22462a821dfc3bf005e2d648918a7d151a1e341cc878306bd29f65ac8345068e074c0ea91230072004c2758a8d15260f641cc83df0ea90efe017918f077e153c53e918d04c21ca439a81bca31f2d641a283470a1a143c0ed8049151929f635783430d720d141a3820114fa13ac2b581db002607da8c6c02f16b20704399878906be0e644ebd123151909861a1834504c2097c4eb4a7d86860d1c100820703f2448c53e518b979a460e8918a76979b2d648c18bef166600bc1d3835f0f161cd47b3828d1799460e8c18b2d00460e840209189a2ee0d7a8c3c4eb03b546060119180a3070e840208021230645a47b39185851a2f228c1d18307423e328c1c0210a1e0e84020834706821e2c3c287050e6a1bc402f81bd0a6202cc10085b304a546061d0917f808245a28bec343068e45ee2b4808303fd45e68bc8083159545e61a1834703fe15a456551778f161c140305175a2d206f25b2caaf068a0d1c5b284e503a945ce2ab83c6a2e300441b4516f89d60f628b6c46d11552d965b28aaea2d713e48468f66a2d320340305167901a06f28b2c78f0ddd44ce1ef80b30b66102a5b5c43d06dd2d961a2834706d200340e94b618dee1cca5acc345068e149402a81da963b0d141a38fc695e342bc0ab4aaf955e2bc458e8b6b22662d648b28aaf15e2063c35a8b6508a2109c8538b60a2cb2c745b58f03875e14642818f02a2c7175c203515f80ee1ccc8acc70d0125449e07984ae96a30f947934b1d963a2d845578af116ca109c8118b58963b2c7427c8b51155e2bc4893828522b240a48af51618a1e0dba8accaaf15e22c7427c8b51224e0a142748fcf22b2457e5ac802f03821ccc3c48b65163a457601784f922b70e8c1af5159831e1ad401a8363075611425abc04b07212d4e03c855707912abe5a99127050a2c740158b570e661c7455780e8a29b01dc0494b5796a22c740159127050a070427984ff09f22d648a68b6a96a32d445ab5157876a0d828a6c0e1031e06048a68120955f2abc0a68b5696a703240638b6122a62d4a8aac50506c1454e1a1834522a303742f78282a29f15742c5514d876a3fda8a5c5cb049d452689f808e8ea7000400181e30ea609ba5a8cb1d040208441018b5096db085c8384b5196da2d44838c343068e41c28a3c30f1361451684d8092a28701d4049514185e615447dc513f8e121cba89ec6870c0544ee43a8873062221fa89cc3a10a1e01041ba51378732143c7de51318a320e421dcc3b9226144d60198368a267141481451318a0a3fda897c5d704a9449e89388e4a25b178c7ee512b831e0604090512985b22382893d12716a62c741468b56a24f0d0c1a291258bca09f2891c345068e448602481d2a23f166c2dd511d8676194c3eb5055833e4152849c5ed2125446e0d8810509ae1a8422847b78abe162a3d2c10502411a3e04d87b70f621e943e483e30d1e442288cc3a31f79445e030880d037d44560a2866d090d444e04f80a10031444636f910a80d304dc09a806900ca0062819d03306a5443e096865305e9443631282d0a21706ac26b510983421342883c7350e5144162cc85ba8e471fd439151038c220ad27cacf95149944062978946a1ff05440a98ceaa1fb3efc245807f21f7) (ReplayFast.packedGroup 6 0x32c39586eb184a046c5514c25898a131c020803f16df30948068b6e97db0a148e18c4715ca06443598bc7054a2fb45a782cd175613e40138c330196177426d872b0dd60bcc3a88039170e09b41568f9916dd47ae07984b0a3d3476c8f48bed041e2d3a53fc3a714fd47a610a82131655476e8f4846ca3a7157c0fe51d1855a2d728e6c4f9037947060608408a2db068c36983531eea4022868d0d106bd2f9e5f3846ca13b13142638395074e0e340258a749f33088c0e94c5d898a131c5b3900d18353166068828096d302cc2d9840c960f2da48068c1c88db2c1c811846d180e2c367ea8c3d084e3132236cb0d08da10ac62c4c518982130c24b8c5098b33f542188c3a98a31274523446d9faa13040c1818b09862ffc2368a47093a05944554b0d9faa309c617842b17f12c1e7ea8b11160e10945864c438ce62bda619c4f9004e0702611c5e501a20a941404ab789fe2ada606c4c10306062c261902323810dce021851306e52d2e640863895cb308c6068ae51886316258bc04b1f312b9657284c3098212bc2568b171846303427d8b4b1866153c2b680770052473484e4c23a3a2314428591d30322060c21e8c23075a048401a91da875b131426383ac962f2b9462e91e918b22c5c6068c439faa10ac62143ad80960eb41c64b17a3d2141c5a58c3318b213140c1818b09860da48118011162e058420e814f22da310a8f4c68723b9479e284902897cf13040c1818b098647025a5cb4b15c92e161718f7c969747945c28075237e31742a884c109862d2c27e8213004e08645f391e7095e42763388c5d029242728f3cc5d042647745f3cbe718ba1ab435281830316316434481650ce6054c43851e58986131c1eec0830ad20f728f1c5e50501478626084c3095d477e33884b0a3bb130426184aca3b70eac1b351d98986131c1eb83d5001e139c1b44f93898a130c7c95091813a42428ebc19d1f4a133a7b9c6d31ee63e2e04e859d1f1547560c881830241474e262892ca3a33f5462151cf9ff60d4a7d2cfa50b79473610a8be6869b1b441a64ffb9ff61dea8e5d16700c547261d383a11806306c1c6838b001a13941b351c595b247148e3c42723862b4a8e2cad9086a2aa28e1c4c509862b227eac5e31fa947060af84ae9593034c20e4ab19592403455851bf8986131c8dec55d07a946ee025838c892326544c784911319442e36c84ab221546e60368256a36f19b40a283068cef1b1c3288676a087015482151b58dba192a8d9d0cd0a6146c602181c8981301dc6044c9b840a326a8d7c519071d46b63308482a357157c2c751a98ba2163a8d3c55d07b146960fd84eb03ad468e2b483daa343422c0de50e58a9e0f1c872919f80ee023a8ccc4ad027612da8cbc4ad096e44ce09d848aa1f306940af50e5a26615da5dfc50f07422efa1e3c0770a9e0f1a785c551041a3ee25b8c50f074214ca570c2b704fd2b6e082844c959f189c87c4acb89ce13941f2838f157b004c1ec4ab7805e0702559c0770a9e3c2c1e34753804e008463446f583d6050418044db81960a341379197038106ee37a84db03761cac78b875123311bd613587530dea1cc40dc474180560bcc06381e30e823c5c37a872b04de136c0e044df854a439226ecab709ba0a3455e44dd957a13fc0178ab303821ccc3c484dd054e2b541af8465074627343238ae089bb2acc01784ff03821cac78b875115962dc478c873703b62ae415684dd04da138426f85db0bba072c567800515b513760ed8009000e032c0e58acf09ba178c56dcfdd08d60f22565c2f30e7e2b2c56a8431084e2b6c567919d8bc6466e2388fdca33309ac13484e10012078a8cbc7510e5542c60cd90b0a32b1a1c573c5070c0d2a965608aa5086a2b52394c1db06860d1c0e381c50e521bac2a6807103fd2ace100820304222acc8388ae6a31f0ab416e518d8ce215ea8c5c7330e3a03a28c4c31112b520263bf88088eb309bc3ac8728a30f1b3431a88090efe0d4a4edc6cd06a5275627384ef0bfd22061a18345068227544ed83291101460e39b81c8a2f315442bb517789da13a42a3513786860d142f282a304f93d761a28eeb154a2b048a9842f159d3cfe1a3834104a9307e10981bc981311b41e44bef874e0d7a5f0c1bb17af3d742bb4a8787423d82535c5510a9e2e0c8be8c308df329ac01186f894d72a1c0148a6a96e345e45594b658a1e14c258ecf11078d2abe2f1841e83b72abc58e81da96b300bc0118a76951b01d403b8b7922fa2fd253fc02322ed1d1601191888e7b1cf41af46f9803a2b020edcb6503b6098613084f909ee2cb2130cc0909fe2d220edcb65155e09845b88a7f03b6448c5ac8c1f18122a741cd8041005e0d141a3834103a607545cb801309d614345d386f90ba2093a37cc343068e07fc5c1820103822f9439582f31e2e1e3439f837318620f7c1ec41db955e2d9453f86f904c22dc40ed874493af13ac2c541db955e18ac5ac8345068e448c0ea850d13ae0d1c557834503aa13948918b6516b22fbc54385f90742076a4ebc02f037e275c3968a8d0de20e9c7de4b45874e3e323a2caaf16ca2d648c68b4483b72abc5ac8b6517de143c2b68345068e2f5c39587330e5a3c5c38186f10a6614c42d986c90b161644275855d0abe08040ed8bf516f200e402487af150e166c010874500bd))) (q (q (ReplayFast.packedGroup 6 0x477e1cf83a51bd5471e0d191c6a3bb323c6f7839b1be9476e00f8c8aa3b32acc767500987420e9c7584781a0123dd43c051c78da6421c3c04b4b88ce02565a584d08123184431c4001812a000404851af8766012c8d751c5990213424b8c8010fe525ae4b58323061625c24b5c96b062e25ea8e1c023074e00fc5f691bf97ce017a8d9c1a702bd463e025838ea2e346cc1af516992360cc4429516791a6212c19488c0a2b71ffc31a5141802607ea02dc02100b52da627b8b6897c313f45f044db8bba136a3a0c28f0e813d0e27d8f4289bb3d7426e44cb891e132a580c0751601448e014915a9fb7448c7ed4c578a2a315a606c0d918192e660d08b98983f009c60f47a780561e9a88cc20b2281435627f90d4a19b08348665117804247323a9c02f0ea5443e18e910ea17f06ac85f50d983623e12408c66b10211e063698780a04f1b6c81350d5805e0d7a5a2c4f71689433603a855103c142de23883daa13b3c8c07c4fbd8c4e43527ccc5150a2e1af27a4c5e5054618127a0c289231d3bee28d8f409dbb18441594dc783ca46da6b5c4cf21b20f8a62ec0530719315e2ac850109e1313628e838e988f1ae435884c5021a1144621c04f032930d661a8d6b051a356a61ac299051e371a0e4c511039130b60ed8bc317062e9c10182f3055a06ea02dd16700b5137626e8ac0984f3f4c76e81d8981b062c0c4909305012cf622e8b3c97ab0c2c187887a8537096c14d4bd18ad2020c25483da978f169c2784b9981323bec81248198da620625c7c09b0b320f8a0dbc1b70dce135a5bec5b3081d2d8e040847907b52d7e0d48f7c96ab0bac0914ab1885210d455844cb88aa04cc85b84ca967b1b2c87b4b37883a13a48b847598eb22a5628590230322060c89a81208eb314a4072875905422a548e38ad896630a8c13f4b1b8982131c8e04b1785c6048a558cfd517fd2a560728c03084614a43ac8b3123862ffc21e84f91806108c554836b098213142948a9515160ef40108a3108c6206a54acc030d4a131435985290236192c5da862f128118062f286008f4f0a5c0df443988722c8c14c8b8e88730a441478b2a882b0a6414b8bae81cb10540728fd517fe3f5421a8c3a882b03942178429180503962859135084613142618ab101ca45c420e40e581ca2a542148a9881cb038476d91d906b603941e0cb3d08522d0a072c0410742123460984f91ec2206c37e87050dfe1e343f1872d177e0dd429881bf08b2183c3648299052e039431a86eb100e1e9c21c841509c60f045ea4ab19faa2ac4219842d18752ac661e84291899108e2948c0d084603848ea442396aa2f445aa8b3715622c5c276852909f22c6c21182990056083c0a6918b0381108e26284c3018a03242118b6296ab0ec45e34b178a52303458b8b551f262d8c2148c5c962f2c5c5af804903221acc12c8b7d059a07625becb1716be3f5c8248b37184e13e4148821b16be088c5be8ab10056081403a81c10e563c5c3a881e109c22e62613c529182d3096070812096ab13142638b549827143c2888c1318b92e6615582b71732031c1364c1782361d62609c50f0a2214a47ea8b63085230361508ab096ab2e648068b5496c713142638b63201a305a558c4c5098e2ac25fcc02122d12f9e39b86fc955b0a845564bc7898a131c8dd4bab97560a241498b8e97572ebc1468b8a96ef1c143ca4b4f8eb20a845a7902315892d3e15091c4963f00fc88b4aa9873a0e64601475985422aa2236c0cb0bba1d62150c2a1237e11b2580c20915e7054c049446d85422b945a78b1f16ee479457984f523b22bf40148b0108da0d7a5bbcae5169e2c7c15091e515e62c445bb91d915f92dde2a8820d09ea00a45808c431e852c7e5a78b1b05422b9458f8b4716ee47645984b77a38610ac59e4b1fa3ca2c7c2a8820d09ea4764598802916860e8c5bb47278e4e1f725bbcf430ce247725b9c307184511b62a8820d00ea00a42364b6fa19a3ef25b4c3a3223243341af4b4f969e2c6e1508ae5178e2dcc5b48b1b16de2ddc8e18c4696df131426385110a1e2dba5bbcbab23ca2f9c27c84c3098e2ddc2a683d4975747945f38027170f13e47a44b779e2e138c7dc85dd05e2308c5d54b01a13a0e645804b6996e60a848f28bc717ce009c57284f9183e154426084c70e661cbc38687e7179a2da42bb4b73854247945e38be715e62e1c5b9821916ee479443691e102a62e025b9c149004e4794356818b060e2ddc5fc87331eae0a346118b7297f31c3426184c707ae01c40494be7842608145c34bc7a37e0a823f4c75104d511b626084c318250a8623684c317ce13048ed91e905422fe45e380770a9e2b9427a8c0d0ce215ec3f4870d012605242574c0da3ba11b25fcd1c3184e30946068bf8984b109c6164c138f161e1c38787e7012615ec5f7c14923bd2fb6288803f03912f1e013801d00522cc48778a7a85430a840138b4e85432b94150878b0e6a47345a742a1978e2a8c61a82a115ca2d3c27c8f49184a01dc27c86eb037a031439987030e1a2fb401a8bef18252fb661284c1098e03e40a4808d00c202cc1ca8408978f30d41508ae503221a940c186b317da012408d8f7d0c96315c5e382cf11f618bc4e64bed8062470c6238c57018201bc1db842718250a8603b91c3188e2b941428bed05422d3c5d580271866) (ReplayFast.packedGroup 6 0x243c40c8930990b08341098c849c7b38f46a482051c054b2e7028bed1b614b26813824ea51714741f585b092df25bc94552c785460a9c7d78fcca493492c92452c5922a217419288cca5872434461832510a94b063fd9036a57f245447c82d912914af60d1819d10a54aee635839918e14ae62fe8da4a2e73fe449a47fb8ff64a026a1c07922e533ae6a18d45085a33aa717cd2f1bc608147174c638406318a95bd011234d4ad64998fcb1261216e247885aa54706cc1ac527b84123212834c51f254608ac0d9824e80c70084031880d901a06e255bcab720d24352935c3bd07ee49aa761c4fb09ee381235cc4f909fa13fc76146b78d721adc00a805324f54ace7128f46a5630a9c09052af8a2a4ab6280854480b700fc02d52ab8bfa17d47fa52a9921a249442a90071201241648a885d061e241291dd23b08be119c49e52a79ff2249a952c92708c62492951c22b049e075416f8358a533318c1038c609a034a641038d00a54313e471fc2051c7d4a7e67f84f91a99326e6398c9b1925381e6e0929b1c0d4a7667f8d05253700fc7a3504f840e413a75ec4f509f63af294cc03f09fa3d1e0108f47037d38e66f98e3904063a4a94bcef5024d3e3e7c680231f1d4a566269217002a1082712c041007e3892949c2132079497e2f7925ea52300ac63e40638042018a945d28b112d40e62fe9038a51f1aac3518688a07317d45e34ffb8da23fec81c528d8f923e24848528b93ce0c644bb4f819f0a49040938125020203d48148fb724de14547c052899a66084c6f34e359a6a38d41028de89f4b43cc20e4ead9d5a14bc7d252878a5e16f290bc6b10a3a485c92252858da20d4a941c4ff0f2d4a0636885baa4ff421c7d5527d873634fa7e5c6cf1f953dd60d186d309a23dd4818496f92de222c186886e92df0c94187896ea4f7051c0ca521f9ffa487c7e65279a4f20c44194888aa4f327ec18788b2a4ef079487452758bfa17d47dd47d5a1ba1f548395259a4b20c44194888ea4b322dc18789fea40b1ac492c46018a0e18028e2c51d24092cf6365845d238a2cf2939c6a309ae12944f45271873634e214fc0e7053d49be0c2818d010a3bd24f4c56107ce0f5217ac6b90d6e158c0ff89e900f606520b8cedd02e20bd2936c31713c9072e02181caa4d714742d85269862a0c5c44e482386420c2c41149a3813602644d147638e961d8a87bd22124821812404c80921ed499e2ac858aa4cb35bc72082911b95498e0d184d0a4c3162427840958d96183c22e8094a4bf0374210523384e248cc182525d8c220b64668437780860dda92dc1a1169549661f5906aa4af0df402b52558aa23d0a908c6ab0d6248425f0c54f17c1494e73a8e81073239b2928c31513c512ae35586a30955493e0f5808493d301fc92349b9912e279c18e8a1891330c44443487d90fa26e44f483151131285e36586cd142d33463668cd0a49b028402b524ba4960e8c1d48cb4a4973a441d28cc0a4933a9474683a71979491e2b181fea48b14741c55243836a135a920c4e5248148de50d8899063a27a2448c30b06420c8c4484a15942a116491b4fb79f6e14741de524189ce16c24d7c3210616223a43ed24110fa0c3c4d7524186420c2c446523f8ac20f62220c00d001e02c20bbc60f06da05dc220523d8ac607ea91dc94908b6250291cc07f0329311e35186b120d6311c26b523788ae281a50aca1508ca280a623c51d188d488e77a9223003148d61388fcd246706141665231874e31b2917c00f03f548b6009838ea45725c431b52298ac607e2913c3210fb148963b9877ca41714542a24c47a416311a911c0ed023d09d61708274895712ac344522189da13bc2d8486790ce2194187895890cf0c84185886682170b34165810b03ad487e0a081faa0a3128482847db8f7e1f6a90ec5150a85443e250910f063a04b437d4da58ab2163a5e3c5ab178d09de13b83049b3336942138d9890d30cbc434521ba426260422c8986a43341ac8c790d8a42f113c225810d071d48562f784f0933b040c1728f6284eb09d482b499b9336267c22d899c9337119c22f899aa427115c232899c8d1b37dc1cd8df08c7714bc46746378c761a3431b4c47a31e0e2c1c787a5002a311c0ad80f89b5311446d4844aa423122c0c2845287c7027407e83e2a0a319d482881568e3f447438f43e386da18541f1504589524112907c017002a02c27a5c2711e95483608782d0887f03f421f4fff9ffe133a3d0cb7700bd0f8e3d083e28f03127c19487809b5304242104d9b9b26366c1cc8da88dff09c47e646ef8dfe1bba905c00d071d3ab636784d082ef05dc1f14cc99d5a3322904c3a7074237aa903c50f22d5472e01091caa40b0de42d852039e2e3ee21bbc51306ed48060a2813d084147fe0109117074201047a351fd821e0b3a8c1d1830e553b2675f83991d913b2e010802718e5337e66f8ec307363b2a3cbc02f0f2d46c628991b0a3f743cc21047978f2e43528fcc027000244fc0de51f7a3ea337466a8397199947d68fa8eb1073e3afa8fac39b074a3b2279ccf39079147ce01581bca3e30eec207500181ce40025a5c6cb169547be2ba8a2aa3db01540eb4f8f9f1e018a8f4c575126d336e01f8f9099a30d3c40486389993336c6688cc8a3c31b0431a51df8e761e4c7b251dda3ba477c64583971919)) (q (ReplayFast.packedGroup 6 0xbac09250af8b46482a1a7d0af069d114e0c68452a62b061c245505d828a4172989c6650cd213c2988c735242d4c3e28b861f09e14c3611191eca617157427843cb8b861af203cc4bf097601e42ab83caa61313ac2c743c5897e12ec1e243c3897e12ec2a783c2a2c312fc25e9160878b01dc1e2530781a60062982c04106e109b62ee826c883b11d4210841d0c3e41aa032c0651ec54c0e2a783c880bf007402f4a7f807e29fa980c599093a475a3f4c6df1fc106ee15681b903761cac27087e8a5ff17c42fb8bc6a5fb0d1430e86bca347020c8d1520980aa4bf229dc53b0a6a13c2646cd391a7a0e646a3468d991a482434652fd8a4a0e3a646cc9119160e6464652fb8c46114297cc4eb09ce151a839d09304f91bee09686fb20e54bde2f585e70d794bd630f86bd0bd6114a979c51b03b14bc62f085df0d7920260cf86cd10120d4a0acc1990662022c0ac527f8da649fa977c1570eef1c843bb834aa4ff068c93f52ed8c32185c27852618b064982975c4a71fc10ace0cf82b2a5d3040c0d8900b05ca308c09152e785d61522972c2e510394b8e29f91b4a067467c38383c6856740cc05d425d84ba0aca6d4c6610cba1aa42fb8da906fe3e0a884c6cf22114b861e783f0a5bf0ec494052dd8d2e16f296dc44500a60e4296cc61b08a14b5e20c848aa5ab0e2c92292d38a421af2968cf990a8105867d78160a59f14241b3417788be05da965c6df09ad4b2607880eb068e029c0ca92c7826e41b2960c52f11d54ae67df8236a56b067c960522b8a5e48ac3da507ba0f60b42959c04f07194a1e0cf83508fe703cc0b347b58d924a1a0bbc5990d9214bc2de87f30ff21ed40bb52afa06602e208fc103023d4a8e015918b037d05de3b98176a543178c20d529f89da150294ec52f0c714a6662e8120a52b1794141518989ca13ac2c6495992b246244b35281809601ba843c03506c540de2b283d49d5b1b247565031835e0d623b5c66110851d1e36681a31f56119c84342f78a7614d47c1416b8e8e3e243b5877505ee05ac81b4f8b9f1640c23acc75915c90ece28c83b30a8949e628084eb0ab619242a14b6196c206e2939c70d0e6606e2935c2172355475e36791d69c9f03240638e4ea477240442a830f1219246e429891b063a23fa45ac311116926e693c89b894371b3c3628a1a92e325144a5849910b9216e24e885a9283115c4a04069835a03cc034815e8c6325c4318512389ee448a761c4ff1d85285e3648a16a0c316748304f6780423d9a90bc4fd183d09d63108274a08b198482251fd8c4e47f28f6c52523d948562d785a3049d413e91d92a6989b0fac6264fc58b824aba71ac51d09e1133636584cc9b6f33bc71a4d0b9a16084c1068db69a17342c1038cf49a13215c481830f121d33be6778d089f0315841ea4e3f9c0a38fc6a64cef842a082c1088cee9a133e0467982071a113e0610992d09c7b04540ca45b1a486101a28ac5150b6138961bc8fbc9c0f1b4c48c4d019bce34cc1028e32973700cc78949098a123fda031c0c100c512ae27f8b9a80c7171c03141b5a09e38f2031c6a30d6212ac1228063036a08ec1fd9241244234042009273248617e4885920b06c2129494a8da9024a3d8c07a8ef524de07ac4844d018956018c11d83fb2442490412286a30d621004175920b06c2490c50984a5252a41ac9638909923a33249258a151a020c3c23289089a03119443047fb83361fea28fc51f03a916ee3678fc50b7533ae477830f109d018e2558245050a02cc35586a30d62018c70385fd0d1208642fc848d0ac608ec90e8e25024a0a94945836120ae41ac6808ceb1c6f243449382d911e5340635b923b1a0138962558e070bfa17e490e823b0432158c0318125205249aa703c4ab0ab2162470384070b5617d42784e0780c60fdc25581ad042e08ec7c047fb8ff64a12680ce811ba632b48e18e7480c7018c81c840699d748ec6644a1381e6052a031ce250956018c2fe82190bea158c11d84f10a3a0ef41b4800f258e07fa031c2eb095608ec10b85890ab20e54122820101660fdc061928b24420ef403191e702973ebc8d940638ada0b4c14285970d0e0a8c15383691ffa00443d2841f00c6052c5098fab0ef61fd494089329427217468089468297284c48c406399d6018c95a92bd02962172031ccd900c637fa680c90520a512ae2fc90271a02152425592b91c0e247494c88c5190a413c1d483a51c6e081c6f846b7921a206449244aba04e4ae4680824f1c0e030c05f85a90b5a16bc94784070956129435b8c9b11891ade48e929923ea17f490b86b7242a3ff294cc5fd06c11ade62680130d6d470e27c83a100823d1a8dfc8c111a20b6445e5069926a243c16c88f49c0f089c1274d019a024a8c93a824e9a03381c200839525724a3c24682d31a024a6411f92cc9a034ae4947848d05a6340464291be9a034ae4169928f091a41a405991bf050a34049688cf3041633ba8dfd027259d34061098d009c0f381c11392989c0f381c712c5151ef5381e95c82d3251e123483492c908020e5414280b3043608fc9678c9b1c0e0eac71291c319fe4b2c00e91bea3874acc950929e9c0f470c35c929d040a381a968c20d042a36d294cc56324520a8c90f51c39c0a36c48e18df2990b321494c504fa09e36ec1068cf8a59f230440c88cca59b) (ReplayFast.packedGroup 6 0x31659f8bdb04de08043858b7f15e62d84584802b15aa01d406284d90e812d86063800323ce0862579c73f189206045ed870b16fe0bcc0c48b0902c605445b9473f818e408c001470b8e16009c56a470b868e0d0c8bd8c290e7e1c2c629473f842e09ba38dc07715e51c2e137820117b60a1427e81c10e661c3427e8ad500ee2dc43858b0884df031c0018343068e09bc5bf81f709b7003c782426f97b609bc1a182f3117d09be108820318a641c45bf40c7967e1c6c5ce802f09fe031c6298bdb15aa2de45b080c5851a083c0e0872b0ea23c5c03a82f303c6136c39f84e1186e30a413785e308e203142104b7998922cfc38d8b9d051a00bc27f86af0312083c0e0842b086e1ccc61b8b090e1a44b4580848922fa2dfa5b0cb6d16fd2cb628085c90b151c6e8a98c370686308c38d40c78686031c5ce9153184630dc38dc42f1611031e0638b7f15aa2cfc5ed9119051a3c5c3958f56818f031c0148ad4818f2f6c1a3834322f630a427d80c715aa2cfc385c077042a153c1468f57207e1cac3998f190e1a0f24049846b063a44b426d8c36818f2f6c1a3834322f630a458480c7051e2b5410a8077029a024c385871b01d12c36277842084b7096c7204af9898a425a560d09305052aae11481d682db11241c940bd80624c1a05bc0b702da02f23bdc6c90ef21dec40087f525ba18e2546c18506091db604d876d171d09de333827694d346247b641b38dc206cc7be496989ca13b4303495783aa074c275914092a706140af4171862e05c24a8c5d10b21253e05792f723f5241e0fb807b2471220600781f68e53187432546f788e6106a136c0cb04d91bae2ae83da89bb1374555467799fe080c68a4555842a33c22a9c5750ced0cde27f84f91ce10ac649a852f1265023601381c1227e0232134c50104c6162a000d0d1000109967368e7b085e35da131c4eb09ce150a0ddcfbd23da47f20dcc273059105ae854815e8193342c71c40039792098c142816b04022cb40ed8343068e000c5bc917b042e2fd46078ac10a9e13f47ab8a8d004e40fc39986710e1a2dc40498af902920c7415382a511022c345d8400384c60a140b58201165a0d0c1a2800305e62e448a88f5d17f6009c6118af9029a03248c581b880070d141a1800317222cb47ae8027151a098c142816b0402076c0dc872b0e663c5c0ef81bb038a1bdc062929483770d0c1a288ee8007000c59681bb004e2b020ddc263050a05ac10081b91659000e131828502d6080459681db0e561d4400182651761000e15681bb000609a2132c72b04ca3c5c131816b04023ee41538aa484cb1cac3a88263050a076c27085530aaa154413582b106820d0c47f8c0f14d20cdc13285d1120d0996368854a84c72cb41a1919104c62f2414688de84c746445968ac1004e46148c8816b04022cb41a1834717920bcc5bc917b042e2fd46078ac10a9e13f47ab8a8d207e1ccc18e915882d72cb45d28b8102d62b0454680270dd62be48c881db068a0a44132826312ad1bae5968ac1004e2a345c0816b174a076c1a1834521ae2e4413288bd04c7098c12d81c516c109961a28347129e096c4a8416b95820a1459683470682009c0b58f570382303c8a5826082d72a341a0834504ca25a41a38951050a2e9459683430e561cbc78c87e70dd62de47df907103f22fd4607854d09fa0f1c81f93030aee4244188865102d51bae3758b91174a0bcc5e442658dd62e441428bc9174a09941318b2d06860d1c1a082f316f241c40fc8c0f1582153427e8f57004e40fc395873506221ca44a946eb8dd60a9457c46eb868a0a1445e8345068645445fd8b2d03b63d740138a8d01920d1c0dc872b0dd6071445c4ba5868622fc5c0cbc9165a08441018c0f20e22de25b9c34310a12dc6012814d01252d1e27e8bd7242d2c462888530961b0ab45c84adf806242740ad8f3495372a6c6d58ebf085e3b4254dcd99086a10a475c47d982060d1431391fd0d7a0b4417082fd18190f8e2ce83e2875b15442bd40e5a136450a047cb47011e2a6c26184c7161a301c0728c2f07aa139c89a40e5811e2a6c5868c0701ca13e45b940e595be01dc0478a9b161a301c1d68c1d004e2dc40de873316221f6437b804301ca2dce1dc8ae496230ee41504b07a1a63e323cbc5d70819023e04784c5098e00fc0208b068de710f489c408f95be1ab40c58b73185e47945c080750f2e301c7ea8c3d011e1f6406586f316212dce56f80770f2e301c04787d917c51bce5b98ba4811f009c5b884c1098e1bdc37987330e12445c04780b315ca175c1da840e97c7142c56f8b11054200d4783479796e213fc3cb8395098a131c1d3839b15ca4cb460e4b7197c6083c56f47d98192031c5d28f9318791d7e27f83a50f2d1d6e27c911721162dc214dd183037905c616b825b0c22194c36081710eb61ffc407829b23c210cc33a41718ebe1da40b841ab827606ac2538162892b125409947bd892e1f643de81328f7f186c22547b38f7e1eca2d6c3470b5a1af2996c519071543ee2f18fb08287050c87d532b80fa0f62994c105264f069409053258dba1b5c2ff53238a0e162a454c4bd11513c6e0a2905d1fd63c6a990c1451e3719b4182481785da3c6a3bfc8170efe0d4298fc50b06c14c7628185fea617141c985531ba5e2178c2ef818f089d4c661768254a62f)))) (q (q (q (ReplayFast.packedGroup 6 0xb3416785e509be308c595cfd309e24e440f9830696472bd40914af7806203e257ac2d31dd62eac591828716552bbe80781d884db2ed40c886b3059a2e547ce91d104d91056577841515ea0a4c57b4aef964e2bbc14a8b2aa733146c2a2532d898a131c9964aa9955213142638c0317e60ea48dd8a8a9ecb10f47b248618a5e21829cbc5d71fe529fe53f8b4495a70a845695395805645aa628cc51091a060c0c5816498a3130c42d8c50a72713bc274858e884700fc02084229837306c1d58c0298a3130462888ac98df118c637539185ca1874579864b0a3641240eb81251dca207a9c7c34309821b6433192d2a4670d8c1b0800d09ca0e3a4a7c5af098e0d1c4a7505b8b56169c9c6480985be416c91982cd0d3e20221e5c5cf079538f603f811d1c794e362fd85f309e14dde8f68fbc82134ddc084844ca7173da482e5079811641e25fccbf9222d4e2636785bc9ef302647bc41598e4205629c3c3971a7d4e1677a81209383140c30349bf937e11544e04c4380a6310a9c1c53d0a7213c29c0c0830ad207ea7f1cfe302bd3f4e0e18fd30a361d62056c0ad0031430617090c0a6ff07b49bec5fd09e14d86329936092a706944a9537b8bc64de69008fcc9ef306847bc537788963ef430f827ea6eb3efc11e917aa6e705fc0228f84a6e3146c28c805700311f660c587d8a49b493400c536fa6260bfc0a351dfa3be072a9b6c51b0a06190c79892f10ace13c2546c51b1519007e00f8060a5a71474969536b81c204ac0ab531b8a7e4b5e30d91b4a41b06249064891869222423a0c6c90e81498e262931a84bb03ec12e4c478362311a79bc02f1e6d1bde369926282db14840b645eb8bd61bda08fc2e3023d1e9e27c87a680cb040403241b9820e06e209fc13f25ad286e3698a1a95970eac5654c47a40a311a934c30b24d1495e0569256a44f066c91350818db242026b0c28d1ac14da63be834a84b70c2c16a825aa6cf040c16853658e421f2c86e53638052450a9b0c12d1d594d7e2eb8250a6bb041496c535b81360aca9acc09b269920160cf92848b7316e440247fb8b321fea9abc23d0815125630a8494a6ab1b947be53538bae150a9a8c5a9046d4d3e17682e70c054d3636682b2a69700c4940505b8d521a8482d8304a6931b2c04851cf834616648e753478446093a9a2d03f10394d0e28884f90a654d0630c8526a67f00cc03748af864622ba99ec49f103114ee333866b0a754cee18e89ba907b06740cd819910794ce62e88218a66f122c2428661096d4cd60c680a9015a049c05e8122a39f1b448e753338a02162a998cdd31d06081c716532f85da06a2693c3a11ccd347e69383991a3d4c1e6538399196132161cd83a71ced104e30a84128b271a1c2c9480982fa3df23edcc8519351ece16d88088ddf184416c8634892b104c3d98494887f1bbc03041338c1e1f6c0994413882610fa8ebc59b23ad400e13882a89d6f0b643a34b5f8dca2d7a6cac31d200536466d08d9508523ada212c4251b214ba60d292e582be4b760c28122a54b069480d40a5814a0fc294ec6c70565493e1718eee9f2704bc7c94e8b885210d4745523995e24a1a91bc6510d8e19d22abc077040a155c0f150b1811642c2906c18b0d7947ee1098de2a3cb174412b519182720c028c5ce9507323a9220bc4bd0976105a883c4fd0a9e441c0e051899d6a10b46c951478ba2162a448d14711212a361dd8544859709c416582c90d522a320e5c5130395461604c81a10171460e15f81d88b7706842dd517d835e0b8c1ac517185ce1ce282dc17b1ef93f2e0d08fca835306a41ac4c6398ce318c6305059a0b24372756c0e720a11a3e2338eac86db0db482d845b0d1d3c860578f20a2b317ac20d514b834a43aa8a3c329018d22460638891228d450625088aca27f4a94230913b88ca252288cc5070b1d435e330842092e3237c18888ec8d0b216c4b8467f8d0a19fc35e50d388f6051a84dc3e5234d425e1fc918ea11740fc16750718f02215281fc5210c4e2d5a7ffc141249d3e4e0ce84931ffd3e36290861b16ad3db62ac855b0d79027604e859d1ad527f62f18606916b1b54325488da46e22d4446832913f922d618788b4971b139c5c64f5d9bde37f42178d5a9e1b1b543034f078bc61082768c07b00fa15aa761c6b10d46192a75cc6b91d8637cc27a8df09cf717c42fb84f09c83069496481229c7305fc0914dc9865e27b26d5c5210c360e4a6aecd5d1b330a3c6e44d15805a0d7a685c02918a713dc28891709893178c9854c3d9a863c343d74c378d0e453a617c687264530a60828c1d8c36113a607c1e5046d301e081857c97f7189c9064b6f874e2dbc5a2411f835e047a5fac1ed0cd60c225f1c03f00c12f6e1428f5697930f9462e4bb18aca11dc1ed4ba5860a45ea5cec73f04a92e4697b8420970301f41f483d696ff11dc81b4b7988f2056c2574b738bae15225b0c5d708152b2e56583e506ce0034007916f071d2cfe28586069613178c7a24af38c3a4b9256ac49d1031205e974827120151d06307845f253919e619786788e7f1b8440b470b89ce13bc3034505a4963322062c0c517b513662829156818b06040c4873f1612057c062814d15a90316062884d0e7e2c2414c8b3e818f44ec4489269110503160628b9d018e000c1a183450bca0a0c137c0111e09) (ReplayFast.packedGroup 6 0x422875c66709e12be657c862309e1431e27781fc9bef37dc69b839d1a7537de1d193869bd737dc6f5839d1be137de1d183971bed0dfe1bf852697cf2f9c03050c387ea403284ec1af14dd3fae2758feaa12b2a64641c777083d31fe591838e98fb31f46cb8c830736367263ecc7d074e0e6463f4c7d98fa0e846c746218c4a1884278448982861222849c1fd09de0a0a839c6d50c7e40d62d68e7aa01315942114feb89de18a27efc63f0c8a108a6face011bde0e646fa4c8f991e38041d38dee98d70ea41ce8c6a9fb7157c2784c2580a630927eac07b01613f2672d83a31cbd3a6674c8e91073a3a2274cc39707463a627d3c00315060e9c5f24cdf9b423a8c21b8d8699ab337c8048ccd0732335269ccd47246234e27d2c52323053e6e8b48325064e218a2c9c5070b253e660d287de9edf4bb42984f6d8d022a527b2c3f108193d46284858e9e8f2a542784f399bce0e9c6444f35823a04540ca4f31a442315a794d1b50a0e4bb2792d0a9032927f628589fc9e473c8c67f84f519f93c8e27c84fd1a993a1677a8f5084db34941368e849d2b16542264e41804e467a136c21304d938ee2a78f389a83020403e89de9a1b1f8c13f499b933634346a082051c75343610382131a1938f62e2920a8903120490645798ce615e26fcc2ff03f936e617f81fe9a9319840a34cf780ee09b2628c2111887083c6a4499b99ee37e41068db89303266c4c3898108ba261261dc141184f04f400c4c258892430a60dccbd07363a5260bc08107b5304e1a281030329300e8db925e97ff03b407a80a6814706b4051819497e70f34334931507e12026138880897bf172428083b297b31b6425284d6976b4ac40934ba1888611cc23a8ba0975f431484381209743108c0478c4c972b06c408281229723029c11b4b8b84464e02028c051009a06525bed1fd1fd52dde22892d920692d9e03f819496bb25f48f78a26846308c49234b4f8a0e2b9c38585df0bc20f2c2c64b438c36192a599c3b108a12cae94f85fe91f723ec46e91291399023e0478c42964f023c9b64b23811e4b4a58dc08f1c790f2e04783ca95fb023c8394af5811e3db2572c08f17212b7e047914a8cff023c33f4ad3811e3902483c08f120d2b060478ac08b5b023c2d64ac5811e2b7a55fc08f1f492ac604792f4955b023c9684aa3811e4b2254cc08f25ed2a5604792f09523023c96a4a8b811e3f2253dc08f24f129d604792fc94df023c84e49df811e3cd24e8c08f184d26fe0478f989017023c7d347e3811e424a3cbc08f21d51dde04790f28eaf023c86346bd811e4252023c08f008d08d604782348d67023c40546ad811e3f6a324c08f0c9114c60478f9a898f023c79844c5811e3dba261c08f1e5113060478f248873023c7914423811e1af20cac08f03290d3e0cd830f069e4012150c19b06421ddc9134191834a3f7c0914183811e310c1c7408f8542023c0c1819107763f5461d842f0d590a8615084c703060eec26091c08543023c1ad842715623f54569408d829a083c046426d9eae009c8a441919636060a0c5c4ed09d21512047ca95158a3f5454a8bff0306062c0c884c1098a1acc2638c0308462bf415091af0a062fcc21e808f09be046c13682cd172a2ed43ab8f9d0f262d747b282ad08c2277a047ca9518063f545ff84c7030646bc5f9843d03161304262808f13a210e423089be88730eec0c1408f98a2023c26084c30bf247aa211ca951562300a0c1ca910306108c21c8a991686130426385310fc629bc3cb8ae494df13fc0c584c1098e304c7b3872d0de22ccc20647e3831613042638c0318360ed4572840d1ece13e42d987598e5a1bc45b2453188462a645a1818b016614c46018c1b076a470c57245318846100c059843915322d0c0c584c5098e0d6c27f929b16ce40341de851b1ef5108e21c8a99168613042638abf031613042638c1308463d9c27c8f470e5a02cc3788b7d0a6110e654c84c5098e0e5455191c915c9060e5488aad03060e5421c931f1515060e0c18a7b031618ac3238ae50eb2304c9a1916b272a1f8c0178a750e6a29bc54541838322060c9588b2695470e5457a4a6f94f6062c8f38a6f1eae2a8a21cc35b072e10e2556ca91155a2c8c593c18b139a062c26084c508c611644e84b2398a2023c26084c3224e475258fc22304312b662748542955b191c3158ad9031606440c18ae518262c7c6128aac963f00848b54af58982131c8b14ad98982131c1ca83a9157f458c5724aa980422c7a548c1910306049a35dc4ed0c0910e61ca843915ca4cb454883a517e51a965bb8f6488730e541d18aa88783084c941418b83161a9421c83c10d760a6460b46bb9faa2f6455f842917bd0f0621c8aad1faa0f02356c2a115b11a9621c91d501c22d3a21cc5030316191c21c86a51e922e82352cb2b031510560108be2859f005c0fe418b95ea10e45c581910d66062c3ac81c3059e3bac20a418b8322060c091850315ea10e45c585e5050a1aec35681910d4a062c3598eeb18462c8c167443995ea10e4147828d164e2ab45a18b2b8c8e2caa21cc25908722afe5d782a1157d2ebe57a8baf050a2eae3238503217213b49a94b2b898213148b94b239656137a57ac2d30322060c3598af503860b3c5914af585a61d64281841505a60a1435d86ad03221a940c586b315ea)) (q (ReplayFast.packedGroup 6 0x19e23dec213168d107618a87bc81b7036c20e46fb863a1bea0b0c1a502c115662ac8a7aa403263c93f8974916722cc6b884291cd52c6e03d8b1a9aeb0b8440e48b3884e10d46ba47d58faa24c243dc8b324020c8c194887a9def3bdc16653b1a0da43e29d7c8e5275b243c9d5c2db12694ea6275801303ad48064db832f112d22ce4598a190642274a2f7c5ef24022082478c2db11e14cee1cf8e66a4d324c48e3890ea4bb4bc40ca4cd181b206523eac7d5126d14d629a938c97ab215449483291219242e07681229133242c44c488b91162f544db831513cd2f565ea83211359222e44b8bd51115246e0cd925d19a2183c47b490b92360ca4187890a9133218c44c8852a3ff30d46c38de305223922769d33b134d37269348dc88eb71d6c65f4ec59da637fc76291ff19b149c67fa9270a74f01fc0ff53a588c2118c49353918992118495349c390ee26cc19489c28eb73aa46f2875b1d2d494e3bb8ae4813b1b4c04e4af99d0239d43769253074244d4656497b95f2108a3c0c8690f0125664b3939112b521c64b5895890d321c4434897a8f031e044b140a3980e06b402880a303ad4e8e36b86888a0b1a3463e82990a094e864c2927f12e54e7e976939d8cf6108a9cdc08107ad31be02881d684930b643698fab0efa1f44637414184920504462539585a649fa4cfca952171261e4c3898508ca267a4c3c46108c6261a034c1ad00d203cc4a98120a7230ca4432538781e64c5a9bbc66108454db693f899ea6a703bc07b801890e30c8c19088709dab1aa476a532d81ea03b400c478192b6259c3c08864a62b070c0ea8fd383b63f4a262c4eb09de18a426252fd964645aa97bd37717f54b4e7138ed31bfe36dc75d4dbd9252249424f88549933081464c4cfb99f608246de4d11841e080c688487f9b0e3a8c2168e9e90eb227443a832710fd38c618c88749c5f45cc67c4e298c7e4b4a698c2fd01b20a0a439c30d064a21ca687cd1b1b960814714413d860e04f46868302954b38c469882051bc9137626e8aa499f338bc97b8d0f040633e297bc209041e36ea97ac50724594bc60a18c16a5a72bd49c652c984e2449a24dc49d0936218a42dc85b148e125c45652bb92624a3624e8856a4673e14827522d952a17fa0a0c5d102812ac655892fb09e147560178cf099c300b46704f8b8c46149a1bfc62306fd3dce1a181949c7f014c08283929b8345cc0da4db7805e314a33bcdb70cee08241078dc09a53084c10a8ddc98a333e46288d2e99b7139427685fe993713fc66d4c438b2a3bdc95848d79dea006421c81228fb30d1427886210fc6042a202c90f126224ac7b988d888073a9c6218e0287fb083c69443678422084c68d424b921a3dd4492414188060ff40a080c11c7e2472121c8e3121a0b5447941419936101420183fd0486092c0a081dd11c62434492891f11ae0c7c7c541418182175c06185c7017e090c1b386dd08060ff48ea834302821f628eac201245a475466a414184023f7c2b381fb03f2003c0a081950fbe31748378cd4a383044c21c8035032a015c03f80189e7b248422a89248def4a3437b4c9b9936100c48e4ebf92623dd44874e3f8fb606d41d2839f019248cc4cd4c9b86ce100c1fe80c10bae1b7417587d98c963ed435a861b263e2a4466a436781820ff42018405048602fc2eb85c70bb2030c1b38c9b18261f6c0da87d92412266c7de839f254d1f663ec904e99370d141008c9b1c7e3afc609807f05fe07ec54884e7123a0d8466a4ebf868a043c313819505fe108a71fc34503f2241c2b391c099373ea460943678186175c060840508060d9c64d90871c7d326e64d80c89c7f1e9471f4c9b923a33bc64d4e3fa09e06d264dcc9b074e38fa1b3c24b080a100c1b382ef11f64bdc8278a139e7a3a0a1b3c0c30bb2171c12585d7017e0304121840508060ff410092f514264bc41b391d525fa18a48ea83430fbe050495d4a138402284c1a1922d2591284e10092d3142613ac0fd8141032a1f7c62e92c89427080496982d3262a0bfc33181830fbe33545098ebea62b108c48e8cd5184a2ed2969c1f909d6159c9698422a5eb0ff42018243018202fc2eb85c70bb2030c10092f525e20d9c8ea92f70c524bf628590eaa5ef030c0608f84a5eb0804964922d06864bd42758b2303f60bfc00987df07194bd6032838ea3ab07e40fb84e723a90d9e27284eb06cd4bc627784e906cd4b565128a2b113e127c5128f7714014b4e0fc890709de4b460828628a593247466ac68d19aa084c69b52bb83f6139c1b052b18a2e18a2916c1f903ee13ac916489d863e0cac196889ca53f280493f8a24a537188482b527d831a38e2917c035259d0d9e9178366a4f3110c21152718ad613c2918c07f03f919ae33586672705489e280858ea44726fc7bd46398d9218e28f7c6cb0d8229928f5ca950c0934f607a922298db31b49388d3ca3ab003c1b350eb8686108c26290ea9dab15ac9874ec99d923b528e8c0d51a19472654a90e0a3830b042115193811e0e4a8c1ca99083d45ae0478390a2d3005c0585163952a18142728628a29701440e95149a32609fa894c621084534de69b92bb074e49f2838c4ed083d3afe827890d125241c44924cdd99ba3afc1d38ed48fab215c3ea8902a24f0b8482b50f39fa6076269bcd371a760e8463441099ed2) (ReplayFast.packedGroup 6 0x6940938101167a10229ffc957028210240ee8125036646d430d86191f522cf400680151d861b747da8a751dd60c149f9c0f90bf21f5259ed02323f5255e0a093fd1f2e04947d492fb1dca3e64079917312ae06d446688d1105622f446488bb03420b5c59e4957824a03cc7cb93fd1f523e648b98ee50366255c5af824d11f6086c5098cad1d02374c7098e8309ea0084288803f05354e9666488c2a5f74bec9aac67711893ade9d28eb6a5f74b0c126822325f647f49fd52fba5f6092646688d11182212c12488bca5f741a41b34eb7919a234446088bd1d6e230a961c1af26a919b6961824a8b1b04147de92fb03b106ce33685d70b1a1404a00899d00ca4bcc7cb91ab036519b6462866d0ced1f6e0da8f3d036a1f6c1cf899a927f24c422a892c8cdb3ea49fe9403035a4ffca0493f50bae16349f8818b00ca04947cb8f6301fe267449f83f12346020c7df866d1a7a09fc182493f8bae5024203493b927e21649f9893aa8134ff42c685390a7a1cfc12682272809501e7cd8c27198637a470f8c9b1d2550167d1938d2611500e2eb858d28031cfc12b493d88c2115c49e53ff8bae04147c38f6304ad4ff60c0818f024d0db646688bd119220ac461836d118d473e07988fa8b1b175c2c682571ec6040c2a4852907ee24cc8348931121e473c495458d835e175c7c3858d27f745cc9fcc40311894fde8b984029f2f05fc7cb53a588060d9c9d292be91cf239c4e6845d11d13c360928fa91dca0694079812713a23c342be53f58a3245aa9f9c6cf1f254fc6281920aa1874c6c81190c2a7df07d411b458d84c614041ac858ca57316bc79080af25714c064669301119d4fb66e98ab71cd94fae4df84f0a35746ac6d28236a7d316bc9f44d0b995a3a0473683a71c263a046918d0b1cd94fa60578236a7cf420c27853a98446255c126880903f24ea40fb50c3a1860ef28fdc3bd07ea0e4a0f9c1f323f5255e11189569f8f108c5918628836706cc128410b82163f1a743c4f709f63a1a9f2d3831f47158c2b384c687fb2df48a8436786ce3e8c1fe8dd8a7c708246d953e181aa0a0a2aac257049a02fc11b43679f460d9c2aa53df8352095a9eec5072726181291ec22724794c064259301118d4c26321863d261106ce0d9824c8bc3178433e89c0a77b410c7998ef308961134291857c994f0e941cb8ca6a61314c454a89c0a4db0d041a3824c821b06ec0e991ed03aa043497d51e98dc247a28fac5190a8947a636e8256a313035414051018bae095a7d1cd1b1b96084c7324c27a3d224ca531d1f51f36330a4ffc315065e27fa4fbc9f70605287620083ff04ad27de18281f1184d27ae9428353142e298a4e9d26d142126b64d6831113a52296185832313ed226e44d89eb063a2872127c8a514120cbc449424d849a05041274e558ba2275c98482549b4f0a447234da1a3464f6a6cfcf270431364672a8da7052237fa219c227043110966d08d91086610926c9c645152a4ef2215cd931b3e10ac6d34cdf99be3a3275ac8611eba2adc8c4442d885a3ad23a0c8010e8135361078d4c99df4a247554c51a2022522452c3230642229250ccfa3072124a6494832910a9279e4f383171431100e2018cef18a147ee053935099df08548fd467799de19da9edc4eb1fae4d429ecc8af136a21e419489cea77b19bc7ef51efa77a14748f753bb8b064eea457c8af14220cbc44a48af864222ba9ebcd6d1bcd4f566aa84351bb5226e92c889aa7a733a40e04fa39f462c8a9e8c6810cf644a280fc14309153346272901e81ab035466845a18b42149a6fac6b50d4e192a6f5cdeb1be942de36f86d90c051ca636f87289e1b13942768f0c95f339dc57c508d89f242340de4f45a16e13bc7a253cf8902494a9e6cee90bca3dce06c80d51ee609f2960c9cd2582238a158c2b112394f2e2b083daa6ef1b449ad4bc78a0e17c45e391ee8db71b6c9bb5009a4422a522b0c56120114f267bd86db0cf626fa9a1cf0718392e365c693229b3335b46cc8de6834f069c80d51a1a6863cae27c91a08b5b1c2c99142358b5a3cac11a53c794ea43ca9e2c85b10c14f0e198832513754f062b385631fbd275e27289d69563425c2c845bf8b7e2ac273bd3c11ce20e5c73b53c1873a0e8c7334ce9805e33a286bd3b32665245e86b8916a2df0f948b7918ea2530d1489453bfa642468a9dec5f124c14eee2c491eea77348fc1ec83d70cd23f7a6a2cd45029a369a9dbc06324cd489e25481668ab3156491353b58c4a41229d9c4eb09ce1512670c02919c133a6013802b19d14e7e013829a87bb0f748bd5361880e0fc499ad1a3264245ea1eed32107b92b662768ad8a6134c2c790840ca4733a3455b8de2a3df1b549cf4ebb8302057a714c6451c51218675d8ab71bfd217e430885ea3a31aa43558526a1af14bc48c50978a0e1a0457a858e9c9b13949844d6d9c9a0a641468d6c9c9b39341488d8a811b0a640464f31862e4d823d9c4590f652a8e0bf9334913b0ffc84b465d8cba435a439c1a51545219e439886690d322744344873863e21ca698c18f23a12fce2e08f308ddf1b343774b318d9247ba2d3c5a717e519962f28b3082db17b4698405380a605b209fc665027d42c623884e707b6005c27484209fa7070c7e94ead833248e2583c023160d2d1e1978eac94f70c9485846798d82))) (q (q (ReplayFast.packedGroup 6 0x213204ec24b013a175c051823d048e47b4490810d18de332471b89d102063b947d481270362243442a892508de24a437f923a98df175c04e80a3047a248412581c303b63ea47cb8c6f227d043604e80a3047a47b42eb8201021a3a046568e831cda39d40118ebd1ba646040de410d8bae0274051823d23da2be4490810d0496070c0ed8fa91f2e4a9c637c1b11826452a490c6dd1d863ed453a9314849702742eb80a3077a08f48f6409d8bae028c123809d0dba37d47da864b0c36248412583ff07f22a4448e8cc90dba175c325861b17c3115c496424b8bae1b74325861b024a429c7d48ec30c323ed453a8df50b66028c100893f18de092c6478cc919ba2a441f2839122d6122c0068015034a12bc95d80f91d9a0a145f0424b8496090c2fc80f317a931be2eb86dd1f6a04947d4864b0c3618646fa80a304020e541de91fb011e069440f8285271a43244c6cd092471248604e86dd0bae192c30d86191bea028c12385b31a1631bc7d4892112830ffc48e4921927a0ef48fd808f034a329a04ec0a3048e175c2d9809d07fe248486c8fa91f2e06c41fc8c13024e38dc62e8939999211944a049219a1631bc49390d908b2248204ec0a3048e175c662898d013a236c7f893af1262243c42b8271200e240a46dc24720d102760518247131a4ff47cb8fa9047a44fc1de83f506d645cc3ef91fd032e4afc94684631232236c04e8938998b028c12385d70b66342c7d48f9727fa45cc7cc8ca79262243c56a885698df31bc73883a9194931be1d183a51961306e498890f10ae24bc249881897af13f45eb81c096bf2a5498e493d927a3cf24dcc9b908c6107259ec1ed09e1298e653933b1949286e60d8e8c93a3243447182db124d26360928ee5239d226e73692831ba5154e72d92831b95107692c889a8147028c46241f5906e262c436898d12be25b40cc841c814707d405185530dbe1ce42e8825724861a1c2c841f594364c7c5318553024a37d405181b10dbe1ca47d48fb513a2049c080864b0c32286c30d916b1f2e3b0c66a8b3d049a08dc0fa824306cd07d669e81f52719298e50d91551436154c05185d727e23e5c7d481b11826049c08092f327fa43649fa87e90e7e095c059873f098e178433e9387184e298ca034b3d8e72028a50dc0a30e7228724a2cfd318dd111e2238c828aa7028c0d889450aa616444a5c6d90d0e135a2a9c0a30e72251412b8f9703623ea49fe8195143a43641fd8c5d0aa6304c09283671c6e421c66a494581461ce450e8125210e028c2e88fa927fa06c47cb81950e72287486c83f918ba154c609836719aa38da2a9c0a3143a2dca1b6cd6719ce08346c640a386da09342a98f63020601940a0894501464ff47cb86810cf6141c87991aa8b7f04144bd85bf0d6243ec71a49458146154c0a085908aa70db42a9825692771884463c1cf10391bee01a8a6e8aa71744051436d81464b0c0d9c1af06b21642051c553014606940938101024a03c47cb93fd1f523e64772836d03664a5c37d8ec31f6a3c3477590a7060a09342aa93ef21fa059425688b50c3239ea38fc8c1117a22ec12d88be8df7154c09280a301e63e5c9fe8fa91f323b948b988fb080648022a9c0a30352049407984558e7e180a051c1b301463b0c37d871f024a267477580651f6a0db49fe8fa9060a11542aa93c70daa226433b88cd1096230482f88d288ab3ea409281b301461bec4ce8eeb1f6a0c147b18105214e3efc24584550daa12bc34444558df606cc051871f1f523ed40928f63020a429c4ce8eeb060a3efc245836d01c2226422a88cd1096232c50d8f9288ab1bec38f8fa9024a06cc051899d1dd63ed418288991ec604148538fbf09160db42018455128e217448a894b128a066c250855288ab3d8c082812501c2115449d471f8e7e028a37dc0a306da50021b2c3a9198909268b1842281470db40d993fd024a3ea437d82490e3e095c90a8f63035a155408180a31de613941fb92331d6e0d949d2471f8df60db40d98fa9035e3df41ac869f060e1c7c9198eb711a2212c46188d3117e18ec18e8ea48e3f1bec7d481af1efa1a7c18383591f0e092409280e107ee370441588cd1096234c45f81a1093e4d946ca42498df60db438f82571ec6040c33b82488e3f0db409280e11f5206bc7b88f871efa0d6435f869f060e370446688d1119e231c42588bd11a622fc25c8599033a184424f871f1b291f6e71f83bc8df70db437d82571ec6040c08293f704911bee0ee812501c23ea40d78f711efa0d6434f87db119a212c469819d093e1bec45f89579dd60c123edcf8727ed0db63ed81a5024e040409280f1252e3e5c9fe8fa91f323b941b685a303662d7c0b2824d12ae3ed436e91b5278e3bac85389f70c3208dc9f790fd1cf612b23edc36d0b4606cc0928fa90fb64bec7da86dd167a29d4775830920461cfc33b884b1182230c45f830f24913ade89f81b48fb70db40d98f97024a3ea43ed92c3049a088c75b8af31dd646d430d86191f6a07742d183051f7e0fc41c8800d002a4fca75bc7db258609341118eb723fa413c9fc50c3984a0fc23edc3f506db05040d993fd12ae3b0c7da86dd236a29d430d93ff167a0db454887da967b06cc8da861b0c323b0c7cb812521862cf411b800d002609340d79296a7ff255c0d991b50c361864092814127fe) (ReplayFast.packedGroup 6 0x48ae1de83f3072547ee0d883f30fb71f6c09351efa29e49ba7f6cfed024a01ac93751d181aa09ea8e2d1c5089545a682380c2a05740ac8b451cf9e4209528c5c049267d3b4e7698410a2d306c4090505f83621e927e0c3ab1f79292e24b8a4a9f5b08bc0e94f658d963b8402b4ed387563d9274cce9923163a3275bd1d109e10bd617a83f09d670d0c13d4e3580960ec462645e98a4217a2685cddb1c8e0a446bf4cd7860a1aac9b04ccf999e0ea41d28eb2999f333c66b8399198d2ab6987906a93ff4e2c13e48b78cf61a04556488f9a16006218bc9ff116e0c5c44746cba0be058231ac6cb0c6907360e682ee9c53207c537916901f1278654c89e09b9305947e093a699bf134c57a858a83bf0bcc0ef4c75804600b463a4c7d93ae38a45d44b318cf61a042fa91ce935326a44d9830f10ed2c86185885094cf061c0bf815e94bf01f48d345b98a5e16e2448c2b905760bf49068194818f297c06388911b91297e4488ed3018d27969ec92491d6d02360468c7c91d7239c47546c596621b143678a66815b02a40564895936a225418a89e4910b0c2c442494b884a337a446c255045616569b382ee8187030c2ca888d0b5a1914323894b0d0e297c2d8c5b10815297e97f93bb137346ac48e488d8b2a030c31f86450c8e252c16985ad077a141c2c186870cf617c48f78e35241a0d040c0816509ae329a2cac2eb0185107695b91bc818748e42838f490186180c30285832486141c06186050bc6177c301858316420e542a4894b082208ec12282ef27a24a2c225830399924e44232845714bd030e59083950a9248e42838f491296085c1538167018649240db83030b2a2262061c2a71642252c16982e7072a15248d592492472059c2838217018617fc374922d1f5a165c20e89b924562232061c3950a9246ac91c85070b0619ec2fa868123f6498406180bf00c62c8c4bd8cc919061092590d2390a0e3d2459086030c0a160c9199243836e490a919c5071642181456c86030b06252c9198341048a08e47b6841125160ef2919c5070c0a178c3018f4905a60bbc9198f332429490e2ef850705de4f4408182d1045609541fd9220a467177c28382ef27a2040c168822b04aa0fdc9104b21a4662c8291cc6871751165610b86870cf617d4340926124863f4c2ca5233975247f63438fe496430a9c16991fd05ce2ea42a485070b0647ec061806327a22c8490ad2a7253d47f68fe8ba89d6b109475a51fd854e252c33d85f50d02498489589bf16460ef2590c5070d0e17d434091fb276e101c0b3926104762c847c5c3851f1547ee10b867b0bea1a048c191cf9fa649828d5c003018a0e941d18a9c998b2d8c66246b79f0e113a2f5c2d30d6d064e2f5819325fa11d455f519596ee048209fc13f04f54546230887a96ef05740ad819493f72fec5bb8f3293c33f74239927913f527664f0831d13b116568a8840a810b02142ca5183a19209528c0c21b053545662f690e885fb065417e9188a2ab19848ac4d4b829a352a181c30306021a7c0bd84d6a2a30fec8a0d3e904a93af65c8825493f72a647e749e790ae128449b49ad9d7a095231cc9ad13ce0c8c18589fa8b7316e431c500fa01e408289ec1a5200d43f66148f3305dd41e6082844f136f1a8483c49ad935a26da5cbc13b090905b65cb816ca1f7095475e840ca1934fa420650798d521ac44bd505fa58e059281bceef04fe03fc0904b7796ee497a803c1671f8231627e5c6091a6204825bbd1b7104105b60ea914b02da3f4a475c8eb11d220b446a859b1f95252e5bb811d12962ddc08e8ba305d62ea25d1c507216e135c8ca868717453e4e1a0863f036e2bd46174dc7a4be371c4104b7781822dda7c3c6a90d621ad44bd4c178aba305a7b9cf7304fd2dde5bb839508212dde5bb8f638182104275ed3e91de63c825bbc3b101822ddc12a811500d604740338347081a3d8c7904b7782360b9c5bb4c03980645425bbc355068203041d8820105da0454035806702d6103475e8f63269e44f4283860516ee19ec2f188e709064f127b1c55d07d2497275ec2011752162489e86051e92178c2128ebc9e7b2c8c2784f0d9bca35540a78cf29d7b30d474692831bc53ade5ea92d49c7f09c496486a906052c860ea8fd30cc62c826a4c4e509d613b462c929a9643070c0ed81d503a6452c7e98013002a35224b8c28705262c82125c68d04960a4c4b842cf8ace0bec1678ac09beb153c5eb4dc1a626122a6b5cee7024d16762ce86cb1ad5064e0c3819325f93656422808b115934f60d090788937126c8a08a50967b2744462409d8ba20272204c14108112af612685c7046d1af635e8b3d15790b6e46088d105b622ea69dc3cd095d34e60478195030602a400c4d27811e065403d80189a173bd402b46218c42207266ec95f132620dc4c587b312e928a6500883f145228843d989bc99ab0d0c8c1905c990b31bc5d648f1941e23c44da4b6780f62d9a55ec6bd27cd0e2e1c5838d09d62af2531cd3914c631c41d18c6894c70e941d48d3a8dff1bfc64293069253298c65689291cd933161f4819498df2c941468b88895b4c8425649d190ae022c41949c38aa22f5a494c39b1ce9248612789c28dff39c46938ca48b0b01f40ca410d91760434476446f9eda19ec5918584866343a48db90368497274c470410d8662)) (q (ReplayFast.packedGroup 6 0x1fac8c642f9994e207c08981ad047631440a080c3017e091421c819504321e044ce85ef123a0c0c1c891ed09d6443417c93a68f030bbc3c0891313c91e0640f82d30f020e4427593a7028a306a3c0c93d0f01329e0d68c510282030c05987a5024200dc0808103048a0bbc65383fb071a4e1403886471d7224746eac08d2491329e12289a985a6329a442c9a910d721ac19088849b730a143d281211f5e03fc5579337095e3ad2628c3f708020504061823b048a3142489cc290daa19744894c5185a6101610c81dd080917be79985ef25ed244e2fb93c10b7d24460898dd4910319dc285860306d23f3444046f7921e236449586f7126123fe68492688633392c18c44cb922223fc265891282ef24d4499892d02ee24aa48bc07f241a159c6dc48cf80ee4c0a465cc51122d217e42f8854919305048b448b9a74e0862425c84b119e233445c849d23ad22fe46088cd119222fc46581a30995379633d86811f8d32fe02a801886333a5c7548cbf1bc90c4e18c831324f2212a713d24124150f8e46c891d125623d41f1892c9c0f0854644408181020f62493c8e3124e2494800885480c7050481380630aa91aee27286ba9be312dc88a4dd5806e49ba06ac07f01aa0be48494da7828a468a6aec14127b9336603f82f9218e46225f4c00317d23e9c1e08b2895df179406c499b979249ba4b9c2e3112720743508f7c90d74944449486985f247420dac86903690c7e18f886b064225ca469c8d311751dee169877a92b3369c6ed487591860cac42a431f863e0cac44941b590ea2562064c99b036a0e5c0644a179ada35749eb496395de04324adc479273524e649c891c9293322c1d48df0928f24d47fc8ebe8f03332494f477b8f0221a443a877a9237410c11b93e9248924667908406811b47740468a6290cf219c60b48658c5e206a3bdc2d310ca258c4ae881908ce256c17689cc8cdb19242a4405b9c4e336402d8dfe89a314bc3bd409589a219b496292bd24fe244448c89170129134633684d11236285c70344d18cda246c95e91c7122e134448c491b9292217448a89470a5e246a628d27f18a12fd610a8cfc91a323444648bf5240118ee468863b11853646284926a9a6340dc9108d3097eb117446648f7860a2fd475b426d84da3752268c4d1012a1f3447b8801269135662e38c849a1b4a2c42549d39ed60aec99048a5914a274a084cfbd021121d69e188748f0321a43c04c859d66343263ecff504a12f1e57a8f3c94d305a453482ed23c92e36173825695df4a2c196886294d329a40b491e494d305a42e88b8d14d21a1c0db82e305ce05a428385d104a22f1c9c98aee978f141c35d4aef95de3f6c8644b8d8ba22cc60b4859091a722fc46988bd02e22342534c341279229a2189c32b0626214249dd0491a924482475c0672709239e24f8848911b18bc5b44537884e3562174c5370a4a0ef2117cfaf21f108ae1178fd482d308ac446824706ae030c17490230a1208e41a08369175200cc343858302ce06dc1738ba90d0e3d242b6860502d2178c7b691c511ce216c7d78f2e91cf23ac8b98d9085d30d04174863f1f2616b457a8bc70819223611588e70ba2141c10b80c304aa2ea48f383690b0619ec3408033209a22345989275046d223612a83471e9205a4446842291cf08ac2e8863f0c8a09547d683470bf231f2300c17f031a2ffc091422b8ba21f64300822b042e2ea48188b3123fa460a3ecc50923ce0da403581248c031804794873f04aa0d1c11582170a0e17e499189d724ce453c2ad90fb098e3fb48fd8bff27b51806794873f04aa08ac13a893b102e187489382a51ca9173e2c18f6e8b871b7c325458187760492115c22b048e1cfc8188b8c8457141c11585cf047a161c2c085c307fe3ca43008cd121c247243ec9263018a23ec64288e68457141c10b9035171a47f411586049cab04941d88e549e5316042e58f28a06b141c2d685830d024bb47d6422b8d0209541a38a950456460a7d6c5ad04aa160c33d9034810b02142264e4b9b1237941488e4a8dd73cbc37549f3863a27ca7c5cdd5250639ba637c2891cb50cc6793833092e325c46374cf7876245ba4f6c21319ed25ae4f6896a8d8b01347d645ab8b563e2a264c4c90d892d0e36f8b428db70d0436d42338ac608ca8e0c11b2381458e35091629dab1ac476a509d80fe4dba688c341213933ee30f8fdc954b344467d8aa4810b06140c68084a387464c0a9815119c932fe8e18cbea4f749ec644528b865e0cac4695279862a22fa441d0a902c9219e19588670626220a432c96710ca127c4b147818f0249e443a49ed863e0c4c19689eca4f34f0c3c051939ade39840a78d1a90df21bc195832112ed21be437831f112d4566068860922b209ea83ed12b202d343e813825692cb25946875067a0ce41f24b2c20f27c51126224819492c31034790825091bf0b3c21147fb92b6259443287fb12c10c6642688bb0632237a80bcfaf077a1e948c94e3192b6258c56a886481b309fc13e80d91f85305e43389a71c62256a119c233202d161660b85850dd5498607580f118b2497485180a70abe405a92ecc590c12040c56f4d119a222a924e7c06702d50c464e789b5062226aa92cc06b00ce00627c3c6a11f0d490e1d783f09277160c2c4893b24c139f673e8e7f084e39ba919c5af0819) (q (ReplayFast.packedGroup 6 0x62c2a4823b04da0fec3f48e2704ff270433e84c684db016c0d681251f2e29bc11d800f024e03fc031814100e2062c081827f1f0a320c7d493f5028215249d9818b080e09b42808c5721ae4bb41f8867f0dd509b60a093b30432335c0ff407180c6016c038826d07f606b47c2812718ba049407a806501fe050411d84cb042e49bc8de855d17b24c8a265c12501ea0d8c49c87e91f6a17e41528aaf096a086499a901e84db016c0318125210e016c0388063035a049c7c2893d024a03d4122929704da085c4cd830399922472136c21903d64aa4684924880e306b402d81251f2e049c537824500361bec0318f85028202cc03883fb18ba2e8c1008eb904323c9c181891c80e306b402d81251f2e049c537801b0df6018c1008f851f5202cc49e891d14c649246648c8f22d62f242768c83266e216c2578ecd1cfe3904149927280c7016c20083f700c6049426580f5035a049c0a0823b00e214e429e929704da085c5f985cf23dd09b610c81ef271901c60d6823b024a03d412282851f2e049c0818f851f5205040598ad9252e320c958807104da085c1348bf30cfe1074937426d84323c9c99b885b095e41a413644cb828208ec2aa85390a7a132c5f99308899708647d1864320124e0a031c3f70802016c7cb81ad04023e147d481250166132c28287d9075640a427485fb1906018c6cf93368a0b132c1228065035a049c0818f8502821f6c1de8fb709ca13ac276823b0d6e17e4991893f0a091ade8b985051bca162a282c21903ba1bda265c3951f2e06b4093820102063e147d481250df629bc3ed83bd001e091427584ed0a420f64641933710b612bc7c588fb02ef22d44b4405b80b61364060805b263e016c0d684cb05ce05dc05f86fa82ef132c17682e305ce0fdc0bb805b035a05040908faf047e0d5c69888c51aba2202265c40113510c66285864527823d1a0bbc24500b606b418c8185175e05dc18c8faf030e0b8402d81ad0756479c81484e5047607548e08218863305dc175805b035a02fc3ef819501fe0c6498f805a86330804059840107ee0eac2858aaf06d2003c03193371e4e469c10c406390b612bc031417780b606b40bb81870df63eba0bbc05b263e06b402d80bf18260bbc3158195020208ec0e980ff0fbe1bec100840107ee0eac0bb90371ed247442f88df1096e1a149ec875a82ef0b4c0a080b30a162abc322900906d223dc00793b9266e216c2578319120a4af440c84ca812b0e5498f4063a2e63b1202dc0c10282018c2f78063035a02fc04a82e705da0d5c02d83fb036e24740bb81050f4a311c3ef868d103e0e3c4f084e509d61ada02dc095047e0bb405f806300b614145319249227e0504647820f0c76212a282c2ed05c60b9c0d685050226065409589270a3b21d447145058f4a048447192a701fe19948ff4095817e018c02d81ad049a02541fd8505022610e40ca851d133a0bac3f480f9001e247492481b517b217c433e8147206e2044839451d835a044c0ca8439123a298c9248bb50a391a3688d80db15b505de0a081768a3b03e4177881f036a003c5ec86d9028e198c63f8fbd0d1a332410792128a0b02541fd805b00c60b4c0d6814101661e94090803718ba4e14038851d262e2474531868d249214146ea820f09fa1fea28ec1ad0f4a018c04a83fb0242317402d891d14c61a346649213041e492204ac0bf00c6016c16981ad012a044c0ca87eb05d6207c48e924914c61dec28e86d510ce4b64614861b189a4f3a433c86f10ce083c3318deb12232c8c1c8486f9c62118443747eb80b6018c3f548ff862649223f5c2d3123a298c924913f0a391e061d283a319211476647820f2401025616981ad0f4a04847d78103012a4c5c48e92490ef617c481b8fcd182e25bc23091fe812b050404a42f9874a394a04ad1730129023642f80e72581018e02d81ad028210041fb808d0a520ebc2ac82f905ce02fc031811301ea03b40ca93010cee4d1c03f924c80c70b9c0a082eb04c62b6416981ad0f4a04847d78c831e5a00dc9c2806301064cdc60d406381fe0b9c126891100c62e441ea84b721bd0be60a0805b011a02fc17c82ed0aa90be60a081ad05f2044c5378439032a003c28e923d0aaa14f429c909d0c91155656c90b88a3b05042ac935485f30484081864705dd02361fb840100b60b4c0d68141077a0be417082e71de60a9c1de87a50242405c01b80ff02021474046801885f30fdc02d81ad05f202fc537800f0aaa0bb46ae823f05da42f49aa4555903e0ef40a085550b2239341c990fd0886425a2aac1ad14de003c0898195103e0ef40a09355268e336491e855505de3f7c9e08df88aab2fec886839285f306b402d83f7077a100416981410f4a048480b900d01fe040428e80370032023417686ba811b155412681f1127e23fa02dc0c105f20a9c0a080c305f2314405f92e7035a08ec17082eb04021e94090803704323bd4041807100b60fec62e893880b706b47d7914b0f4a3ae40598db9249202348b584ed19064cdc257885b209e016a17cc14118a20be42f7c6470a910be612282f907f605040618ca7103e044c0d6823b18a208040598219017e29bc0ca801b0f0226742f7838d12710c0e531830324911e067938eb905de1b7c48e8a6324920c0c6268dab122d0c0e66491f7199e153c8cf870f27b2) (ReplayFast.packedGroup 6 0x2cae27c875923e52ac627c83a114c7010435b49e584324d7a4e7c47123451c2603a8efd0e121f9c7858093063a0eb2470c9cf065e0ca447049cf909a0c8c42949b992f624424d4c2ef159e20864108bfa933b0f941de499b8cbe41924b7c09d04a924e626090468cff3eec9234589a046142c1b48033045d14162f281a7854a4972077c50301dd06260d2806b139d03de000841081df175c0d390ed0bae14140008f3f0432069c0c485890352095411281e7243a150c131855512de03dc0778ee726e116262eb8f3f127114162eb81a70a9213060008168834f175c0d3800102d2482c79f8588834f1cfc00085d71e7e086412a81e9044e4bb429885390bae13020c4c1670bae06242c18c2e831319fc0c48219133646cc0d38fa30a09266e33f8647043219fc0c485d7221606a412a81e9044e3dbc29c84108cff059c0c4895314ce489c26c85d72216150c7f9921d0a2e146433f821921da468c01b83f100ae42a48d9840c8313062475d49798d0619f42fc89bf0a8525be341867d152a4faa49cc555054e059c341867d2445249e01f86b69233246c7904913897a12ec51e490b804e457c36548d1831a430a465c0ad1166418a442ccf91109232600091e4917f174445cc00104a122ce358903f07e1103e9f4840e912322447b9488582ce01b443648818d0e4bd229bc881086a14da440cded0852355a2e0c6d70a0619ec2bf85c11eda4faa43acf69222a436a437c3b10821170e2e185fb25d9102626b86e30815101e204840690cf000412b484b89a22012408c55d223108ee72b828d1d4906b653192490476083c10481ad075236fa3fdc55103c51fae2638b5e8fb700a486890848fb333a4670477b8a062caa2c4c5490b12151428b86d527391d6e10080a28dff3bb473e46f98eee2c2237bc42305762bf2375c41f1f9e035c09146cb804e06f235bc02122e91a5e77a81fd03f6029c56f45ef96fa300a037c011002a01ba2e7c0450161158e1c28450848b0e94122453d8ba21042260d10b08210e062e88b8d0ba2092e0b49168848b0e5c66941d5857e075211fd1e714d108ee9248a63041e323a0e6cc63035b49ec1078c98817f1744061408380a23e9203fcc27118901b603690ff1a8901b66c38d2f029e3a8a032c6971695016e9b68978800303040a081ad00ca063c03680830002421c4dc400180da01949368201028206b40c7808300b6052405983952046000c37c826100021372036c065031243e402d4069a0da048a032c0c1039a028c0a0807f00da15244ce81ad031602fc02d80691ee60494032906d0dea3e146419131024e3b9c11d8243043208fc88589c0848715249d985011f8a435c976867e847f101c8bd93610d564bfc8cb41cd828201fc2f7806d80fe016c0d6814100da0fdc2818083030a040403481cd2762028c11d85550a7218f4321930909822fcc0f78218839b016c0bbc11312a5052e49f8ebe80ff030403f409f839a093203fc3810296421c02d814b01e60e040d6809f017e01fc03281271f0a0e4461280a182ee1aea03fc38100b603c407580f3035a044c29e8adf032a478c09b813b197e44b4050823f05da30a403f891b049908fe02d8adf035a065405081370702180c121823f120e35749aa4243849a43f42ca891b23a6427a04fc05b029603cc1c081ad013e158c7728fa91f0a3bac05182450b9e3ed4182824322162474924824b15f1090e49e8cc904864a7a2e7cee50c0623ec88586ff2429158e02d80eb01e203cc0d68141022614f456f8195026e04ec3658f650142158c3f482ed0c8a18fc12693cb1231158e35d8563047e07322b1c24d05c60752050c1410186086428284e709de4f04302409f80b6061c04f80a1276112b687384ac8a7b444c5bb44cb91964a7a1c0c4cb00b606b41fb814b01e60e0481187db077a1394276852100e10e0602d814b01d603c42658401035a0bb40898381075640a48f3935d09ce444c56f81950276141491885628703052c08984cb05da016c20081ad02820ef405f8adf032a2ddc09d86cb070214f42e7863f1561173e03f85638cee22fa29ec1410476030c322863f0a0a08642b189168997016c29e80f3080206b42658f850b9e40a477280a3048a23ec8b986ec8b9f016c29e80f307ee06b426586bb0fb514f6265805b035a3f8a265c14b2046132a282c23b1171132e02d814b01d603c40898401035a0ef426580bf15be06545bb81370d9632fc1c08505047e23144838e2e8a0b016c0898adf01e60b4c0a082ef049a23449fb91d30b224e4c930907a8997016c075811301e60504061823b23da02fc1228adf16ee180c8f1909f0b29052e0a5805a880b03fc485426591660992136c2c9276a415a03fc07f278207f2031c4fd2526485a02dc06324da016a031c0c100c6016c0c781ad0282020e0938bb50c8e1aec7bd40638182016c0c781ad024e44ac03188c9210e063c5da808280c7018c0d6805b031e049c0a0840107ee0eac06182d3068e0d04202406380b644ac031908700b6018c4dc4083a3560d0c1a0888517d21372031c05b2256408c1de405b8182016c03180a280e322d43034063835a016c7c28fa900c601c49fa826d01060fec0d6823b024e040c7c283e317c22472041c12501ea05047cb81ad252e1524203905b07e2020c10c85f921ad09b6031814100e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c06241db80ea2c940ed8b8912e20bcc0ef855703c62ee4270826b081607141ef83e5176e0e643aa42619a4a0984001834317ca2e0c5a48203005e06f43958751055a34940019153187e0efc1a28eea855b0a4c5c182d303b62e9c61682ad05e613841354343800613740ed85110052176a1a0c347068225ba002d26d1a4a11b40028a9d000608045a4875f01890016236820100060d0c1a3834109ba08648bd8595013a19043538255184602cc0028a7715062a4c4b889ec8b2b000c2368347068608648bd8201226e1f6c2ca46a789ee1a9c1d38b4525061e2c5948aeb16721c3c03b8b708d4f29dc5418a710d4e2a4a2cacb5903b6070c35a83410b2a00041428f3f0b66314c53b8aa11bea2a4a3edc00316b2076c288862b16d20312320c1db14fe2a82236c2011a4a000c0ed8343068e098426e8029043245ec23687db018244dc79f80c50b6619041d1835f1b6e1e1c5a68b390fce2aaa320cb4918b619046b68bd68fb7000c692820104c213741a38343043245ec23687db16922f9461886a716251f6e00184dd005208040ed8511018a0e8c446928316491a9e0a6890a88db00a40ed811b08da2f143538c5a88db046c01481db08da2f945d686a78a22176e44680c488db0d0c611811b12e200a40ed80c50bb61444236888d1711176e06286a70d6a192c4b881db06860d145358b4918622f0c5d390411806242c156867108ca2762236c1db0a2200a46988b3900ee153c693835f1e861f6c3c1831d1e32138c23693030bb62cec2358fdc9a63300c693c3a3018934961a38341000244ba681c67d0d063f4a085c51b021533f64df864a99f3179459f46db8db6342267bd3bf1f7d133622e84cc98a70e9c629415199ee05440a78d3299ef352c75444c98992133a586c13508fe2c347714ce381820e549408e9899c315748d44a69800229a266cc0c11e7633da1b6c56d06da082c10a8ce2857b0af48a54cd798c2381c64942d1a07e0b42110c59b0441334e100824c999f0d1431386b298b3143c1ce853295eb13c47c18af50d110da68588369001e00447a2433181a23c0462c8331015a069a65fd31f0a16178c5578f071f8211cc879835709a61a0c99286450dd12e8e2698683096d2d2e2e384108bdb1ac42f6406389fa018a555c4fb1ea925ce0118ba2923302bc48c40838d6a020a357c1af12e50bf635782fc859f1a7c167444782fa111a4ffc0c1169523461d889fe809b013455546238d6223422b1c6230ac51f661ad87d8994f02a4970422b809a08aa4f5cfab13d504f61a1813c9933142c8f545ed8d6a458a17ec5ed05f911be36b846e859f1aac1674447831a111a215c425085522962819404905700044154311914a0c42648ccf12506347234ec33d0d82184434e4c8396ce07ea631c1a51105317639c825298a3141c9354c4da386464c692814d1af12c1e260891c8b23030c2c84a11800214f2506ccfd1b7e0824680444f889e1134290838e8da3283436886c714a9283650686c314212af677882188ad73ed4761856a93ff0f948c74005874e13dc00249bb8b2210448858ec6936303040b4406380ee485c71d854f0426242c24c8062934f1e7c39a91cc800b3e440028b06933701247a7496b910e09324b3d3110f3d14262849156827f3da44ff905d027d246e02091652271114e908913307e21aa422948f7848e230a3dfc3850f7d03a672780e8916f410c9f492b3123521c639c84108b5316a44cd466ba13e4a3c298465780020952320ca6b18b51706847823903fd099e55e82568263195c13381308a77141c2e088b68a6f0004205415fa462057a279c00126310c9e0d2831b9fde069487c90f524b23eba186c96b063626ec4b3830d13610c6e338887106360c9c4d343e38a6e3d7218cc31925490f761768866863303ac078866b05da044c56f80a7049a14ec3358113068603c400081a501d604e46268d2725b20b9456f80a7229602b4176811b01e60524100864121ce0c141ee86a90d56199c29388f715ce0c6427983bd04aa16cc1f1891d23ee34dc8ee8ccf004e3d5403b91448c830b94775453b8cd6044c56f80f101d6029c17683430002190412a853b1015313633582e501e6255a37ac757252d19ae37a866a984f00047cb807b0b9d255e09c915906011bd607880eb02720d0c0d2800115e63b946098051014e02b47ea904b1f6a43a2335c73f01e203ac09c81a50002255c33580ad0f2e3bd477591910dea07c4129466b8272255c775866a92af255c29d8fb48cd704e41828fb50cd6102a28ac5d71f4650141f582270a2911262248422984b4f348ff48918fc6224260bcc17042608446814c179c3e083c6824c03841e0a3455b4bf38aba3d4249ccc3b1f852256000842108363f7403787a483ab1aa43508fd303a9221e961825090f32c7c12a449782a245b219dc939018504ce19d84970265196e00088248267196c25d8132861f22541878887061621e2187c30f064226aa5f7c65f213120ee000883a936f3ed476193c687933d5c399870d0e563c64013854f00ee0f24820809308d62fba225c9b70895001e00392a297d3005c00781f117212f8e2ad84c697c302742a44bc985c23f5a5d7c3df08152e8e1d28be2971b0e9c20a405f80820e6c02f4b7d82d24ab25afc05901451d6627c911707421d625a5c3b7267d) (ReplayFast.packedGroup 6 0xc57a4ac180063cd255fc00327c1145600185148893000c22446f580061bd2335c0030cd514ee001853a9573000c6a04aa180062d9a4dcc00313712206001888092f3000c4bc444b8006112a4dbc003136d1fae00187ea8def000c37b491180062442448c00311211be600186f88487000c121424980060922434c00310d1035600180d48df7000c37d4a9d8006465213fc00304fd2a6600191d0952b000c5e3466d800619b2549c00325e91616001858491bf000c46f41938006064a548c00319bd278600189e09517000c5bb4a83800641e2540c0031c5129fe0018cc494ef000c9dd446f800611ba538c0031a710b3e00182ce888f000c2234a6f800632624a2c003128928660018a188b7f000c2df4a6b80063f1a50dc0032311229600188a493db000c9e549e580064f022b0c0030ac1277e001900893b3000c9dc49bf8006494a4bdc00312f526d6001922c91af000c46b49b3800645aa4cfc00318fd25ce0018fde92e3000c8a5495d80063db2483c0031f3122360018ba0910b000c7b740518006014243bc003169d060e0018182811f000c047483b80062c8a41cc00316350f2e00183ca902f000c57e480b80062b923f1c003120d1f7e0018ac08fb7000c56247af80062afa3bbc00315291d8e0018a908eb3000c5454757800629ba3aac0030fbd1d4600189de8e7b000c4df47278006202a381c0030fc51ad600187768d67000c3ab40478006011a353c0030d65192600186488a63000c29844c78006131a21cc0030871108e0018422832b000c0ca468f844a1102320c003212918d69ad892a8bb745dc98e45cb854a3c022cac00327c9164e0019221153114d60018b6703fd036606c8ffc84e7003c78a41e383c60b9430e85351169078e0f1900b0bca09ca2abc73f10cd14d639f855684e709cc30344b180623c02139c5030e7e0b9430e8001236a095a0f1c73f0006164c30e82e510ce4b8c36e900b04e609d440b810315e600042fc85fb1fea29d48da81250a6a078c593918b0cd212c478384251109164e30e900b2592308a2b8c1b1072a1bb46568125024e436481481011cda0e9c1cd8e81226239d22accd7520d1155e000910080cb1a3c29780648a2706640cd883a8a1317d49be434f8006069479242af83360ce4329910f09420d3c80282af0e4d140649b88f5120605c447244e182062b4a26ecf27236d0e2e1f2838a8987101c5a583f085eb45ec17a446d936a272c4e29377107105ae0d2816a86eb000c261426980061a1c281826886db000c6c98602863f44f478042f39436072e0e5839f072e32d20e5ce89074a32da02fc18f1afe017c26c8d8a80bf35540c78d7f0002017c6c6836d18f60bcc6c48ce7242e018c395831f1b061e3456581cb1b0216cc5d78bbe85e7339c0c78d7f1aaa0db463d802100be363427e8213242e1cac399872f0f1a3c6438687e7063e43946c382f31b050c7e39987031aaa0db463d8021031e35fc1d5831e83970db463d8d55031e35fc02f8d8d159636040e5875886db063c8778d7e831f017c6c68d55031e072e1098ce6831f35540e58d8b031e36041cc9282868713ec39e87ae831f0d0c63d818f00be363429291ed07622344904930d0436360c1ef8d6706da30f20e5c34318f6063c02f80491df6175c10c8340800b144c021802f09f643546db8005250612ac3c18571040e1e3439b84e30eaa0dd48d881cb21220b5c12f80fd0ec63b721a3c4fb06bd063e1a3818f1aa90d1e1ca83471b1613746c0846d00060d0c63d85191c6a22945b944dd872e361a236c05f068631ec1a38d8b000246bc9f489e486870d0c6aa43bf840e45e21a2c003133d0d0e6c383a5031f017c6c683c119cd02ce4f483e7094a101a02fc18f18f6017c0b38ce70166030459e405f831e31ec02f8d8b068a24246bf8343068f0e8c6c34345831e31ec1ca8343173635fa1a1cd5519ce02cc94182051ace157c2c9418f831e339a18fca871b01063e6aa801d00be362c18f85d11b22359c1a1818e863f017c6c58d7f074e016405985d125060c7c1028c9b1ace358c0008f1e8167017c6c582011aaa02cc63d91170e661e241a28b451afd0d1602f8d8b1aaa08040598c7b19ce009c88b83438e661c0c5438d810756411a179cacb06d236043798d848167017c6c58d5509f2339c0138201173635fc0de87330f1245746c3405f8a02172c2848d7f05e608043ec8d5509fe017c0608bdf151a43b45be873f1b02358c28682550086460202fc5091afe0bcc6aa84ff0fb2339c2e582010a0231ec0de87330e060d0c28d939916fa0ebc059805f1b010d0e63d8d7f1ac625cc6c342f38b960d0428482f301450d06060940121d909a6617826924ce2f8a18fcd5506820c7c6b143419aaa08040598ce7040a359c2e88f1e863f31ec5a2878b0e0a2e32179c0030b96030c2ac42ad80023b1a14ac31f12ba26cc1928876850f000c641426b85260a1c14a8d5084c33a3475383c11bc5078e0d28b5483031694919400383024c7c001418f89f20814365418180060edc0c78181204604820efc6110c69076e0a49362818b336c468400589ee433a001c00300b200140008340800b00142e880c324d9000e0028b6d1a4a000c130926d017e08045b68b2517862a045ba8bad157200bc8e6872b1e2e1e343a885d1018205a40ed91531776)) (q (ReplayFast.packedGroup 6 0x36c5638ad708a61ee478c8079084e2b4203cc9dd154e429c2f1912d0886466c2398acd078601e45748ab50a0e1a1c54a85cd0f6d114e2298ae301b62b1c4ee8aa715ae12fc25e84b908d2109c315862f15a22aec853912d088a046415384750c06065425283ed1471114e06d8f03158d036e56b89dd154e12fc25e839708a629b401880db0f721e348b0837115c600e422b40db93ba2a9c2298a6d02362aec08b803115ae0e5c1b584bd097211a4213862b0c5e2b4457190a70bc6034c06d850320d61d548cd8a7d0dea01ec76a445395ae0e5c011845314031e543828f60882f1774065841693cb141c4f1c5d1229d14ee2ae853b165927764ee8ac3263e43bc26c8395075629b476c8ae30e3a2b1a4eec43515ad156e2e485db2666156c2634999897e12f498247bb8e661eec2344967897e12ec5118a37072e0f9460a48f181824a02475c4bd097228fa1bbc4bf097a0dda3ffc7ff165d22361d583af18151ffe1099116868f1ffc1a3481d897e12e41fa83ff14711ffe7ad91608f63174462842438b920f545b982430fd11d9610292828e3b45843ca8705150d19b63c8879b0789187e25f84b902820ffc1fa81691331185625f84b9147115c6014834688af0eec7a74453897e12f4020839b06e10bf625f8967078d0b3635482fd0599106e1fb816888273ec483581b10dbe22343f4425f84be193c3b243d5877610421b6c06b00ce41b4742431b82760694082875514fe0fb42294253966e106a122d02d264d07e6006801311d502fe4029225171d006e00d81a5017e03cc18d4189868636ea0afc19f255d02fe00d81a506360694027800100360ffc8858b31043203ac07880bf02b603a422a825481d3029c0f38244817f069485b84d68153044c08880a2809f013c07880eb01e6000400d83ff2216408c30190b70e1625a4888831907e64bac1ea912d0e7e30a40548101022249bc0fc922b044e2292054ca8b014e094a034c189264d013e193801ba2160694000804f0152046c00d80bf00d20b9c17082eb13aa336c533815f1fae099a034c0bf015201a4253910b01d20c462e383038e160db2074c0a90036442c9a78866817f013c054811b2549006e0548311017e02a48858219003627944ea401b834a013c03482190152046c80d8115094e442c29a823d044e006c336818b0cdd006e00081a5009e01a418182190152045408d901b0a6a089c11e84a72346006c03782010622442c0a48eb906da0a141758f0705460f8c9e987330e3a1c3415880e90826351c8a68ece882710d42138da281d303a46cb430381520c4405f8069009e00040d292811e9e0114054811b20360454253910b0432468c17a830305d627549ab85348607069402780a9022a046c000806920364a047a780450eb2086425391a305ea0c0c29b823d13ca4e9a181d10b0c050bd679082f48153013c0d280a9031a011409180f11e9d07e61ea81f924dd02a60d2804f00d20c0c05492e486cb363c1ce8d9686070034009810115163a12034c311009e069400084d7036e1fa420486a10d460d94034800d0026012c0248e8522360c0c40e80f311f61bfa034c04f034a0004204836500d20644054c0f102220d3a034c1a5031a0114054806886cb013c08d816686234314027c04f0fd2442c3f986028397072c664430381e203ac05683f1034a2b245868ca7048b3bd40ca404f894e115c209891d009e0c6498f831106062dcc0e5c1cb07460912188c04f0632442c07986028397072c1cf839d1995072e1b28eae809f08bc843815b01e62474209804f0692442c0d2896913660c440e5449581e608ba209c91d2216069411780f302b6104c4b489b2882708bc84380f3221633242eb85ad045e421c179804f0826069407892971dca31b41a491f7042a03cc885800106220c644ab81eb19b9104e8438cc901e203ac0d2800102262a740568b6086074c9c08084d3094e442c9528a18809f4c7c88584a7009e0c0c2b89329024a0b4c9938103082604040d284d3092a0c6450c8647199112567d78cdb0bb626cc66444139406282450289dd0826125430a87b113c61ffc18c91e1140d15c60d2910b094e013c18180f301e2421c30f8b2714163b94500857105e623c418c83109417049c08092971f2e134c1c58a191ffe028a30fc4a70c3e2ccc505461f81d603c400081a502262a740569087009e0c0c20585d719922802181c4a708ae1ce4176822f210e282c5b98302809f013c30f87389417069408980eb01e2056c54580ad1017023c1c6461fa2164d3a22bc1a51666187a027c4a7009e115c082845115b633ec994404f894e442c0d2880b142a1b7c18c8a19009604040278a9c90172ca450590fd094e2ccc5948c47000201bc269880a966704140d29327153a03ac078815b009e02b4538844f09da3f72594ca0b05d6283c2328a008c3f041422684510c3e2252505cb2708af280422b8a0a964f129c0d281051f0a2e5407980eb01e21f6c9b980ad089e3f74276861f24312c960828b331f092c8e1f983af076241f213ac27526fe38fa551c105089a2a8c1f847a1977e01043d04b1b982e33b22aac5550b8a155436b8344962713f481e81bc95fb427c2938ac495eb44a46424aeb9ece00848bf4ae58ba2102c10b914110e3091c4384003800632fa15ec00305792b2e0018cfc958b) (ReplayFast.packedGroup 6 0x308c08784bb097a04a403e9115068e060c51741299dd6308c094800f054a179418f8fcf0c4e0ddc1b8861506ef3bac2f28c23063e38947e7431f897612f425c9115068e0f941f9837682530a942f2831e821f0e54003835b0252043a1bbcacf14b90d1e25f84bb097a3ccc52b410f98463bac1a3807d821e003c03e85050b95043e15285e51dd63f3c313810f06ee0f942284377880e0dc61ec90b70ac10d1e25f84bb222a244c51b818387ca2b3a094c395054a1794775919d066200c405981cb1e660e2a059c9c1217202cc13f40e38c8627042f0873d1cf5036e03c800700520e641a3408198560bf462a4007810202540034081800e0e5403c80db180a020460585030bae4e645ad812917ee0f143cf87990e1e1e3c1bb8bf10a3215045978515004e038a094cc050bae0e545e5812918220dc43e2873508a504a6281855d0a76453c32181290cf61cf2071cb7b16022f2a040c0db180a001c03c8c0107520e745448bf101c62cbc0138183182219b4040871b17ed02062ae83e50102297c5604183965e485c39987c30785038e0038c01073a2fc41d48a890a52036c03c81830f821f1478c873501c6114c60840e39c6a012c60283950a0e038c340867b08de16c4488842313720f94221854d17ee30245fe40e39c6a0e541c285cd01c5060e0038c0107522a241ce8bf11c6a14a41ca83f7030611bc2e6838487ef036c602807918220f0e1b88bca8307001c60083a915120e745f8852901b6060c03c438595263e343254183980a12ec25c80e30ce22f2c0a984a281c70e544eb8ba916ae2d0c07b40db800e0e5406d8c110a0e1a1c071926713ae1644600818318160ea41ce8a8917e22d5c91c8b431ec5060e343855a81c7036c2e88c1081b7001c1ca807901b60504071818315123cec1c283e7247d0e160a083951e762ec466c8bf1070a302c1ce8c00870b140c2e984c70e7a151a0c1c1830bae302a071c5b3097e2fdc1e3854f1e321f942eb8c0b09ea2f2c10a857681b7001c03c80db01c62a241ca8bc081c70e5459781831816038c17e8bf683070ea460040e392b62dfc2038c0109aa134c1cf873d03062fc206dc001000e0e5420880db000e01e407183c3070a2f2a1e1c4a51802134c1f283e708ee2fc43f5839d18150e1625f8bf7078e1e7c39a8215165e009c27e81c100160cbc55940e39802134c00384bb096a19f448992050846186c2328a4881b70e5400d841080831a1c5984007800e300403c800701b62bec02080e3070a0f0c1fb83f508ae052401284bb0972291c52684a914a22cc460884290aea2ff4005847117ed115e003804100f2036c0b380e2878718541c2c07901b6001c02080e3097e12ec1f981ab146d038e57d84bf070a0fcc07188a6870b12e407188ac8083010406d800700f22bec44f80e3829a2f2a020c0db097612e400d8a33027643e2003c0db000d002e1e287072299001e005931f076a0eac28591351db6001c5398aff0e3a2c52003c3b5075601e40718385008230845e784f9041e0a6400386b6808326643ca87050082007a1c2c3ab166a28044cc40e3876a0eac2859135153e29e454791610f2a1cd4542805d841e0a64619400b80f24c7c1da83ab0a1644d476d8385029a2a140a68bcf1332010407187950e0a0174043800a870b12fc5398aff162a2bb427c87a10116298a06dc07901b6115c2c7879107860e1459743c3897e287a1c2c61f0402036c22b84bb097a12e41f283ed17ee0f0c60885070d0e11a45198a31096e46641c28a8b088a3702234c4570d0e0fac2ad8c0b1802141c26983f9152222042d68f8d08d22a221e1c0270d2a12fc0ba816f0d2213f41e18ab30f3e1c3c39a914d168e070230fc0db08ae12fc25d84b90c3e2cbc6088213130626144bf84a507f22d723c8c07901b6115c597807901b6115c602858f0f2230443cd806317ed1e6e25f83e5123d1e4606d8457165e009c2e8861f01b6115c602879117ee0f9429b479184021c6e1e2879f0e1e1c6c5e5461f81b6115c25f84b9165e19b44c2897f07f60fe44dd458f80f2036c22b83b1111a300454484690b1e187c597866d841e2f2a30fc45707622a244469117165d163e22b8b2f08ae1cac78c83c517ee0f942c78f1716a22dec102866d0f223c2c60885070c3e30da3c8c2f118462e4c1468bca8cdb115c3958f19078a2fdc5a88b7b040a22341d88a8909f21cbc00e866d18221c245e5466d87ca141c84d861f229e46f4808867b0d02429c2f184431529163e25f89c488d312f425c8285054e2ecc597862f0f763d9a22bc3ab210d036e06d902317e10dc625d84b902a619cc25140dba046036c28183710f2a1cd42348c110cda17245fb855d229e30bc33d86810e7a3124985841d07ce25721b8c4bf097a26641b88a89007200c422b4469a046114e90b8b2e81b7408c06d84531821036e06d9023181645843368bf70ba2157428384bd229e30bc33d8681180a2f2c0a980010822102c88583e712f6228206dd023181645843c8879b078a2fdc06d80c108a630440b4881d1021114e60591610f2a1cd427a8c1f165d036e8118c0b22c21e443cd83c517ee1e5439a8a8901b61ffc60840db8a0e157440e84c10b1d01e64ee8aa700f2408c561407995ae01e42188adc80f3000456b89dd154e036c5638079072a0e949a58a6c80f3))) (q (q (ReplayFast.packedGroup 6 0x4bb41e541778002015c33d817712e629dc9ef417780ae17c42fb85f90d623eec62b800104a2092c03840ef844e48a202bc31900ae03bc97441658432099a077c0570be217dc36a80ef02ee000407881650cfa108c7dd8c7c82cb06940d486d50d1219ac63181650cbe48c4055824c82ef03bc02b85f70d521ac4976909f02ba056c07580f10dea3b440548a8a81df015c2fb8219034a03ac07880ef25da427c0f7815b0de903be02b80ef1169015e18d81a5000218fc0bb805726321a9c29a821880af05dc18d80010c7e1b542f885f722163eec11e84230a6219f40b38ee10236097c0e880570712103218dd32f034a18fc2f885f70daa155c1268ff50d4e108c298867d02ce43c4055825f822621ca003c00704bd0abe00382ae85fb001c34e42db800e152a0d5c0071e39063e003911c82f3001c0bc4183800e1f720bac0070fad05be0d28aa10d2d043e33e842281b73d4c77b40b381e20d3a052c2db1176078c46082d51179020602881d880fb113c1c640478a061ddc278400b835e1e92003c00700fa002c023842f1615011e0058427000d002e005804701b6135403c807d000e2c1421a8c3880f311c45c086f8808f001c03c8437008e312a03cc04700fa2c2a023c07d00f2001a005c07d000e002c0238079886a10c45874047801601f40038c4b086e2c2a005c07d000e002c0408b0b1856011c2178c38808f01e41e28f190f06036c25284d308e6011c62785d70149011e239847501b601f458581ab09a6135400384f7168a345454b83950732011c60c89111c6a02ca052c0790a061fac9338c5505fa2d02040c0db00161294269807d000e01e404083c51e321e0c8918435084e029458285030bae11cc3f5926700f201f458c82fd15d9013e31181228017036c03c8007005212ec08780810016080402788aa810301f400380811605043e0a484b500fa001c087818f00f219c4343816f163208540ba410f800e043c03c417580fa01e40038029097e2c0c8198b1882df036c03e800700f212fc25d808b146e0fcc511835d02de05345818ab3163105be25f8beb15662f4a087c14d086a2f7206dc4b9126103161bc8ada816711cc2218ba30845029603e8007162a10d46274081886a30aa03ec0810bc63f3c06280b300fa12fc25c8a39014a40ec06d8fd1208a06140c3816f07e2043c22186da82df178c7e786b107d61142087c187097e12e451c83f108860de42408a250daa293c2328bdc81b702cc25c80c500fa029481d89f501c21a540ba816f0d22294406d80810bc602cc25c84bf1472034c7e780c50276043a052c0810bc63f3c06980b3097e12e451c80c508ea029425b810f920e03c405640a5810203142398475016612e425f8a3901a6178c7e7807d00f21a1c3419045240a108c4f0861b0c4e111c1f88ca7014a3bac0bf86b31b2a4de45da898f21762af2040c0c5016601f4070807911d6043c0c186870cfa122c0c284b9097e28e460e844d149e0de40408a248307038403e80b3018a12e408784bf147223ac8cb84b70cd20c6a087d05d097227d434a817502de1a448d68b9714a2036e0c188ac818b02cc25c84bb097a29748968c2914c212fc52d807d00f22b6c79983791dd628cc2328c2b18722e7c1e287ab082d02ce25f84bb016628dc059801b0362038434a84bf02ea05bc3488bd9114e28ec5a39051063a27144f882a5264102ce05983f300fa006c0d88bd9018a481406d80d3021e180c094c61b0825043e0828563054e03d45518a71070e050a06dcc2915b63ec430183870d5203d480f40c581c21a540ba816f0d2212f485388a9148a41744f9905081670fcc1fc81b100fa01e4896891318523ec435084d7247212ec5118a49010311940408b4080fb02cc087807d07ca0fe41f9869b0d321a4425e911b0fd228845208a430a5e119431887b480fb043c06d80b300fa038409482a70662420485f9321068e0dc43f480c521b10dc607080db021e0cc484090bf00fa4c841a380b322350d1e34a84bf02ea05bc34884bd116229640c189f8866312fc25d91a30cee08644cb4129821e02cc094431f8036207a094cfe50fd2180a087c4b9021e12fc51c410f87ca0fa4003835b021e44b423f83cd097223ac83587511f0e140c4ce81cb1449043e1f28adb11d5036e2ae81290a0e036c2f18fcf225a11f47c38a9520d5036e2ae81290166043c06d83f508362042094c5070d0217342c540db8166043c1f380db11d6157428389e50cf625ea087c55d0a0e10748a340db8aba141c003835b07f20fec991881101861b6433d895d09e23f4c57240b380fa467408783e707ca0c7c1f983f9016604a4343855d264502ce269877700f20cc461c8b4118322e7c20b80db0f5a313c39a8bdb01650cc600384d3084e259c60a8477094a036c3f58c4082534674094431f897a12e451f810f07ca467456d410f81c201f48ce831f15b6043a18fc10f16fe256c30a84d509a60c7c5c089e908910c7e4ad8f2716fe0c2434a84bf02ea05bc34884a7094a229c4f88a3b03070c748284129800e31142138c54821f12fc25e8a3480fb12f425c8eeb0bca0a94611810f00fa4674198800f0252060c1f283f3159e28fa0c1c95b07b23c9c8414129a33a12fc25e81291e6628b2094d19d097612f425c83e907ca2b3c5178a3108f21354609407d9dd6) (ReplayFast.packedGroup 6 0x25465680c10012095c0d781351d020104877927d07121d54509863b04ca3b0c8f48640826b175c1a04041812a32b45cd8dd300121bb4670836d0ba247940208e791c5a09446918739040a4fa48f8837280830db42e8804108b9002604a8cad01820e7c10b83b31d02374c74184fd1cbe348c1008095195a04d4019803107722be4104839500ba1ccc3868008826b0d7c2d983b31ba60e7c10b8e8309fa348c013813507aa1ef42a78e7903b63c9a09ac35f047a16cc1cf82171d06374c69180270402025465686ed0092412489084eb09da4a6c09a90ad26ea0a0473c82851be90f567408dd30402384c7958b108773374c1008095195a00cc01893ed05320822004d2810062082414c814d16e2002495143b3873e025465686ed01820eec2eb83b900de3cec0c593b30a92482c1d98aad0e7e09540f28225083e099437f875102222a2c86984c6873f025465680c11c5a0e7c1ea85d106bd0f566918e830aa21ef46e9439f8b660d7a1b9ce811cda13dc73f8dd31216054c72f435f86be0e543768095195a102c1ea81db215e06c41d985450a923cec96585170dbe108c5d88871073d076e3768095195a0e547fb8e6d1e9a0f7c1008e8115f20f9473c83731d06085c6918e2d1cbe21c46a188030f3e0bc438781db1a110dce6e989a7078e348a1afc47f1cda0f54200835f09fe374a1afc3f307be3d34100835f0f061e2c3c3878d1e321c3c3f383731cf2350c71682171d064394691440188fe39b47a683d504020254656840b08020eec7418e8708fa0d7c2a7878b1e861c3c9f68d231cbe0cbc8a6447d87aa11fc736848109f63d341af87870fce1e1437887830f1a080404a8cad177a39e41b9840b1e4e0eec1d88e2d1d0239d42a883ad0a1e16d4271847d0a650dce04a8cad0dda0f7c1f283f31cea0dcc709939900923a0415886df136d120627d8f4d06be1e1c3f38201144e45e45558e2d1cf20fcc79343d5812a32b41ea886f0dda44d457c848088ff025465686ed22690e6e0378af6812b0e6c74084d908fe016404a889a8737016404a852900b22d7c100839a8893174422490468903080444d447f80b21d6a1cdc39b113511f6306864f0d8205d48ad439b9d02028c1008cad1ba64c7c1d58ab11ce9025604a8395195a39b404e86ed07360e9c73a91f51d0111de0978a7a88eb00bc63a402b805a00ac8ed446f9efe4e6c1eb8f811da20652234cf1126050e7e8e7840a803f010c1cf86a5003d01f61f6807c82671b240994207840e270a224c4c107562fcc200800112c1106e39e883b077901060008040880310040b485d104ae01040db437f9f36459a134c37f1f0e43aa121c25703d20952072c0e522f1085627e82131215082610a8d7104d235ec2248d7d048617446c88c7919ca35946b782091aa613e420d44499aa609a46728d7b09ea08546b890ef042631e420dc41b263d09a610a84d91ae1085623482151afa11242e48268889335ec6a982151afa090c63c8ce5168a1e2c39a8449222d085610a8ce488a30ec466c421588d235bc10a8d5308de31e422883bb0bae43b49d9818b08ea35cc6bb8397156e0a1407144758a060eca228cd7b08a2354c6b78215250511be23a835b08dd11d61d28d768893354c10984491af9106e1ca83ab083511be6a98ce5078235c2234cc4d08af059c42b441d963a2efa121c24308ae2e6c1b68d71083a03042e8845d8822102c9f48c5c88af090c2298d651aa6339410288c488a70004111896a848726c41218d7b121235c42288b06848703040b4824288a30e8c6bb4449840a0db46b2441d9aa60e541b68d650eca339220dca631ae5105e31e8561008d104e0148023005e31820bbc177213d0fee33e868308450fde58d8db1042a36ba1e5c45d22110f160f28256871305ec96e436d86da000410b903123c90db610b8950814300048188256809b013402483871f3a3f5c050902719b61b844db40a1809a0e1c7eb85231f3a0282026c04907960db4026838886db01240188f4f023604440d7800115a60f141b643cb809200c40d788830236044402480db079609b40e943cb809200c408d81af079608a446b43cb8062005c07c811b01b6409c0d7873f1efa1a8482b8cdb1fad036e01885ca809b01240188f4f023604440d78001009a08a429181d301b60f165508887078705a410c4389806234443a89027028612d21c3c1af02062c5a1c2c94d11fa0b5c47640bd800204147c28fb10246012c79d80bc86f30bac2b5938c86ef1e044a4437198d634fc1cf8c7086bb31cc630821118cd0d1e02283f0866300849484283904a239c422427d8362304a116d25f26f507de95c8250834f0004416416386422c8209ac01704f207fa083c5030e7a1512058c22503ed00562f282830bfa069c13e8281020e04d400a80171846069460981630d0619f45c281a502461bdc11682550b4602c20d3c13921460a0c28585e5254a034419881a9034a069c03d82250d6625ba198d2a51dd6198c85182830bfa179408c82b905761e5c11290070d06108c8be85c704a90a0e02b84df14ce254c56f80570bca181426f8331050606948604331802200540b5431b8cf61a040bb842307960c6c2838da4863719ec0bb83cb221600040b4841082ef1a1c3f9817683a3000468741778bbe141c30280578bee015c33d81770afe)) (q (ReplayFast.packedGroup 6 0x29604f80550472027c10c8137014a03cc02a873f21764e9a09bc0f300aa1cfc1ba81a90c05015605280f3034a04e40ad805503d6088c09b41eb8002027c1e180b300aa027c0ad8139014a03cc0d2823d026f162c6b54055813e03c40008055026e05a496780c2826f015404f815b000221e202ac11b02b603ac0788055026e4054272902905d104de000809f02d2044c05281a5032a086409b8231044607542ec891680ab056c02a8113013e006c0d2800103d6065409d8517098507ae07580f1003607ba0adc1eb02b6006c00082cd081e0952166c15b2672027a0f7c0ad080d07ae04f815b035b00041e1415b813e03ac078801b034a00040ad80e9030a42a411e81ad00ce0d3c20641ad82b6027c000801b047a10420b7c4190a91056e0d2813902b603cc0008dc90486159c9d1870a82b7157c6e441398002027c09c8169003614f209cc001013e03cc07581a502b603c410c80e904aa04e42cf856702de25cc85d416f81d603c40ad81a5013e086409c81ef1dea065405680e9184d04e6000809f01e603ac0d2815b01e208640748255014a3bc43ed83750b120272052c31901e60004052816f04aa152c30140a581d603c409c80a502de027c86580f300360694171824712ae07ac0d682fb095a17020d6c2e306ea02b408d8305206e13a4910835715e902960b7809f027203ac07881a5014a3df476f86f482ef0004206416f813e04e407580f101e6069405392771026304c3338f72814b027c00082550ba2086404f813901d603c40d281eb0de9027e07580f10152027c0528adf014e1002052c0a9034a03ac07880a5032a029c04f8400814b05dc07984550276056c0bb809f01e6006c186816f014a1244730416f82ee06b405480f301d603c433b870b02dd05de04f81ad015203cc07580f1034a00040d4824d04ae029c43985a50a961b5c0ca8a8b002630349d18177059a156c33b871e813f027c17681ad015203cc07580f1217605bc9aa425f80f64d5204fc0a901e603ac0788001049a029c12f8303013e099c85d816e8607015c05481a501d603c412680a70f2e03cc1ba813b0002095c2d28302835b06b405480eb01e2157c0b741ad8636123c46481ad0e7e03cc171895711a51006200824c835b06b4247c00123ca03cc8188876835b06b411fc001047d06b607892cf11920e7c45f811b0e7e02a407580f100360904053854906ea2a2c0d6813b154a248c24789248167006c07b4055a086041407580f100aa482405680b2869f03ac07880ad24ae0d3a130c2611a5d08d623588ce8107020c11a4347868e4a2220cc3bb0155092e2c3824a877f13f41df42bd830a0af206bc619159502c606b8418804b1f64012407b80f602c2198c02f0661030606092de8b07160c2d4456b830e15aa06ac18701a9128e0a084a2888f179c223459193be13c22c7c03f17f1162e08d893a8b0b1c0c7e5420b84161c221a4c34913d508d611a894484db040c136427f84fe42e22bbc377191d15ae0bd886881ab05ec06a42c984e20b22222c23d22411066222907125b505ce5ca92a1155e106437541599a7a43740b981590f9509d613a92348ac71af42b0c1351f5109d631282748ab7089c0fe865f0845128642b84a1149515661dd80a28a97439c0a080148a8f15649d74545a63e0edc2a0d02302490d7627585611b81083e1ae8cd70426083c661453b87ca101c4ad8b7f09aa134c047899e8a6b002421a82088a67082414c8e648a4737dc64645178b0a468c10c45158eee2b9a282c8e5121e0b5447a42ff818e038e0f282188157030405585d70dbe1042055c0c101c60bac2eb806f0bf6482c9cc8af3015649f4282825504ae0bfc11b450585d60e7a17fc2a903ca1f7a055c5d70316030403780e327664e342fc81071e76045c359932d0e7e0bfc055912e85ff0bfc337847b097d038e2eb818b2766141407187e88a0b175c7b144f78b8a011a26bd3db09ad104e20987531916007467a44d78432135a26fcab92659135e1cf824c897f1fa420844bd818201ba25dcedb0fb243bc012cce919ea00946ab44b9884622947da44a98b261082253d20f0d69128e2d285a3241d12060ba87c888ff080c1b68366840725946838cf10406346a23ec991028220da22ec6c70efe48da205cd01141a080c1078d128803000444343d59e4e15a453f43b9954208621d9cec326810a2e02f9265052e0a2c6e2439f80021ce4961841086e733bc1afc3471a9a38121a3c21117e90d0602583468503238c12dc90d11e6096c480426580be36648ff83a312b108160b38c5f10ad076e11c81ff078504d6033806b187502560898119050d013695e883d112d01066039012801302546568041009227fc02686ed012a32b40048041018204d41288223266238b410d8e83151a3a047368dd3005e348c8668f17170d01360208095195a0024060804d23c904d62e88dd31d0616cc02080091a461ef42a8854f1c5a2e2c73c4041801202546568e131ba603040208e8309fa04d4740820508fe39b40ed8f370b661cbc39687e70de22aac5888e7908a22be2102c095195a03040208a1283b7374c04a8cad0012030409a8e8100823a0c70981db072a0edc1d88e6d000a39d20edc095195a030400482510436384c09a8e810a22374c0208e8309fa076c0188f4f0072348c509939e83b7) (q (ReplayFast.packedGroup 6 0x946000803125020ba408b806f1e9e012402a85cb204e095c13e867d04aa1fdc12884a5082109f62fc85490bfa17d4813800104aa3eec5c8821703d2427c293850884a301bc3ac8f3b028d078e30180f980aa045c018875701f21cfc000811b03c61c2c037824d20320c0a0f1c00100aa046c08b81e31dd600c43ab80f9019e094439f806f06060932128cfcd00f5066e2b4935083174bfc29840e986521172020c041064e03a413e812481d303a40858041210e000419385031c7a2f842fc844105ee09fc25f410b808209f2074c04104fa010484383270a06028c71e8be10c8618f4074851b273243ac11e8c23021503a60208327024a175c3bd8f971f52000428180a31c7a062c0cd80e904a9066e193839e81d3000411b84110fd206c413f843901ea03a2053c021101a1052020c0a70082066c8138554814f01041a280010a06094407680f5091e175c230854304ae095428c8309014e079c447448f8a064e5a230c0010a06175c90e8ebc882f386c70a84271c31094602085550336010600083270a7214fc32183bb1f2e094420b88a52486118411b804108191186000853f1739094629f8001173a0c9c29c853f0c8618f412880010472116a128c00104a20c0c11384b888b7095411383c2868b1604193c5030c8e175c193834517550c9e32385d70a92191c2eb8ad921720a9c19383bb20990c9e2eb80010c8e2b6485c82e704ae09542818ff3243a08dc0f28201054e059c1428395076a263432385030bae150c66d85191fca0c9a22ac6e31fc1098e2eb8262868b2b644bc85fe8337140c66d89d5068a150a083c19f033620a2015c02b1aad00be2a08ca518ca028c1008107072a321c55b8285005e130465984550f161c3c3c18f170f0e13ec281845b192e328c6018c9d0bca1654302445b8fce08045e6914322f20eb478581990d863cc222ac57118c9041e26c84550c8618f4083445589b22f82083cca5001210c429a8427195e32ac89684730e4e041a17bc2f7098d110627684ef09d222148bb4419896a1fa2207c45b238d100616980f0878b1a2c34985bc87030864128433b807e10fa0b5c05502d5092e19d800104961744a0080010676092c1c085d127b90cee4a885d106750ee60258910873719c430143458baa13da143c3c527d108fe787936882c301540b041eb80aa4ca2023c0470c864072040c2291826020207fc187211101f640f875701f2034c03e40958ba2002c02a824702360b9c11f86e505c60bb404a83451dd6421c33b86031ffa23fc47b40958016015412381af02260b9c0f5824105c602543f184ef0ace3bbc18281870ead002e00585d10cee17440d782e7047e0e6c005824704820bb407f81150806083c1d4891c81ff42ec14340df81fe037a1cdc23f05c606bc000839b0cca03fc037812087370e6c11f82ed16e6285a1cdc00b047e090417382e305da0b4c00089cd11c620b446e88d50c22026492d88e90736201c232863687370004416801b109a066404587170171002e12382e711760e6c1dc824703d608fc37282ed035e00048ff85c70eee4d3c90d8bd9020a002c44a928108990ee612082e705c606bc0008665279a0fe4907439b85ce0bb430182ed05c60b9c123823f117606bc1cd89810772063461243b985da091c11f839b13020b8c17388bb04821b940d783b915de47fa1cdc00105da0b8c1738247047e22ec005806f0cca261c8ff438f85da2dca1a2c5c5068907ae00882e30cca000417682e7048e08fc0078241001a07ac08d839b0d761004220838f158222ec8ff921b0d1a261a200c3f9130e47fc45d439b8482174485e867683d7090412382e705da0e6c2e881eb0cee42ec04a41eb85da08fc120839b00aa00d41238b7311864d3c0f5924887370bb417386e5006e09ee2e38a6e847f0e6c11f839b00aa090417381af000209ec01a83f5150109ee120839b05ce091c13d83ff05da16cc2eb83f5077a0dac02a88572176025433b847d1326263c4c489550132068424e859c87731f8c2628286873709ec1ff824705da06bc2e887a527f509ee17382ed0c0601ac08a811b05ce0b8c176839b077206bc372824704820ffc033806b21760a1c33b893904f6257c8ff8463131d0ee67898a6887370bb449a434f96ae3ea44d9432784c62ab48b9431b80aa2bda186c3bb02dd043608689631a1909ee13d8816832301540c84159893e0562184c9b100ce045c08883b9265909ee13d84a315310c0e2ac80a303c647a403382fb1f6a3b0c3258777046e061c300927d0c120c24181870b01461cfc8dc857f26a90c0e0f192ed0a0e19dc39f871e85f73e744db42e980aa00041cd42cd84da448213ec5d702dd0346068805501f108c662389e0845f129c25441ef9f523e5c13e41eb835e409c189873f0cc645f485d90a5279a487a0d4c1e7078505a602a832682b74fa445c41399d2238542c78cb4821f043c169801b0002056c09c927f106904e60ad8139021e0b84169819f13b61de4400801b0dde49fc47c415b85ce243a09cc10f05d60b9c00d8a0f05a649fc527410f85d61184087413780aa059a087c01b2275030e02a8327018503ce2f6810e81e3015497440eb8bca2afa061c247016502961178055800203c404f8055048e02940b492cf01860e7a052c00101d603c405280ad013e0154123801b0819) (ReplayFast.packedGroup 6 0x32da0e6cc89039e083c3d881cc839f010400181cf0e661e2463391231979075611181d504aa0b7c1aa83570d8a147c14741cf89f2445c3658c668283059c05180590bfa08d4020824d02820fd43548f830762168415e81cf20d105062e886d70d1208d42fe80a3017a03c495581670282010412683f5095e094c03580670c02050c13387511e4e0aa480f83fd01ba2abc0f9826884a7174495586d708461a242fe85f501461ab402482c31a064ea415484df24e108d62fe80a3017a1744955828502ce1b5c33880ad130e431400485d7123a46fc1268235084644a481f854d1d92148c8208dea846b1aa44638f8283af207c6a481d683ff1e9495041b38ba2198c9d1416d812a0bba0b3c095258505460208b4280df179400082e31dd201bc81b40cba176180c7e681fe80c7000412585d10366095a00fc01f089237a200fd31f0ada378c8778c89076a000c27a8cf3003a0eac6ee88650002372c0b3873b0e8605442d98253003e018c6f0401fa1de3224679801d0006378c21e801f070209540b68dc5266a032c6ef80771235007e6f190ef191236bc00f902300bd018e8778c89076a000c67983ab1bba059c39d874304a605442d9801d1bc613d4031800106d2377c03b854f083a0f7c20684d309aa08d4117913908d611a2129c21b219a2fb46da82231b5d08d600184591035059e03190ef076a0eac6ee8cf30006378c64487930f3a44e4379843b1bc20da46ef823504a505461da80030756377427a83950fc22d92031c50b2052059c78688568007018c1bc8e6304963aac001841f1d21018e0018e9108160b3a001c00306f2398c125806280070de4731824b1d56379c27e834702a2017c8778cc11e0a4c7c0068011072a3a9421489271d42000c70e415182a2017a1bcc4431d220de4167c2cf00bd05460a88456888743bc1bc82d30249107e924841e86f3018c20582d306f213040514379a45e0de4748440b8816379a218c22503ca286a20fcde7068e4a0a1bccea506f210c4754437986f2379c27f8d330d961cac78c8ea50ba21a1c283841f0f6e38ca20fc5d10d0e141c8a78e9d16a6109c235912d1d41102e8778e910062018c1bc9283073b43bc671437984960db420540639a6603846f38eab06e6018c8118e91078249242288e9880c7485c39787e70e661c343958f1909fa009c74e806300ee153c8cf914d078e3d542bd9303033204bc2cc81570e463c22167c4351d4906468f1826a82cb293c0c8884481ab068485a8ed6815b0de42eb80ad268a247487785d1073902b62eb80ad0ba2107c33b92c3040217642e380310066175c0b280bd123a23ec06a82a921f2237c201839d0a422344167441f82824a042e890ef0bae0e7448e42cf8552237c16785e90886122c20f84b30849107e2e884af27450e76201837307460e742918d291d61035647d80d505510de61008141045601241118f3b234908ae2e886768323268c9a641658ba20d9a064c5d7015b43bc05680bd02822d2c20391b51f1a032493e83f125d20592064d2d700aa429c06440ad832200c405e81411696101c0378f4f015a0d0418d91b50c2e18747da86dd01ae17442fd938d1fce135a0c8c19110ae46d430b92d7028201bc20f842500d90596257847101933ed436e80d7095e169c73d84b6817b43bc0a083ff036202f403785c70bae116c39c85d1045603240b28103024600c45c88219049905961ff845b0bae05041fc80bd0456032422a801b0362171c39c86e30ba241a47da80d702ca061c4ad8389046e0de40188a8082cb1ce41ff845b0bae050405e822b019206c40378f3b0ba21acc93e8164819306c439c86e30ba201247a789b7006224741c4927d0192304c22291be845705041ff81b107f21184024822b04463d3c0e98c1300620e22230c14107fe11541fc8f27003606c405e806f0b8e175c22d87390dc6118439492d70a0a17e425a8cd5123a342474c4461a75e41a47f882a52181116e2eb90ef017a2be44a040bd87fe06c41fc889d2376148405e42bd8ba216cc1b3898912ea11f49ac8992851f0af448b819485170bb439c426b851609ac1048299051e370a1eec3750872051a15bc001056e05fc25f43c3861e24f443f42b7856e191428583b507560f7417682eb02fe000427983c30c0e116c3bb43c38c8a092c2f88fbb15fa088c1e143dd87ba0ade15b9023024a07e44ff42b782fe1fa407b417f8a8a0bac23082b7094605fc24744a38a8a0bac23082e5279a12a4253826f0a8a05ec0d884a3096d124624892ff19f112a62a282eb08c20b9417682d3091a2a640d892cc894f15141758461056e0b940d28319091e2a62251c2ed000213cc855825684df09bc36e84610a8a0b941758d5888c315141758461092318fc322850b07f61ddc385896909e1123e0008187209a0edc019875888c3142c2a285c70d560bac814931f21de3c140b48faf001e11844fe84b7096a122c1f989d888c300042f885571f9a3eec92383c2802f005c0078b9103ce095a1e4c21307910ae615c93cc88bb0e5429d81ca888314bc49a441580821ca2114c81f0452074a15bc03501a1070627e81c082db0adc1aa835702d901961b3862f06e5016e02d93a100ca25dc94284d100b50e860638e98868b342402f416f95f205bc494427f87422baa13ec1170062046c55c83e911ad))))) (q (q (q (ReplayFast.packedGroup 6 0x1da483a420b869e1464290864a83bf1b0432884990cea2054407880102ea16d431941d3a1964e320a5c545013904f600580f0826300fc09740fb81f610fa097c55100ea0074030843f0dfa1c0478b84e3041604c43fd40e58c220cf42cc812f0e221c4c38b81750e42195432c87f90b3244142de852d0a563fa47ac40df8b5e195a038cc8103bd01b69f4865680af010439f813d0fd2015c137817680af116c09e86d50d12116c137813d0be217dc36a86630cc23e0c03684db01be41bc00884210f7e17c409e906f0022108403885f900ae0f0a06fcf830cc60dec1988867163e0392036c45b1f6a09bc2ab84f3163e4bfc36a86630bf23ed41728817029601c47d785f71f0616ac8aa80df00d901c6137813d0bf2015c36a87e908b601c408c82ed05ca155c947868903a6198c33084f3002e0bdc05783dc85ef09bc09e87e902ed074e40f8b1f03a501b609e85f900ae1b5423a86890cba1094036885684df17dc13783610be23fd417b83ff02ce174409e80570daa1a243308fb505030b4c60d426f8be217dc7fa82f702ce17440a5813d00ae1b54315826f0d12427c56286630cc2143442d8d09000601dc5b78e8e84df04f47f2414b8bf211d409e928f0295062e08e82b6829743bc36a804100e20b942fc89730cc6205c02b811b027a052c25e82ed0cba34244a5414b8bf211d409e83951b5245544a5842515360f8c2158c350422218455b842c80e317e423a813d0be217dc84f8070827b17c42fb86d50cfa0c1409e81671fea108c4b9861b04de02f40a5413d8be217dc09e8fbb09e60104761413d85021b542fc867d031625cc211861b0c32131c09e817709aa05fc23e84448503062c33e89730bee1b5421192ed0c3604f42f885f900ae0fcc25783cd050211f499b42819f9e04920c5c5f70cfa1b5421192ed0c3625cc53a813d0be2015c1d8818b02ee12bc2d383cd1f9e111c71c83f08317129439c8a1d0cae090c2c18b8127b504f633e853725fe131c98f86d50846186c182839912e629d42f885f70bf21cfc0c581250146182409e8280831719f429b92ff0e7e17dc36a842325da18644b98a7504a2062c7eb927d07e2066c32b439988de3a64025924883171b5441d918f1f1a062a182c73f06090c36193830d02490c162f885f7060a3fd422b43058e7e17dc33e86d508464bb42a6861b14ea1a1c2f885f90ce20c141cc80d90ad23c6c950817f15360f8c25d821116250c162fc867d0daa015c53a89731dd611f41828d0888fb05ec0c2818702461f6c7d4446f872a244474c41ed8c9a133a09eca75084604f40f692ec8733015c6844005873200121bcc01f27a90d7679c8458831717dc0c543118cc61fda017c327005d0bfe236871485a30a1423a42af85ca1052122c2ff036908362ae846e800f184c00340e58cf62fba04fc20d01c901a604f8068834b1b1c157416d8a0625e209dc4e706b904de02a8244821f02bc32b40ff872a02ce059800b80aa002c87c813b06320bac02b8310801703fc0878055003604dc246800b0bd503fe07f8055034a43e487a901b12a604ec052816d1e0e478c9de82d081ff006c20385a300aa43e485d80fe84d303d401b404d86f24af4134804c88db11b422d436d86da080a23ac24b08ea0e7c260887708ea092c818447588ea47f422d44758c06010423a85d110ce1304508447584963b0c36f851488db092c39c4469873e219a230c3b32719116e2e880a101ed10462e88ba88143174420884c10ba2092c050426f84de027222cc01f1bb5115e7dd865684ef09dc86584f0888b48ac04783bc84d3067c1344331a51e2bf2015c475066200aa0eac28d1ad1000600081d482cb00040b240178002005a083c001020d0a1e0008286870300041c041a9800206a2117c001045d0c0e0008302809b000402641db8002076a121c001048507de00081f6802b000400a444380021a3a20fc001167906060008180883b0004236441180022cc2133c00104cd10260008408881b00042e7428380020a0a205c0011da50ff600089ac879300044e843b5800228a20fac00103e90e5e0008f3a86f3000441e436580021daa1a3c0010eb10c6e000882285bf000441942dd800220ba167c00110610af6000883e85570004423428f80022102134c001104d095e000884884ab000442142539d9606fa0f9cd9b06ca0e5c1d18d9c839f034c18d41cd80ee43bc0e693d500be07cc00190ef09f2073c11a8e5b0c5e0a5c3d387310e5a1d9c37882dd18b20aac7448ef31c2a3d04723836d0bdd08d621a805e83e743bc12581cf886a3a4a0e6c05f00ee43bc7454077839a32d403b8449198501de03b81cd196a408c1024077839a32d498f8c671912009c2b6820f039a32d40208003072a408c2858f0500be004403b8285052e0a446518c9f0bca2b847a48c950c56468203bc1cd196a3c1400783ab196e073c1f9839518ce3224013856d041e010400184f51eae481c39587330e5e18ac78c870d0fce07cc65c80770a9e4c0c8a68f5f0af507ce1ec83d7210227520e7cc89039a32d40e785b3197a319c020800300021044206839507560f7c65b850f03e63d5c1e4872b19721e341b4836f087a32ea0f9c1cd196a408c02f850b050a0a5c1488ca3193e12447a441cf8ada083c64481cd196a01040019023263e017c1ca83ab1656) (ReplayFast.packedGroup 6 0xc5472d407580ea024e45c8167049901d60b78e731a3a37340138157066e01ce10d87c70aa201d410d81e11e2e1f943a1870d01260eb41978e5a808700d46e6802f00ba34740138157066e39c45c593811c22086c72d85110536010c73383b10a7639bc0a9807280bb00d402e8d1d019a049c10440cd806a00bc02e81491a3a061c6e6833702ae05bc7398d1d1ce208640c98e110a221b2c39587330e5e3c6438687e71cb6373401380cd1b9a009c08b811106120f548728e68819b00c457b80d101a6033408b8e431cd60f5414685dd220e39a20c9c0310092088c4cd9121059a0c2485681d6830f39bc0a98e5a80bb00d468e8035005e01747378e5b00e700d4017816f1ce619cc6e6802702ae0cdc73886cb23f21ccc398872f0e1a1dc43f380930af201cc2db82b3066a0ccc14c828d05e208246118e4280bb017402a885680bb39c40b78e7303261e7c3ca82091b9a055c0c383950762399c0d383df0432009c7938e5b1cd2457c02e41a79ce2143c004836f078e10ec21e8e691cd611c495041938412373439a805d1cb5061e00482091cb63734013816f1ce6055c19b8e7100ba086439587330e5e1e3478c870d0fce439473484511e4e273c73b8e6707be39ac2878b6a82df055c6e68e710f623474715802700ea05bc26082d11cb630cc399870d0126347422d814d011e08220b7c2d11a3a009c61987330e1a25443438e6f1602396a0abc36d1b9a39cc1088e5a824f053472d4035a1de00be0178ca5006a11246594035990e00bc652807718ca049c00880350412053410a8ca902ae32bc5848cab085200220abc48d0409049e0178f05194900be0ab8c87050a00bc65881270955055e0ab84751965055e6328c87005e0f04658812787460022060c98f132a41644b6405180a24d4a05fc501018224ba05ac2df024e046c03e83bd06d6006c16983ff072a055c05a890f017e24ca05ac0b510ae021c00e82d305c60bb4173841f126623d449a88e504722e3c30888d90f461ea43b0874f04ba0cec110415780fa0fcc4954155807a00fc881412780fa0ffc00d811b07e60ef41b5812710ad04fe1e38cc6824f24ac49982df03321db2087c07d02360c9c08783bd00364c340d6841e821f046c03e83270036215c0508395024e1ae409f810f2506022c7c7413f81420e5400d8ccd07924a0a093cc931b6200fc75c87451be5043e71183c9124d037e0d8869f0aca02447f040c1827e4c82048cb6314fe4cac0ca407d80960a9c03e80df0c0501f648e80df0182006c42b804b0226092c169808f01c206c433886d91fca14dc5ec831f210e12341ef80b107d60f941f689e100fa10e41ba8891001e04ac0a3938f0cc60e442118f330c16043c0d389cb139a26940cc852f0d921194048884b0b72201c4878725071e05547f48eb923b1043e169810f121e144c19092ee821f0e3c158857724920a3472b82f91941037e060804b022606c4176853701be04ac087819481bf006c42b804b05da144c48787e9091a0bac06082d301c2015c36893d915e20d4a067c7e90dbe037a060c04b02261b8c22a80cf05d6030406fd2d904623072060c91d0096033c1758455210e123400d8857012a144c48781b107f20b4c04780e100ae4f641a5877d0e4a055c095880b0181033e02582a70096115484383f90dc6044c047891d0162033c62389e1063e113a067c08f210e247405883f9063e0e32058cb730395012e047804b210e0272025c0b10036023c29b80a921b2421c30187e908321ce402540b18362023c0938f97015207bc29b90d900361b645ec8fe50eae003c02b80b10c460fec1cf80de816327b47f583da815303d4843808f21b206c400d8f97024e3ea40f7929701521fa47f28fe1081206dc34f86a3019e00240588487094232bc73783a5123902c63d780b1194d033e71b85db0396336c4d940c18bae072a054c1b1011e03d494b801b210e436405486df0416015c25a80c1013a14da060d05b194d02a604781b101ea4a5c84380a90d0e1042054c09d073e06c409380a90432079c32b408f836200c41a3811b017a044401881b10036033c0478fe10a6e05bc12880c082ff0a1c32b40c19e9e01241cb88f1030e03020b7c11b0e71030625a814508f20bd446583fc811f061c08d80bd0d421a8c37386df011e03041f8827d0092421c48e854702dd030601880c0811f02f429b404b8096023c7cb8fa907e21aac853848a811f06c45ec83f90da2134c24680e10036215c289890f08f20f9c1f483cf0872304c3a886f501ea16149ec83510efa1c9480282f3264227ba025c19307e6012c1c8817f0dbe06c45ec8cda809705fc34f86bf0036215c28981b1121e0034009804b011e4a5c9c2812b028a0b4c0708d0906a61df43928157091a0e2c8538482832705fc371853702fe1afc00d88570a2606c45ec890f076209bc0068013011e4a5c0a282d31a120d4c3be87250326006c4f3426f82fe1b7c0d88bd919b60e4a0c9c1f926d6023a0bfc1b117b2064c0bf8cdb03623f840c9826f07560ebc1d8844516460e4c7d482a7063d05fe0d88fe104de0ebc1d8817f05ee20ec2228b2307263ea4175831e85ef05fc0d88bd91f6a11ec1758969088909be3b1847b1015064e00d81b117b23f841fc83f307ca064c82e8657116e077436888570a26243c68483510eea)) (q (ReplayFast.packedGroup 6 0x195a048c00b0122219a060c2a3057604242f64091801605dc1f483e500a202e4341903106aa02444488cf702b5024600582a303ee33dc7fe408380160742029c00b02f606141ea868702ee2d8c02883e903360864049405180161a0c33e8fd30106142405c877707f6015c0298015221605dc1e8805105520afc7eb81eb0c5101465bc815d00a1014e341867d1fa6020c284809100a602e43bb86870bfa3f9c10c80c080a7002c26a84a500ae020c05c83fb0bfa3fcc341867d1fa6142429b83d7041a003c16380531e0a3f5c1de40c180161a1c341867d1fa602e43bb80830bfa3f9c33b85090122015c7f983f3263e030422e897c8183002c5e484688123002c69d81768107002c04880f70d06015c05c90bb16c619f47e9877707f61a1c04181ad163e2e94161914881071a0c02b867d21762d8c05e9031035e020a05ec00b10cd024602b90bb01720fec341867d1fa6135404882c70af902e600583e713d212940bb40ad81ca02e204ac00b01ed012e18b89cc806b002c0bb4033881a2b02006cfcd1a11002e00583ff0179002e01a800b05d624d4025800d123a117c2338931125a01f482f400b801600cc02b86d704f500ce00580ad01820ffc01a8095014a002c8118faf13fa00cc25b84850501030698f800b806a025402585d7121e2394060800d0016247442b83212495030616f8035012a243c2eb82d307ea0ffc4958931259a026c7d586d301aa12343be815f00b205843b9841f077a08f41b5906111b102f60b48857006a02540a6890e815b0edc006404b80960ffc4a0931f07fe00342eb83f9019a072a025c931006a02549ca890e806b00d40a540438096049201ac0f1017a059c026800d077600cc2ec8035121e215c056864b00ae3ed430c806b00ce010c244868501823ddc68493d90ac2074a060ca5101d2291a056c0f110ae059c4878035047a00341fa80bd00b202b4060816510324cf414180d5147503060b38035047a00341d880f1017a41a49d78fbd04da09c402240ad82ce00d411e800d07ea0ec407880bd00b202b424681b31a1203048348fbd128d03060b380f1006a016405e800d07620fd411e80ad10ae243c24e8164815b243c04e881902c9027683493af1f7a09d4022cd09128d010e02b84b6806b059c12680450446059c00683f5017a016401a847f008500d60ee800d013a4c6c02b8034813b03c40b380bd20d24ebc16581410fa901160b3800d07ea03c405e80590606215c0229069275e05041158e3f018101161018042806b00341ca83bb076e03c405e85b3093612dc49f92d2806700d42a2804507ea00cc01ac09d05d6025401a804507ea02b44be809d015a01141fa803507f20f9400580d326ba0b4c48780c9027a103c4c5413d80ae2682064c86d20ee2332056c09d05ca02b411e85d10432468c43a9334815b027402b804507f20fd400584b6813b01141fa931f008a0fd41f2800d01622472023c4591bc210bc02f40459e4e174410c80351189010e4c7890f105603544c440358ba219dc01a8f2707ea010c00583c8808700340a540359e4e080401a83f5001a0b4c051403584024e04120890f1e4e0fd400683f916a2175c48e893106e249fa019c09d001b003406480ad017a04f402280310066413c01a8187073e243c9d780431eea24c2021d0031a1100d6019813d10ae003406480ad017a01140188209006a243c12388c4806b413c49884971ee900ce019813d10ae003405e8045006201640828047004e08240918035008606bc498814f1032243a023c033001a03240568fbd030d00ce09e80450062003493e838910ae02f402384eb16ae1d540d7890f006604f40228031001a49f41c4804709d62d5c3aa81af020a032405e8857015a174483493af211606ec7a58ccf163e0302023c00d019202f420385a3008e02b40b784e50a4a16ac310904f0012061e46d88c482df003406480bd027a0114018927d0712215c5ab8755035e243c48e8931126a41dc3a389370a124eba023c51925f2011a0a6c2d300672b54498400d801a24c404a890f027a215c1698ad4801b053409e823d083e04f416986e31fc212342eb8095121e215c289816f07f2045408e80450066003429191bb231e267c22784ed08e622520b7c857055a25f415e8325047d053602c82d3012a053204bc0970175053648782df11b202649a6929d126a023e02b8936808b175c0b38193019223c41b18045275e2be448e40459e9e0114047840702de05340c3875126ea064c0648049072e3bd402c82c920d2069e29a8026829b3d3c02280490299064e04784071e9e01140b78049158202540a681879b4e4dd20a6c5d10432099a047c363011e23c448e839d0a4607cc0a6885682df168c1a0415790423cca0a9ce1704fe36ba093d07710ad034e02b81b4819b01f40d8905f2531027e218821880eb11b410088c880e7086c1a1405d842e028a021cd1f06b611fc64840298052475201ac10b005d009e017810b006a347402e8035005e05bc73981571b9a0cdc013804308a638ac0398453013d010e021802f006a05bc7398e690a9e01740ab8dcd066e3844365821510561ef439581990b661cdc78c88b9078e086c8d8876c8087017401a802f008601d4715409f82de39cc71585511b9a34740138157066e22e42d9809f077e081c3f28f171f72) (ReplayFast.packedGroup 6 0x86410085f50bfa0a1425286d90ce2004441c867f07f6029c54d83e303821cbc3f3857b0a9a3e1c49640a78bfa19f4950897b204e056a008cfe500020034027867d094a135436c81ff004a092c10085fd00ae19c454d83e316261534284841b107602c42258a20800300340278fe5049608642fa85fd00ae129426a910b21de3c1498f800f00220fcc0a3867f088606541fd82c1000213ac96840018496086498f8395020a00041008327050a076c6848085803e01dc00180a702a5013e00685f51fca19f439c84d5009e1014860812503f201ac1548fd90191013e0068fe5002a13540489039009e0fea029c6d9083648aa006cfe508ea129426a86d92216015c006805321de04943d281211f5e040c33e90bb1e0a01cc124800f1f9a10cc0fe867703e9014e00680571fca135436c8053012216bc04287a50242040c0794085801a3f9426a84a50db2014c048894f0216024405785af00ae11d400a867d07f61ddc790862311663dcc535812321fa035411c800306be285c4af4053801a015c7f284a509aa1b640fc86bb010a2c8c03580530cfa015c116893903e230ec4fb8adb03ca3bd400c819504f208cc124405380ae3f9426a86d90d762c8c23a81f9001a129488580530d6203445ca8adb0b1a26fc4d4823904bd03468858fe5094a003402b808509aa1aec591805300b20fcc2f690b302060d1409182d310ae039c0a5405380ae11d41fd906b0b2e4a841f18a9b10ae014c073805f068a084411c81f480a7273402989c9138e04cc4d540859fca3ebc26a87a50d7605bc222400d80ae1b64006931f21761aec28583f302b900360b786d91fca0214080867d00ae135488580d10e72048c23e927d076a040c9e6800d0731034602b8fe5094a135488582d301a201bc09341019fca19f402b86d907e604240888248810b3f9436c8101002a129426a8b9502520fcc03583b102be3a5441c808482533f9402b86d9217619f42df84e9094a1354094889515b504a67f280570db2311c1fd8627012242ec33e85bf09d213541f68f73024f015c06a8a1711c9044685980c88203015c35d8fe509aa048408087a51f5e049402b910b088a01cc1c88fcd039605f4005c0030016017a082c3ab263d034642b83b5121e144c068810505421de402989cd0e82271a082c9db250a01b2068c255147a29243d989c880e7063415c402980b2069c068828500b2009c050839500ce137c0888117265a0c241b38aa100522adc0498db31bb201cc6e740d180b2069c01880270012109c1ca80d1039e37446908e4518063972063c7390179012e3158057018e1cfc02540df840202f2067ca2b0aea05b2054c1e926a1010e51580430152024408a82eb05da06c40b386df055e006c08580cf074205340b28f2101be1ab2067c397097a0bb43f486df055e006c1f58ef31f1a0fb42118ac108f605ec0a340a980860bac176824b0362059c3f482af003628ac054807d01220484080814d019e44c41229248819f16bc0e58f2125e6192400b8bb081530414067905e8087010c054801b097a2bdc36f81b1097a049c10580a902ce28ac0558af91bd607cc14b88ec815304a40d887e90dbe0abc00d8405024e082c09580a90246040417d80ab07664e340b980910b4e12d2095c12501ea4a5a094c3970085049e09481052685025e0aa809681fb086c064408f82620882003c08f01e2001c07e8852800f001c83b890e800f001c48a80fd800e03c40938930800f0fcc495818b0ce21fa407884b508d60abc0b086c30b32243c19c812b11c2064c2b9856f05be215c47288f5125a026c94390551ff60b5407e877d010e001c3b983e0825717cc0c586710fd203c425a86df03621bac0cd812b0c9604ec1dd81851769066e9c185c28257186435881b1080a03c448781610b3219c43f484b5091a0abc36f84e7033604ac0709317071249641e98dc083370dfc2b18898825705843618671032601fc16f885711ea3ab40d2812b04ee240a0c9c161256a414c32d418b8362186c5924187888205820bfc201012505f64808855062a238a046c85701ce26f2005c00b011905ee005817e82ef002c0c5416f80160c32000c00b000105b60058a2682cf002c15b40178016005a083c00b020d0596005828682c3002c499415f801608ba0aec00b0b21056e0058242829f002c0fb414d801613ca0a5c00b0839050600584c8827b002c0b6407f801601fa084c00b21ed03de00584ca81d7002c42f40e98016102a072c00b0691035600582b081a7002c56c40cd801621f2060c00b237102e60058f94813b002c3744091801614da036c00b14a5014e00589ca80a3002c52a40458016299200ac00b0d0e02e40288015094a468c5c08237070100560488687002a014c069804480a71a1c5e88218802b002c00a805302ee0f9405c83fb00ae03047e6404580160054029817707d20f9407b804100ae2b041de836915b6011200ac09100a61a1c00a8fcd01e2034c0058053002a3f34048817707ca03dc020805100da273c04e854107790276343805721de027456d9172813b0e54072830905510056005809100a605dc1f483e500a202e41fd868700ae005406680d300da273c06a817d089a45cc04e800881cb0c3c13040d5832a0b14075406d801601b2069c23922f60862066c09100a642ac81880c98016))) (q (q (ReplayFast.packedGroup 6 0x3abc8ef8e20802f02240508b1f007e243c02c8013000e24d416c8089080202841ca801702ca496413081b919d5006e085809501ae006c069c0b501a2230a00dcb950362006c3f485fb080a2abc06940d7812a042c05f807a81a702445a186df000212d47da864b0772169c97640bf83621b7c15785fb071210140328ec301e6035c35e40bb95e603ca024c4bd072e00c45ff804911e202a423040b9835a02f205bc2250ad62b02045c08b00bd02c614980b0813700fc1cf409981922c7c05e4097812e0a644ac409783aa017a045c2911c11020e1a5834d020d01ee068891c80e308e446c405388b64fe2022c0b5118500fe0918309070d001601a80df016a022c0228053000a116c0cc807100f63c8c33b837303ba00fc83388d8807f083c0318b1b007e080410d81c900fe1cdc69a8cff0e560cac129407b80c6080426c873f075e05fc05785af1e422fa4051826301a60f6c1aa8357028a274c7b59321032a3bbc01b8c4280e302d4031820100e20ebc0a7407180a6022c031820108b62c6c33b820f06e601ec0778fbf01d2104c0bf80b5072a014610d8010808b0014022815900a10116002820108b6011405c807080a724c402c80050116066405b8ef90f9e014c0a081490935001602080b50116080422d80050656020c472400580c62c6c1b98395040234d4679808704360014107808f80420042002c3b1017e0014696408981020322043c24d010301840494071811641fa030c0c3040202041ca88d902c201c449886cf0212018432d8863109e068439f8935010e214424d81ec810f18440d0859b01321b3c19f8653031e0bf40d582db03061c443a5852d0a561dbc8c2808f017501860408071021224c446c873f126a0b7c061808702c2166c10083950132025c24f90dd013616ec5cc8f790f9215bc044803f00c23e2437e9203043d025e0b08099033a1b3c2cd8395067e23f430881c7038a025c3e487cf1f121da40ba8ef90fea087c1e291850176447c296812e812f058424d9024810f06740b0859b072a044404c87fd0e921d347c487610fa21c5c3f7910921ba461405d93890c5e18b447e808701120ad404b80fa82230584367859b067e095c14182dd0c2204a43e48f89031e05d410e82cf0ca207748db82548213058449886cf11b2166c06181af067e0b8c088873f10123df449a86a11aea070c8f6906b02120674095825705060b3c14784cd0ca6183c240412b82c2166c3fe874d0fa243741e58942821305842cd810882230b8c08841098cb621643fe902f079501c6040893120620b8c1698057126a058406180710cb60b740ce8611021204a43e6880108c63bfa084c48d09260422094cf9f02c101c681882e305a6015c49a80c300e1023e0478fa080e3058494688f508c601c481240818dce3f841f9848d0036215c145800122e224d449b82df01021ce2093c1a30c220b648c34123835e3df4202839f24b20c2476f80f2822340c4088811f0246412439f8cd0824706bc44941119ee209b404980c30961005e00b80c8821f4cb4092410580fa0252068c935020a034400091710c050346082801b10ae0414068890f0652000449b40d181a20e545b9800282130d9417f4105872a0252081c495026d03ce94a80ac81b702f460780c881ab2c7c064409d813a26d2067c21b018d02d605a80cf01a218ac5b9807506e5033e06a80f3019d035606a80db00ea0804081851d055a34d2081c0b50c56006c89f40db81be0b9c06d410185ce2392079c0010129036e1cf80de81ab01d420140d18c56061a063c07500c6083c76d8011182e0fda05fd0ef00ea116469582131d2502d604a8201017a0a2c49a40b1852e017a031c0630402088c04940ad855209ac4724049809200c492c8f4e80c708040318676814f0894049409ba1ba1f2c3f6849f0ca60c747d9408182c20b8c47288f51256026c2cc871902e2231417188e502c223d4308833d065e0b4c11c890311b202040ef892f09ba02fa040c6c90cf21fc488f406d85160004301406580823ed2029c2010e7e02f2027c05710f60c6431c4013805200ba006c21b012500067f28001001a0384252848d221619c402b867d204644b4153832700fa046c40f80b500a60fcc7998857125624d447a892f05be058404d86c9033202b2006c0011fca01f426a8739009e19f40368081001a101407a813d014e1bd400980651f0a014a053c0651f5102062b08fcc80db00048858eeb01b607ba006c05700023f9423e86bb009e01f439c800d09aa442c611806d11f607bc7f8808104d901b61ca8d090aa5019618480c0809f408c000400d80020034050807c801b0034000910b0cee408c0208eb9009e01f408d8395077a043c107930d19fe34d4682885706562aa2027c201018d0036000804f20460104209837302360032027c04f00820dca027c52900ae0004100910b0cee408c00682a700fa09cc08d90bb072a0ef40fd80b5041e4c3410d8b1b00232fb401f8be6801b3f94201910b10ae14a402b84a5091a019439c82ab00da292448785b708ed0006006804f00020a8c0418311204e0322000c00101060032000c04f001a3f940008025064e092c75c8201002a0a14252910b0ce2004421d92a115360f8c0e0872f0fce15ec2a790271a120d147458e9a8023013c0068fe500020094193824b1d72) (ReplayFast.packedGroup 6 0x37f46ff80790d6a37ec1128188802b2394173800f05d60344064890f02c2046c05e805905a6005406a80b3057a067c402877d0e2e3b5c48f8165247600241bc401591ca0b9c007811d019202f40d4806b00ce0064175811b043205a40f481e5044a1ad400a8899000217f45419172802b0024023401380a20322007c8e5054e02f4472849511ca0324175893501a20b8476d821b04322c7c0f281e7001e0044039846312090046004800300ee00446d7400f801200040d88899270a007c01b40098012092c009846d01420174064845b23fa141c4f1824b082202440a889188013003c00980a30402049400a82852046002200ac041001e004c051801500aa239407a9023001e008401382190026003c7d482011d72005c11c881303ce043c01c86b700ee226491d85f90bfa00f200ac01b001f0c9c0078113023205841698013002a3ae40108031040200ac47280f501da0bac173821901aa24d448780c9123a2a84112888f0d924cb401c837d0d6e00fa018c013001e00543a98021012602f4022821b05c60ef4779808f118900ae007801500aa00ac11c8081020900ae10c82850026243c0648b1f03ca01240b18076802b408c007c32705a6004c007802b1d7200c447281bf05c20bac173872b0e66034406f890f019202f478c8789123a040c1de801700263ebc409893504d208640f39385032e06c44ed80350ef21dd400a8761007500c6009802b002e021404980bd04361cfc08f80311ada03440698011201e021a042ceb9002600ac00b8201037a1ccc3c4809700622d146b6400f802e004c8268faf0116239417380c9017a204c472801305ce02f424a80c901be0bac0688219163e089c0078001113224741d58084801f239417380df05d624d41708013012a03a41d5800f010a226484f807320d645ca045c013002e022c04980bd04361cfc6b680d1018e2312045c08b0472020498f408b850a022c064408f841e0dcc0088c16807b005c02080ad04320e540098089043608e458f81e5044a089c0f381e91dea404c04e803d0a1203b49968383111d00f600b8ff1015a0154472830f11f6026c001808f1c1d00ee4938339126a1adc8e5803b007a067c881817911de04b4427400991ca026c04f875f0011022e58f808a802b004c1ef83e521aa333409f8c68801f142c7828015263e003c4ea83d907ce0fcc04e409f813e0a34637409f802e391c1498e428137004c03b8293005d002600b800905260a2472440498496239400b804900060a3468c8e531cae39641d283c08093004c3a9824b11ca02bc024809f182d012647280af0136163c3af88e5002e01241468e0a815f005c0099249074e0ea41468e50813f0144669409b8496239400b84030136163c11d409b802e386c1468e0c8117239400b801323fe35b401883a9010e163c0678cd2810f005c04382991ac1021e00b808a8063005c009807705320a3463b4021872a041200bc5e50042005c59f805721410086151809a802f01040188013002e080403a80df01460d541ab82e705c616141138676802f005c01080af002602f417183550bca40da010c031047202bc00b824b1d72004c052808705de3da4315805727b201dc00192490042249c35b908d007214340ec8416810f00c411c80af002e092c17285e5010e046404f4087802602940188faf1b8e180c04390ab061d02be15180178026028c018809b002e11d40718c228137004c152812480e7243c67581271209016e4c3805a8063009c06485e5249e00c401380c906aa01cc0098120810f017c7458e8d085e3a7a024c013027100c601382e70191009e064809300c20e7a00dc0130249005e47280b104120a6429a8e5a8027006c1db8013003602240188239002e009c033806b02d60124189810d026a3f32024c01711ca004c08d801b004e025c8ff8041072a016402f81cd05220122018c013017a006c044811b002e239401391ff00ce01ac0b581ad03ca0c3c0184027823617940138089010e0e1c05b912501b2180a043c089023a02f421881ac804f0b940a682ed016e02e2009c01b002e239402c80130162009c08b80c106b2078a024c3c11a2d009e00d80590026005c47280270036001c11c8060804f02249d58239121d006e00d80d3004e005c00d80f8804f006c02490c5004d012605e804505da0342013c01708ea239402c80b10412009c29980410532346c0018fc90781006e877801705d2006c25e811d0402005c23a88e5009203449418219010e01bc04b408791ca032405981e5061e478c6854049803612f400b847511ca0b940a682ed0cca015c059824523fe00c602f843512b1006e00b88e5016201640d34017802e0edc0244017802e015400d8031050a01241ca8067010e03040508bff204e1d440a184b5036e126c03f84ab1d81012600b811b00360e7c05e401b802e046c04d80170612042c00b807b023601240644017802e0bac00d808900ce01ac173890f126a1b3417082d300b20ec401f80af1e422b040a18da125e100fe31a82de8037005c175807a802f006c1db80170036030493e8389014206bc8138755080a01fc5578a9a802f005c39c80590036004c0d890c1000e41a200bc01b00d63c1400d803f000e0224142810b072a0164009893503020ec401a8201121e0b64033801722e618bc21d858d156e)) (q (ReplayFast.packedGroup 5 0x3d47d480c90c0203c458f81ad0152005c0f38899265a223c1c18508800700240008dd7019200a40178395163e33c46d6801d002500060078285002a000c25e811b000203440bb82e505da053407f80571dd209141324001802a02cc001801502360474007828500160bb400c800100de44fc8ff4019a69e002e00c80570032000400180c9017a005408e800f050a0b4c177802301aa002c2f2843113f6413a005c28505de00041888bfb10d6002a00cc009002a003c14289210006046c22c82351bc5000e00180150129002e004904f1bc5000e001800f050a01b2001c0a50012000c00590230aed002e0018015001e0a14169807d0042000c169801502da003c03e804d00360a1406482ef0046413c87e8dc701322fea001c015001e0b4c00c8003001603444878009050a0d741bb927f009d002e00080d10086243c191924880070054007828505a60094487800300ae002a001c0bd1f5e000a010c057121e002e490802080070a140648003215621ac0054025801e005414280011242017c00a800f050a023200cc009050a0b4c00f8019004a034402b804f121e454493f40258012007c1278285052a21ac7d790ab0191008e00480f71c01008600480830ef21d746de8819053e228a00dc0b500b5000e48789211456000c492907701d5006600081b11242059c0684015802a00640108115018601a200cc015001e0e54142811b0042006c011883905da42ec01280a70031009617690bb269e20e492c82e306ae08e40ed81350cc62b0401980cb07de03740628248804719dc10c886d05da0024012828501ce357c6ab8d4f07364952010c009002a047406480bd023606a410c9259044a1ad487783e280370edc00a401983fa04d4560401582d20064176808900324d3c0078001002a0e5410d8239002224d446280530656118c42e40198192005400782850032015c10d8395048a004200cc00900320384064821b017a243c00a8395001e0b4c00888af0002013407287790eba0a7412c831102c5006600a8395001e0a1400c80c9043641347d78011002e012a00cc0c90436243c00a8395001e0a1416982ef205641347d7804d01ca1df43e88011002e0c2c1908157019a26bc445831b07962222008c00908b201dc0118010802f02f406481e5060e1aac06d4015801e0a1400a8099002e0ef47b88ef2802f0d5417182290df5005604c800f00120d541428faf02420b8c0fc89710fa6408411c822306020c4c00f400f8012239416982e7001e0bac05e811b01be0324068811d002a380c6f1801701664a7c0008bd4802f00246ad821b00d6019c0d483b7003237bc217802d086e) (q (ReplayFast.packedGroup 4 0xb72001c00b0e72002c0048005000e0044007800d0c56000c009802900ce40c4010801f10c500360068934802b00a4009400782c2002403a8007001d0046006807a801f002c080800b0e72002405a80130776002c05a8013002a00a4006845b126a003c31780170021003e22d8017001d003639f800a8007000c0064017800601fa009c0030145002e00180bc8013000c46240078aea0cb400540038002000c00380250012005c00d84150516019409280fd1dd6004c12d4009804a0004001801b0dbe06c40a8820b02ce002405580188037000c04a40178006001c012873f01fa12f40008065002e0e2400d8022802f001c001802a800f001c0018104800f0004012873f01fa001c22d8003003a04941c484bd01aa005c05d4025800601ea003c00100060104013807a8003092c020800080070104001802500e2000e00184c10002001a001c4c1000500ae14282e8804f02fc472402584360182011c285032100861428384803f138446c401d91b218044724009801237aa00dd0e311b1006600491dc802b409c47240138fee2362008c0091c09003e0048e02801700246f44003801e000400180c9001600249d688e5061202b40d681e724b203741f1400b8192086c1ca8b1f00160042007c3b70012007c005c003275a2394000812501da) (ReplayFast.packedGroup 0 0x8011001a005400580090006018c00782d70d5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30345 : (runProg 6 (evenMask 217) (s30345,get4 s30345 0) p30345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h38 h70 h76 h82 h84 h88 h94 h102 h104 h106 h108 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u42 := (R (R (R (R (R Z5278 u20 20) u38 38) u84 84) u102 102) u106 106)
  have good : Claims4 f s30345 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,(R (R Z5708 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u104 Z2074 104),(R Z6551 u108 108),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u122 Z3013 122),(R (R Z7284 u82 82) u108 108),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u65 Z238 65),Z5115,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1286 u81 81),Z5982,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2340,Z6744,Z2340,Z2340⟩,⟨(R u122 Z3214 122),(R Z7679 u108 108),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5248 u20 20) u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1494 u94 94),Z6136,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2568 113),(R Z6917 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3353⟩,⟨⟨(R u79 Z745 79),Z5376,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1800,Z6336,Z1800,Z1800⟩,⟨Z2783,(R Z7119 u94 94),Z2783,Z2783⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),(R (R Z5755 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6591,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3057 127),Z7359,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),Z5151,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1317,Z6022,Z1317,Z1317⟩,⟨(R u42 Z2367 42),Z6815,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3249 127),(R Z7720 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z5271 u20 20) u84 84),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1512,(R Z6182 u82 82),Z1512,Z1512⟩,⟨(R u113 Z2634 113),(R Z6976 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3452⟩,⟨⟨(R u15 Z767 15),Z5414,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1828,(R Z6432 u108 108),Z1828,Z1828⟩,⟨(R u127 Z2837 127),Z7159,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4870 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1217 88),(R (R Z5804 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2214,Z6663,Z2214,Z2214⟩,⟨Z3106,(R Z7567 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z5197 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1377,(R Z6062 u70 70),Z1377,Z1377⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6836 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z7764,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5301 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6215 u82 82) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2694,(R Z7007 u70 70),Z2694,Z2694⟩,Z3522⟩,⟨⟨(R Z889 u17 17),Z5547,(R Z889 u17 17),(R Z889 u17 17)⟩,⟨Z1887,(R Z6476 u108 108),Z1887,Z1887⟩,⟨Z2886,(R Z7200 u82 82),Z2886,Z2886⟩,Z3742⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5071 u20 20) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1242,Z5864,Z1242,Z1242⟩,⟨(R u42 Z2253 42),(R (R Z6714 u70 70) u82 82),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3153 127),(R Z7639 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,(R (R Z5224 u20 20) u84 84),Z459,Z459⟩,⟨(R u76 Z1423 76),(R Z6090 u70 70),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2518 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z719 u70 70),Z5332,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),Z6270,(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2738 113),Z7055,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3575⟩,⟨⟨(R Z1046 u17 17),Z5652,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2001 u40 40),(R Z6518 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z7242 u82 82) u94 94),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1084,Z5716,Z1084,Z1084⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6558,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u122 (R Z3017 u106 106) 122),(R Z7321 u94 94),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨Z258,Z5132,Z258,Z258⟩,⟨Z1290,Z5991,Z1290,Z1290⟩,⟨Z2345,(R (R Z6753 u82 82) u94 94),Z2345,Z2345⟩,⟨(R Z3227 u94 94),(R Z7688 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5256 u20 20) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R Z6150 u108 108),Z1499,Z1499⟩,⟨(R u113 Z2573 113),(R (R Z6935 u70 70) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3375⟩,⟨⟨(R u79 Z749 79),(R (R Z5382 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,Z6402,Z1810,Z1810⟩,⟨Z2797,(R Z7124 u94 94),Z2797,Z2797⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1161 88),(R (R Z5759 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2140 42),(R Z6610 u108 108),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3068,(R Z7423 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5159 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z6032 u70 70),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2384,Z6821,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z7727 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z5276 u20 20) u84 84),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1516,(R (R Z6190 u82 82) u94 94),Z1516,Z1516⟩,⟨Z2647,(R Z6980 u70 70),Z2647,Z2647⟩,Z3460⟩,⟨⟨(R u79 Z787 79),Z5522,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1838,Z6442,Z1838,Z1838⟩,⟨(R u127 Z2847 127),(R Z7164 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4875 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1224 88),(R (R Z5809 u38 38) u102 102),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2235,(R Z6674 u108 108),Z2235,Z2235⟩,⟨Z3115,(R (R Z7583 u94 94) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5202 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R Z6068 u70 70),Z1388,Z1388⟩,⟨Z2454,(R Z6843 u108 108),Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R Z7789 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R (R Z5308 u20 20) u84 84),Z671,Z671⟩,⟨Z1606,(R Z6222 u82 82),Z1606,Z1606⟩,⟨(R Z2698 u84 84),(R (R Z7029 u70 70) u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3539⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5554 u38 38) u102 102),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6494 u94 94),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u104 Z2897 104),(R Z7224 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5077,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1256 u17 17),Z5915,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z2267 u12 12),(R Z6721 u70 70),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3164 127),Z7644,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z5231 u20 20) u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1433,(R Z6095 u70 70),Z1433,Z1433⟩,⟨(R u113 Z2527 113),(R Z6891 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3316⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5341,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z6280,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2745 113),Z7097,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3589⟩,⟨⟨Z1053,Z5660,Z1053,Z1053⟩,⟨(R u104 Z2007 104),(R Z6526 u94 94),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),(R (R Z7246 u82 82) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1094,(R (R Z5724 u38 38) u102 102),Z1094,Z1094⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6563,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u63 Z3025 63),Z7333,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z271 u38 38),Z5137,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1296,Z5996,Z1296,Z1296⟩,⟨Z2351,(R Z6761 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3235 63),(R Z7694 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5262 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1504,Z6156,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z6942 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3392⟩,⟨⟨(R u79 Z753 79),(R (R Z5387 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u97 97),Z6410,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2803 u102 102),Z7131,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4772 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1168,Z5775,Z1168,Z1168⟩,⟨(R u42 Z2147 42),Z6618,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z3092 u58 58),(R Z7440 u94 94),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z349,Z5166,Z349,Z349⟩,⟨Z1356,(R Z6040 u70 70),Z1356,Z1356⟩,⟨(R Z2397 u106 106),Z6826,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3257 127),Z7739,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1520,(R Z6196 u82 82),Z1520,Z1520⟩,⟨(R Z2670 u20 20),(R (R Z6988 u70 70) u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3493⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5531,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z1851 104),Z6454,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2855,(R Z7186 u82 82),Z2855,Z2855⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5061 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5813 u38 38) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2240 u108 108),(R Z6680 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7592 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5206 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z6079 u70 70),Z1393,Z1393⟩,⟨(R Z2479 u40 40),(R Z6851 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3273 63),(R Z7835 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z690,Z5314,Z690,Z690⟩,⟨(R Z1630 u24 24),Z6234,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R Z7040 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩,⟨⟨Z962,Z5573,Z962,Z962⟩,⟨Z1913,(R Z6500 u94 94),Z1913,Z1913⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7232 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3762⟩⟩,⟨⟨⟨Z194,Z5087,Z194,Z194⟩,⟨Z1262,Z5958,Z1262,Z1262⟩,⟨Z2326,(R Z6728 u70 70),Z2326,Z2326⟩,⟨Z3177,Z7649,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5236 u20 20) u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1447,Z6106,Z1447,Z1447⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z6905 u70 70) u82 82),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3320⟩,⟨⟨(R u15 Z731 15),Z5362,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u33 33),Z6298,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2757,Z7108,Z2757,Z2757⟩,Z3602⟩,⟨⟨Z1063,(R (R Z5672 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2029,Z6535,Z2029,Z2029⟩,⟨(R u122 Z2992 122),(R Z7254 u82 82),(R u122 Z2992 122),(R u122 Z2992 122)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3880,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),Z5749,(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨Z2128,(R Z6583 u108 108),Z2128,Z2128⟩,⟨(R u127 Z3049 127),(R Z7347 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z5145,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,(R Z6012 u108 108),Z1305,Z1305⟩,⟨Z2358,(R Z6782 u94 94),Z2358,Z2358⟩,⟨(R u63 Z3242 63),(R Z7702 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5266 u20 20) u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1508,Z6163,Z1508,Z1508⟩,⟨(R u113 Z2623 113),(R Z6968 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3399⟩,⟨⟨(R u15 Z760 15),Z5393,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,Z6416,Z1821,Z1821⟩,⟨(R u63 Z2814 63),Z7135,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3663⟩⟩,⟨⟨⟨Z88,(R (R Z4817 u38 38) u102 102),Z88,Z88⟩,⟨(R u88 Z1210 88),(R (R Z5792 u38 38) u102 102),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6655 u108 108),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨Z3096,Z7451,Z3096,Z3096⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5193 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,(R Z6054 u70 70),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6831 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),Z7757,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5290 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2681,(R (R Z6996 u70 70) u108 108),Z2681,Z2681⟩,Z3501⟩,⟨⟨(R (R Z885 u17 17) u20 20),Z5539,(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨Z1860,Z6462,Z1860,Z1860⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7193 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R (R Z5067 u20 20) u84 84),Z141,Z141⟩,⟨Z1235,Z5827,Z1235,Z1235⟩,⟨(R u42 Z2245 42),Z6692,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3138 63),Z7630,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R (R Z6084 u70 70) u108 108),Z1401,Z1401⟩,⟨(R u49 Z2510 49),(R Z6874 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z695,Z5328,Z695,Z695⟩,⟨(R Z1655 u94 94),Z6254,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2727 113),(R Z7047 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5596,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6512 u94 94),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7236 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5106 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R Z5963 u82 82),Z1273,Z1273⟩,⟨Z2330,Z6736,Z2330,Z2330⟩,⟨(R Z3203 u58 58),(R Z7662 u108 108),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5243 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1490,Z6130,Z1490,Z1490⟩,⟨(R u49 Z2545 49),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3326⟩,⟨⟨(R u15 Z741 15),Z5371,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1796,Z6310,Z1796,Z1796⟩,⟨(R Z2777 u38 38),Z7114,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3616⟩,⟨⟨(R Z1071 u81 81),Z5681,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 Z2064 104),Z6540,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u122 Z3004 122),(R Z7263 u82 82),(R u122 Z3004 122),(R u122 Z3004 122)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1081,Z5711,Z1081,Z1081⟩,⟨(R u104 Z2075 104),(R Z6552 u108 108),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R (R Z7285 u82 82) u108 108),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u65 Z239 65),Z5127,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1287 u81 81),(R Z5986 u94 94),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,Z6745,Z2342,Z2342⟩,⟨(R u122 Z3215 122),(R Z7680 u108 108),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R (R Z5249 u20 20) u38 38) u84 84) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1495 u94 94),Z6139,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6921 u70 70) u94 94),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3357⟩,⟨⟨(R u79 Z746 79),Z5377,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1801,Z6338,Z1801,Z1801⟩,⟨Z2788,(R Z7120 u94 94),Z2788,Z2788⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1156 88),(R (R Z5756 u38 38) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2135 u97 97),Z6592,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3061 127),Z7360,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),Z5153,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u122 Z1318 122),Z6024,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R Z2372 u38 38),(R Z6818 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3250 127),(R (R Z7723 u94 94) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5272 u20 20) u84 84),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1513,(R Z6184 u82 82),Z1513,Z1513⟩,⟨(R u113 Z2635 113),(R (R Z6977 u70 70) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3455⟩,⟨⟨(R u15 Z768 15),Z5484,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1832,Z6434,Z1832,Z1832⟩,⟨(R u127 Z2840 127),Z7160,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4871 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R (R Z5805 u38 38) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2229,Z6664,Z2229,Z2229⟩,⟨(R u122 Z3108 122),Z7568,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5198 u20 20) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1382,(R Z6063 u70 70),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6837 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z7766,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5302 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6216 u82 82) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2695 u84 84),(R (R Z7022 u70 70) u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3524⟩,⟨⟨Z917,Z5550,Z917,Z917⟩,⟨(R (R Z1892 u33 33) u38 38),Z6482,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u88 Z2889 88),(R Z7215 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3747⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5072 u20 20) u84 84),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1247,Z5869,Z1247,Z1247⟩,⟨(R u42 Z2254 42),(R Z6716 u70 70),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3154 127),(R Z7640 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z5225 u20 20) u84 84),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u76 Z1426 76),(R Z6091 u70 70),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6886 u70 70),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z720 u94 94),Z5336,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),Z6272,(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2739 113),(R Z7057 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3577⟩,⟨⟨(R Z1048 u17 17),Z5653,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2002 u40 40),(R Z6520 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3866,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1085,(R (R Z5719 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6559,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3018,Z7322,Z3018,Z3018⟩⟩,⟨⟨Z261,Z5134,Z261,Z261⟩,⟨Z1291,Z5992,Z1291,Z1291⟩,⟨Z2347,(R Z6754 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R Z7691 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5257 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R Z6151 u108 108),Z1501,Z1501⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6936 u70 70),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3376⟩,⟨⟨(R u79 Z750 79),(R (R Z5384 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u97 97),Z6404,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2800 u102 102),(R Z7125 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4768 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1162 88),(R (R Z5760 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2141 42),(R Z6611 u108 108),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3071,Z7424,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5160 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R (R Z6034 u70 70) u82 82),Z1341,Z1341⟩,⟨Z2390,Z6823,Z2390,Z2390⟩,⟨(R u127 Z3254 127),(R Z7730 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102),Z618,Z618⟩,⟨Z1517,(R (R Z6192 u82 82) u94 94),Z1517,Z1517⟩,⟨Z2652,(R (R Z6982 u70 70) u94 94),Z2652,Z2652⟩,Z3488⟩,⟨⟨(R u79 Z788 79),(R (R Z5523 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1845 104),Z6444,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2849 127),(R Z7165 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5057 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1228 88),(R (R Z5810 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2236 u108 108),(R Z6675 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3122 u108 108),(R Z7584 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5203 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z6070 u70 70),Z1389,Z1389⟩,⟨(R Z2476 u40 40),Z6845,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3270 63),Z7794,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z686,(R (R Z5309 u20 20) u84 84),Z686,Z686⟩,⟨(R Z1627 u24 24),(R Z6224 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2699 u84 84),(R Z7031 u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3540⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z5556 u38 38) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z1897 u33 33),(R Z6495 u94 94),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u88 Z2898 88),(R (R Z7227 u82 82) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3759⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5078,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1257 u17 17),(R Z5954 u70 70),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2295,(R Z6722 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z7646,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5232 u20 20) u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1436 76),(R Z6102 u82 82),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2530 113),(R (R Z6896 u70 70) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3317⟩,⟨⟨(R u15 Z726 15),Z5352,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z6282,Z1765,Z1765⟩,⟨Z2750,(R Z7102 u108 108),Z2750,Z2750⟩,Z3591⟩,⟨⟨Z1057,Z5661,Z1057,Z1057⟩,⟨(R u104 Z2009 104),(R Z6527 u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z7248 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z5739,Z1095,Z1095⟩,⟨(R u42 Z2084 42),Z6564,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3031 63),(R Z7338 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z272 u38 38),Z5138,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1299,Z5998,Z1299,Z1299⟩,⟨Z2352,(R Z6762 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R Z7695 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5263 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1505,Z6158,Z1505,Z1505⟩,⟨(R u49 Z2610 49),(R Z6943 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3393⟩,⟨⟨(R u79 Z754 79),(R (R Z5388 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1817 u97 97),Z6411,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2804 u102 102),(R Z7132 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1171,Z5779,Z1171,Z1171⟩,⟨(R u42 Z2149 42),Z6620,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z3093 u58 58),(R Z7441 u94 94),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z353,Z5189,Z353,Z353⟩,⟨Z1364,(R Z6042 u70 70),Z1364,Z1364⟩,⟨(R Z2398 u102 102),Z6827,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3258 127),Z7745,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1524,(R Z6198 u82 82),Z1524,Z1524⟩,⟨(R Z2671 u20 20),(R (R Z6989 u70 70) u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3495⟩,⟨⟨(R u79 Z792 79),Z5532,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1854,Z6455,Z1854,Z1854⟩,⟨Z2859,(R Z7190 u82 82),Z2859,Z2859⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5062 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1232 88),(R (R Z5814 u38 38) u102 102),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2241,(R Z6682 u108 108),Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z7594,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5207 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z6080 u70 70),Z1394,Z1394⟩,⟨(R u104 Z2494 104),Z6853,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3274 63),(R Z7843 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z691,Z5316,Z691,Z691⟩,⟨(R Z1631 u24 24),Z6242,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2713 49),(R Z7041 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3557⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5583,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1917,(R Z6503 u94 94),Z1917,Z1917⟩,⟨(R u104 Z2902 104),(R (R Z7233 u82 82) u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5103,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1264,Z5959,Z1264,Z1264⟩,⟨Z2327,(R Z6729 u70 70),Z2327,Z2327⟩,⟨Z3197,Z7650,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5237 u20 20) u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1452,Z6112,Z1452,Z1452⟩,⟨Z2541,(R (R (R Z6906 u70 70) u82 82) u94 94),Z2541,Z2541⟩,Z3321⟩,⟨⟨(R u15 Z732 15),Z5363,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u33 33),Z6300,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2764,Z7109,Z2764,Z2764⟩,Z3613⟩,⟨⟨Z1064,(R (R Z5674 u38 38) u102 102),Z1064,Z1064⟩,⟨(R u104 Z2061 104),Z6536,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 Z2995 122),(R Z7255 u82 82),(R u122 Z2995 122),(R u122 Z2995 122)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z1129,Z5751,Z1129,Z1129⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6584 u108 108),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3050 127),(R (R Z7348 u94 94) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z5146,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1311 u58 58),Z6016,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u42 Z2360 42),Z6791,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3244 63),(R (R Z7707 u94 94) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5267 u20 20) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1509,Z6164,Z1509,Z1509⟩,⟨(R u113 Z2624 113),(R (R Z6971 u70 70) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3417⟩,⟨⟨(R u15 Z761 15),Z5404,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,⟨(R u63 Z2815 63),(R Z7140 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4850 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1211 88),(R (R Z5795 u38 38) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2189,(R Z6656 u108 108),Z2189,Z2189⟩,⟨(R Z3097 u58 58),Z7459,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5194 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1371,(R Z6055 u70 70),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6833 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),(R Z7759 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5298 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2684,(R Z6998 u70 70),Z2684,Z2684⟩,Z3505⟩,⟨⟨(R (R Z886 u17 17) u20 20),Z5541,(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨(R u104 Z1863 104),Z6470,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7197 u82 82) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3730⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5068 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1236,Z5828,Z1236,Z1236⟩,⟨Z2247,Z6702,Z2247,Z2247⟩,⟨(R u63 Z3140 63),(R Z7633 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5220 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,(R Z6086 u70 70),Z1407,Z1407⟩,⟨(R u49 Z2511 49),(R Z6875 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z704,Z5329,Z704,Z704⟩,⟨Z1712,Z6255,Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R (R Z7048 u82 82) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3563⟩,⟨⟨(R Z969 u81 81),Z5597,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z6514 u94 94) u108 108),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2912,(R (R Z7238 u82 82) u94 94),Z2912,Z2912⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5111,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1282 u81 81),(R Z5964 u82 82),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2331,(R Z6737 u94 94),Z2331,Z2331⟩,⟨(R u122 Z3208 122),(R Z7673 u108 108),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5245 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,Z6131,Z1491,Z1491⟩,⟨(R u49 Z2547 49),(R (R Z6913 u70 70) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3327⟩,⟨⟨(R u79 Z742 79),Z5372,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1797,Z6311,Z1797,Z1797⟩,⟨(R Z2778 u38 38),Z7115,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3617⟩,⟨⟨(R Z1072 u81 81),Z5704,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 Z2065 104),Z6546,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u122 Z3006 122),(R (R Z7267 u82 82) u108 108),(R u122 Z3006 122),(R u122 Z3006 122)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1082,Z5712,Z1082,Z1082⟩,⟨(R u104 Z2076 104),Z6555,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z7290 u82 82),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R Z244 u70 70),Z5128,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1288,(R Z5987 u94 94),Z1288,Z1288⟩,⟨Z2343,(R Z6749 u82 82),Z2343,Z2343⟩,⟨Z3217,Z7683,Z3217,Z3217⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5254 u20 20) u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1496 u94 94),Z6147,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2570 113),(R Z6930 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3359⟩,⟨⟨(R u79 Z747 79),Z5378,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,Z6340,Z1808,Z1808⟩,⟨Z2790,(R Z7122 u94 94),Z2790,Z2790⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4759 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1158 88),(R (R Z5757 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2137 42),Z6596,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3062 127),Z7368,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),Z5156,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u122 Z1324 122),(R Z6030 u70 70),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2377,Z6819,Z2377,Z2377⟩,⟨(R u127 Z3251 127),(R (R Z7724 u94 94) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5273 u20 20) u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1514,(R Z6186 u82 82),Z1514,Z1514⟩,⟨(R u113 Z2636 113),(R Z6978 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3456⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5512 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1833,Z6436,Z1833,Z1833⟩,⟨(R u127 Z2841 127),Z7161,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4872 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1222 88),(R (R Z5806 u38 38) u102 102),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2230,Z6667,Z2230,Z2230⟩,⟨(R u122 Z3110 122),Z7572,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z406,(R (R (R (R Z5199 u20 20) u38 38) u84 84) u102 102),Z406,Z406⟩,⟨Z1383,(R Z6064 u70 70),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6839,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7787 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5303 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2696 u84 84),(R (R Z7027 u70 70) u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3536⟩,⟨⟨Z934,(R (R Z5551 u38 38) u102 102),Z934,Z934⟩,⟨(R (R Z1893 u33 33) u38 38),Z6486,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u88 Z2892 88),(R (R Z7216 u82 82) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3749⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5074,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1248,Z5870,Z1248,Z1248⟩,⟨(R u42 Z2256 42),(R Z6719 u70 70),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3162 127),(R Z7641 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u42 Z469 42),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u102 102),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u76 Z1430 76),(R Z6092 u70 70),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2525 113),(R Z6889 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5337,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6274 u108 108),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2743 113),Z7070,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3579⟩,⟨⟨Z1051,(R (R Z5654 u38 38) u102 102),Z1051,Z1051⟩,⟨(R u104 Z2004 104),(R Z6522 u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7244 u82 82) u94 94),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1086,(R (R Z5722 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6560,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3019 63),(R Z7327 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z268,Z5135,Z268,Z268⟩,⟨Z1293,Z5994,Z1293,Z1293⟩,⟨Z2348,(R Z6755 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R (R Z7692 u94 94) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5258 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1502,(R Z6152 u108 108),Z1502,Z1502⟩,⟨Z2594,(R Z6937 u70 70),Z2594,Z2594⟩,Z3378⟩,⟨⟨(R u79 Z751 79),(R (R Z5385 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u97 97),(R Z6406 u94 94),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2801,(R Z7126 u94 94),Z2801,Z2801⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4770 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1165 88),Z5762,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2143 42),(R Z6612 u108 108),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3079,(R Z7429 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5161 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R (R Z6036 u70 70) u82 82),Z1343,Z1343⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6824 u108 108),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3255 127),(R Z7736 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,(R Z6194 u82 82),Z1518,Z1518⟩,⟨Z2658,(R (R Z6983 u70 70) u94 94),Z2658,Z2658⟩,Z3489⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5528,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1848,(R Z6450 u94 94),Z1848,Z1848⟩,⟨(R u127 Z2850 127),(R Z7176 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5059 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5811 u38 38) u102 102),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2237 u108 108),(R Z6676 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R Z7585 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5204 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z6071 u70 70),Z1390,Z1390⟩,⟨Z2477,Z6846,Z2477,Z2477⟩,⟨(R u63 Z3271 63),(R Z7808 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z688,(R (R Z5312 u20 20) u84 84),Z688,Z688⟩,⟨(R Z1628 u24 24),(R Z6226 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,(R Z7034 u70 70),Z2700,Z2700⟩,Z3542⟩,⟨⟨Z960,(R (R Z5557 u38 38) u102 102),Z960,Z960⟩,⟨Z1911,(R Z6498 u94 94),Z1911,Z1911⟩,⟨(R u104 Z2899 104),(R Z7228 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3760⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5079 u38 38) u102 102),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1259 u17 17),(R Z5955 u70 70),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2300,(R (R Z6726 u70 70) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R Z7647 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z5234 u20 20) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1439 76),(R Z6103 u82 82),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2531 113),(R (R Z6901 u70 70) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3318⟩,⟨⟨(R u15 Z728 15),(R (R Z5354 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,Z6286,Z1770,Z1770⟩,⟨Z2753,Z7104,Z2753,Z2753⟩,Z3595⟩,⟨⟨Z1058,Z5662,Z1058,Z1058⟩,⟨(R u104 Z2010 104),(R Z6528 u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R Z7251 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1096,Z5741,Z1096,Z1096⟩,⟨(R u42 Z2086 42),Z6579,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3037 63),(R Z7343 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z5139 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1300,Z6008,Z1300,Z1300⟩,⟨(R u42 Z2354 42),(R Z6768 u94 94),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3239 63),(R (R Z7700 u94 94) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5264 u20 20) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1506,Z6159,Z1506,Z1506⟩,⟨(R u113 Z2621 113),(R Z6944 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3395⟩,⟨⟨(R u79 Z757 79),(R (R Z5389 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1818,Z6412,Z1818,Z1818⟩,⟨(R Z2805 u102 102),Z7133,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4780 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R (R Z5790 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u42 Z2151 42),Z6624,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3094 u58 58),(R Z7442 u94 94),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z354,Z5191,Z354,Z354⟩,⟨Z1366,(R Z6043 u70 70),Z1366,Z1366⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6829 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3259 127),(R Z7754 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1526,(R Z6199 u82 82),Z1526,Z1526⟩,⟨Z2678,(R (R Z6990 u70 70) u94 94),Z2678,Z2678⟩,Z3496⟩,⟨⟨(R u79 Z793 79),(R (R Z5533 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1856 104),Z6456,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2860,(R (R Z7191 u82 82) u94 94),Z2860,Z2860⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5063 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5815 u38 38) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 Z2243 42),(R Z6683 u108 108),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3136 63),(R Z7623 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5208 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z6082 u70 70) u108 108),Z1395,Z1395⟩,⟨(R u104 Z2495 104),Z6854,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3291 127),(R Z7846 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z693,(R (R Z5318 u38 38) u102 102),Z693,Z693⟩,⟨(R u88 Z1649 88),Z6244,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2718 49),(R (R Z7042 u82 82) u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3559⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5587,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6504 u94 94),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u88 Z2903 88),(R Z7234 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5104,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1265,Z5960,Z1265,Z1265⟩,⟨Z2328,(R Z6731 u82 82),Z2328,Z2328⟩,⟨(R Z3200 u58 58),(R Z7655 u108 108),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1470,Z6124,Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3324⟩,⟨⟨(R u15 Z734 15),(R (R Z5364 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1789 u33 33),Z6302,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2768,Z7112,Z2768,Z2768⟩,Z3614⟩,⟨⟨Z1065,(R (R Z5676 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u104 Z2062 104),Z6538,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u122 Z2998 122),(R (R Z7260 u82 82) u108 108),(R u122 Z2998 122),(R u122 Z2998 122)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1151 u24 24),Z5752,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6588,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3051 127),(R Z7350 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),Z5147,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1312 u58 58),Z6018,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u42 Z2361 42),Z6806,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3247 63),(R Z7709 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R (R Z5268 u20 20) u38 38) u84 84) u102 102),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1510,(R Z6170 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R Z6972 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3418⟩,⟨⟨(R u15 Z762 15),Z5406,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1826,(R Z6430 u108 108),Z1826,Z1826⟩,⟨(R u63 Z2826 63),Z7142,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4855,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1212 88),(R (R Z5802 u38 38) u102 102),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2191,Z6660,Z2191,Z2191⟩,⟨(R u122 Z3099 122),(R Z7481 u108 108),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5195 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1375,(R (R Z6058 u70 70) u94 94),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6834 u94 94) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7760 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5299 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2687,(R (R Z7004 u70 70) u108 108),Z2687,Z2687⟩,Z3517⟩,⟨⟨(R (R Z887 u17 17) u20 20),(R (R Z5542 u38 38) u102 102),(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨(R Z1868 u108 108),(R Z6473 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7198 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3733⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5069 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1238,Z5853,Z1238,Z1238⟩,⟨Z2248,Z6704,Z2248,Z2248⟩,⟨(R u127 Z3151 127),(R Z7637 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5222 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z6087 u70 70),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u49 Z2514 49),(R Z6876 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z710,Z5330,Z710,Z710⟩,⟨(R u42 Z1726 42),Z6256,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2732 113),(R Z7050 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3566⟩,⟨⟨Z1023,Z5598,Z1023,Z1023⟩,⟨(R Z1923 u97 97),(R (R Z6515 u94 94) u108 108),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2932 49),(R (R Z7239 u82 82) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5112,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1283 u81 81),Z5970,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2338,Z6738,Z2338,Z2338⟩,⟨(R u122 Z3209 122),Z7674,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5246 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,Z6132,Z1492,Z1492⟩,⟨(R u49 Z2548 49),(R (R Z6914 u70 70) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3351⟩,⟨⟨(R u79 Z743 79),(R (R Z5373 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1798,Z6316,Z1798,Z1798⟩,⟨(R Z2779 u38 38),Z7116,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3618⟩,⟨⟨(R Z1074 u81 81),Z5706,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 Z2066 104),Z6547,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u122 Z3009 122),(R (R Z7278 u82 82) u108 108),(R u122 Z3009 122),(R u122 Z3009 122)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1083,Z5715,Z1083,Z1083⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6556,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u122 (R Z3016 u106 106) 122),Z7305,(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨Z249,(R (R Z5129 u38 38) u102 102),Z249,Z249⟩,⟨Z1289,Z5990,Z1289,Z1289⟩,⟨Z2344,(R Z6752 u82 82),Z2344,Z2344⟩,⟨(R u122 Z3220 122),Z7685,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5255 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),Z6148,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6934 u70 70),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3372⟩,⟨⟨(R u79 Z748 79),Z5380,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,Z6344,Z1809,Z1809⟩,⟨Z2794,(R (R Z7123 u94 94) u108 108),Z2794,Z2794⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1159 88),(R (R Z5758 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2138 42),Z6608,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3063 127),(R Z7388 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5157 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u122 Z1330 122),(R Z6031 u70 70),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2378,Z6820,Z2378,Z2378⟩,⟨(R u127 Z3252 127),(R (R Z7725 u94 94) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z5275 u20 20) u84 84),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1515,(R Z6188 u82 82),Z1515,Z1515⟩,⟨Z2645,(R Z6979 u70 70),Z2645,Z2645⟩,Z3458⟩,⟨⟨(R u79 Z786 79),Z5521,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1834,Z6438,Z1834,Z1834⟩,⟨(R u127 Z2846 127),(R Z7163 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4874 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1223 88),(R (R Z5807 u38 38) u102 102),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2231,Z6668,Z2231,Z2231⟩,⟨(R u122 Z3112 122),(R Z7578 u94 94),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5200 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R Z6067 u70 70),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6840,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7788 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,(R (R Z5307 u20 20) u84 84),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2697 u84 84),(R (R Z7028 u70 70) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3538⟩,⟨⟨Z935,(R (R Z5553 u38 38) u102 102),Z935,Z935⟩,⟨(R (R Z1894 u33 33) u38 38),Z6488,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7222 u82 82) u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5076,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1254,Z5872,Z1254,Z1254⟩,⟨Z2259,(R (R Z6720 u70 70) u94 94),Z2259,Z2259⟩,⟨(R u127 Z3163 127),Z7643,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z5229 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u76 Z1432 76),(R Z6094 u70 70),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2526 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5339,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6276 u108 108),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2744 113),(R Z7071 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3585⟩,⟨⟨Z1052,Z5659,Z1052,Z1052⟩,⟨(R u104 Z2006 104),(R Z6524 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R (R Z7245 u82 82) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,(R (R Z5723 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u104 Z2081 104),Z6562,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3024 63),(R Z7332 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z270 u38 38),Z5136,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1294,Z5995,Z1294,Z1294⟩,⟨(R u42 Z2349 42),(R (R Z6759 u82 82) u108 108),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3234 63),(R Z7693 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z6155,Z1503,Z1503⟩,⟨(R u49 Z2597 49),(R (R Z6941 u70 70) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3380⟩,⟨⟨(R u79 Z752 79),(R (R Z5386 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u97 97),(R Z6408 u94 94),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2802 u102 102),Z7128,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4771 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,Z5774,Z1167,Z1167⟩,⟨(R u42 Z2145 42),Z6616,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3091,(R (R Z7439 u94 94) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5164 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1345,(R Z6038 u70 70),Z1345,Z1345⟩,⟨(R (R Z2396 u102 102) u106 106),Z6825,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),Z7738,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R Z6195 u82 82),Z1519,Z1519⟩,⟨Z2664,(R (R (R Z6987 u70 70) u94 94) u108 108),Z2664,Z2664⟩,Z3491⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5529,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z1850 104),(R Z6452 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2852 127),(R (R Z7177 u82 82) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5060 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5812 u38 38) u102 102),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2238 u108 108),(R Z6679 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3125 63),Z7591,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5205 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R Z6078 u70 70),Z1392,Z1392⟩,⟨(R Z2478 u40 40),Z6848,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R Z7809 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z689,Z5313,Z689,Z689⟩,⟨Z1629,(R Z6228 u82 82),Z1629,Z1629⟩,⟨(R u49 Z2706 49),(R Z7038 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3543⟩,⟨⟨Z961,(R (R Z5558 u38 38) u102 102),Z961,Z961⟩,⟨Z1912,(R Z6499 u94 94),Z1912,Z1912⟩,⟨(R u88 Z2900 88),(R Z7230 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3761⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5084,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1260 u17 17),(R Z5956 u70 70),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2318,(R Z6727 u70 70),Z2318,Z2318⟩,⟨Z3175,Z7648,Z3175,Z3175⟩⟩,⟨⟨Z491,(R (R Z5235 u20 20) u84 84),Z491,Z491⟩,⟨(R Z1442 u84 84),(R Z6104 u82 82),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),(R (R Z6902 u70 70) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3319⟩,⟨⟨(R u15 Z730 15),Z5359,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u33 33),Z6288,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2755,(R Z7107 u94 94),Z2755,Z2755⟩,Z3596⟩,⟨⟨Z1059,(R (R Z5663 u38 38) u102 102),Z1059,Z1059⟩,⟨(R u104 Z2013 104),Z6534,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2958 113),(R (R Z7252 u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1106 88),Z5747,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2109 u33 33),Z6580,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3045 127),(R Z7344 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z305 15),Z5144,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1302,(R Z6011 u108 108),Z1302,Z1302⟩,⟨(R u42 Z2355 42),Z6781,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3241 63),(R Z7701 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5265 u20 20) u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1507,Z6160,Z1507,Z1507⟩,⟨(R u113 Z2622 113),(R (R Z6960 u70 70) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3397⟩,⟨⟨Z758,Z5392,Z758,Z758⟩,⟨Z1820,Z6414,Z1820,Z1820⟩,⟨Z2806,Z7134,Z2806,Z2806⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4790 u38 38) u102 102),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1181,(R (R Z5791 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u42 Z2154 42),(R Z6654 u108 108),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3095 u58 58),Z7450,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5192,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1369,(R Z6050 u70 70),Z1369,Z1369⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6830 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),Z7755,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,(R Z6200 u82 82),Z1553,Z1553⟩,⟨Z2679,(R Z6992 u70 70),Z2679,Z2679⟩,Z3498⟩,⟨⟨(R u79 Z794 79),Z5538,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1857 104),Z6458,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2870,(R Z7192 u82 82),Z2870,Z2870⟩,Z3721⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102),Z139,Z139⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5823,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u42 Z2244 42),(R Z6684 u108 108),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3137 63),(R Z7624 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5212 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R (R Z6083 u70 70) u108 108),Z1398,Z1398⟩,⟨(R Z2503 u108 108),Z6860,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3292 127)⟩,⟨⟨Z694,Z5327,Z694,Z694⟩,⟨(R u88 Z1650 88),(R Z6250 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2719 49),(R Z7043 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5589 u38 38) u102 102),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6510 u94 94),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7235 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5105,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1268,(R Z5962 u82 82),Z1268,Z1268⟩,⟨Z2329,Z6735,Z2329,Z2329⟩,⟨Z3201,Z7657,Z3201,Z3201⟩⟩,⟨⟨Z502,(R (R Z5241 u20 20) u84 84),Z502,Z502⟩,⟨Z1471,(R Z6128 u94 94),Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R (R Z6908 u70 70) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3325⟩,⟨⟨(R u15 Z735 15),Z5369,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1791 u33 33),(R Z6308 u94 94),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2776 u38 38),(R Z7113 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3615⟩,⟨⟨(R Z1070 u81 81),(R (R Z5679 u38 38) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 Z2063 104),Z6539,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u122 Z3002 122),(R Z7262 u82 82),(R u122 Z3002 122),(R u122 Z3002 122)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),(R (R Z5753 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6590,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3056 127),(R Z7351 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5148 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1314 u58 58),Z6019,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2364,(R Z6807 u94 94),Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R (R Z7718 u94 94) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z5269 u20 20) u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1511,(R Z6176 u82 82),Z1511,Z1511⟩,⟨(R u113 Z2633 113),(R Z6973 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3451⟩,⟨⟨(R u15 Z766 15),Z5413,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1827,(R Z6431 u108 108),Z1827,Z1827⟩,⟨(R u127 Z2834 127),(R Z7158 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4859 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1216 88),(R (R Z5803 u38 38) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2212,Z6662,Z2212,Z2212⟩,⟨(R u122 Z3101 122),Z7486,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5196 u20 20) u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1376,(R (R Z6060 u70 70) u94 94),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6835 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R Z7761 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5300 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6214 u82 82) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2690,(R Z7006 u70 70),Z2690,Z2690⟩,Z3521⟩,⟨⟨(R (R Z888 u17 17) u20 20),Z5545,(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z1871,(R Z6474 u108 108),Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7199 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3735⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5070 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1239,Z5858,Z1239,Z1239⟩,⟨Z2250,(R Z6713 u70 70),Z2250,Z2250⟩,⟨(R u127 Z3152 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,(R (R Z5223 u20 20) u84 84),Z455,Z455⟩,⟨Z1421,(R Z6088 u70 70),Z1421,Z1421⟩,⟨(R u49 Z2515 49),Z6881,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5331 u38 38) u102 102),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6260,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u113 Z2733 113),(R Z7051 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3572⟩,⟨⟨(R Z1044 u17 17),Z5639,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1977,(R (R Z6516 u94 94) u108 108),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z7240 u82 82) u94 94),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5114,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1285 u81 81),Z5978,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2339,Z6739,Z2339,Z2339⟩,⟨Z3211,(R Z7678 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5247 u20 20) u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1493,Z6135,Z1493,Z1493⟩,⟨(R u49 Z2551 49),(R (R Z6915 u70 70) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3352⟩,⟨⟨(R u79 Z744 79),Z5374,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,(R Z6330 u108 108),Z1799,Z1799⟩,⟨Z2781,(R Z7118 u94 94),Z2781,Z2781⟩,Z3619⟩,⟨⟨(R Z1075 u81 81),Z5707,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2073 104),Z6548,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R (R Z7283 u82 82) u108 108),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30345 ok30345)
