import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s37746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 765686706262540296) (lf 57349)) (node (lf 127005875298439) (lf 981891933230809140) (lf 8117540278809540624454) (lf 127005875298439)) (node (lf 1941725) (lf 14630469696) (lf 1941725) (lf 1941725)) (node (lf 1117024664621449416) (lf 76972189450252) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1138699) (lf 3473729) (lf 7305676342096147333132) (lf 1138699)) (node (lf 16107536528) (lf 85771570872336) (lf 16107536528) (lf 16107536528)) (node (lf 64327672045589) (lf 7896107278036934131756) (lf 64327672045589) (lf 64327672045589)) (node (lf 1657395039200706664) (lf 127558314950676) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1812111379) (lf 3178861) (lf 1098993765584617492) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 119857237147676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 9298140896832749518900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130743) (lf 860288695306485802) (lf 16712130743) (lf 16712130743))) (node (node (lf 6241361941) (lf 963877533110681628) (lf 8117369124431514189862) (lf 6241361941)) (node (lf 1728707) (lf 9150548916650155622428) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 8265105228598277226574) (lf 1876163) (lf 1876163)) (node (lf 68727732019293) (lf 1062960575552520266) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1204363) (lf 3277077) (lf 7969795155348894924808) (lf 1204363)) (node (lf 129205167038635) (lf 927843788759089210) (lf 8707836095766389784658) (lf 129205167038635)) (node (lf 1695945) (lf 131955220676686) (lf 1695945) (lf 1695945)) (node (lf 9224444023324234301610) (lf 909804096918732812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 3162443) (lf 8560235083095773691916) (lf 24740957921293)) (node (lf 133603213598867) (lf 123154966773776) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 9298167914032467279916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852679219) (lf 122608834625572) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 1062940778772611108) (lf 83418980840616371454885892)) (node (lf 3959840811) (lf 7379481341585722294300) (lf 3959840811) (lf 3959840811)) (node (lf 12839492374438441861204) (lf 8265042167208377647162) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 66527500640313) (lf 972882534818578482) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86441664369572614215221262) (lf 524323) (lf 8707908131370195288106) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 119858310889516) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 9150566962934502342742) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609606910172) (lf 1098993765584724050) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 303109) (lf 3162407) (lf 9002902895471056437256) (lf 303109)) (node (lf 3020201997) (lf 963880284506996808) (lf 3020201997) (lf 3020201997)) (node (lf 63227757764691) (lf 131956428636256) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507057823917) (lf 1098955282677751820) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988677) (lf 3408215) (lf 127550328438804) (lf 11610988677)) (node (lf 3825639461) (lf 837748699823554576) (lf 3825639461) (lf 3825639461)) (node (lf 103972048137830297584173128) (lf 837768491032854580) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528306159701) (lf 129749620613156) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416376969) (lf 3441023) (lf 1098976173398310948) (lf 12416376969)) (node (lf 3959857181) (lf 7896044218846057807900) (lf 3959857181) (lf 3959857181)) (node (lf 794719) (lf 123151745450048) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 972878680957845560) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4362346525) (lf 878301994438541356) (lf 9002956961756329164850) (lf 4362346525)) (node (lf 7047028745) (lf 113261777895476) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 129755190755423) (lf 6912794663) (lf 6912794663)) (node (lf 2056415) (lf 1062972122370768988) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 1044912086343385100) (lf 13355835527)) (node (lf 11745452175) (lf 136352529055828) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 837764092986343468) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7449731119) (lf 108858027065364) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3318163) (lf 972878680487821332) (lf 1187857)) (node (lf 1499191) (lf 1134986279256752144) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 900818887158333492) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641205941) (lf 945860936248999974) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537361555) (lf 107212048072720) (lf 1098989367538040868) (lf 10537361555)) (node (lf 11658900736126495391788) (lf 7896107269240841109532) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 17248821469) (lf 981894675970031688) (lf 17248821469) (lf 17248821469)) (node (lf 8255332443) (lf 990900776048754758) (lf 8255332443) (lf 8255332443))) (node (node (lf 1400995) (lf 878304193596047406) (lf 7969939296925250109496) (lf 1400995)) (node (lf 50033081278475) (lf 136351656640566) (lf 50033081278475) (lf 50033081278475)) (node (lf 108807751488355205487820872) (lf 1004411577682149384) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 8657969249) (lf 6789032397843495747592) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 90119) (lf 3326217) (lf 945830694041714696) (lf 90119)) (node (lf 1035927981061849222) (lf 837769597188259894) (lf 8560280150977884684358) (lf 1035927981061849222)) (node (lf 129757137682572) (lf 16912449600) (lf 129757137682572) (lf 129757137682572)) (node (lf 7315742763) (lf 122604942032908) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3178821) (lf 8560090967907697573900) (lf 5033517067)) (node (lf 63225878470707) (lf 702640712344371216) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587207) (lf 9298086849239174463532) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194345) (lf 134153237331988) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570453523) (lf 3309933) (lf 1098997064119549972) (lf 5570453523)) (node (lf 66524279136309) (lf 138548935098396) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 1135007169977516086) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781943) (lf 972882534281707562) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 1116999920441557020) (lf 8707836071577133973542) (lf 121506840682637)) (node (lf 1459221260487163908) (lf 9298167905236374257692) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1892547) (lf 1008923970718318676) (lf 1892547) (lf 1892547)) (node (lf 8389566573) (lf 1099000918181838922) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1597587) (lf 3359007) (lf 7305739390291907379208) (lf 1597587)) (node (lf 6862972516324592599178) (lf 963877535123947578) (lf 8707908153360427843666) (lf 6862972516324592599178)) (node (lf 13893181585) (lf 14630469716) (lf 13893181585) (lf 13893181585)) (node (lf 13429788193594314408036) (lf 972882532268441612) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997285959254020) (lf 3293515) (lf 8707836057283482812428) (lf 9887652997285959254020)) (node (lf 8929061900174174208146) (lf 6641602564839673528336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 837765192497971246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7718199347) (lf 115455096930340) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838659603) (lf 3449251) (lf 909820588183601188) (lf 5838659603)) (node (lf 138001260109979) (lf 7379508363183486566428) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305051) (lf 1008908577555513402) (lf 15101305051) (lf 15101305051)) (node (lf 113643491687329514818043960) (lf 1044940128856637490) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1564833) (lf 13826023502) (lf 8560118010396182773810) (lf 1564833)) (node (lf 8486430125394151096454) (lf 138550008840236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 958565) (lf 9150666047623862812768) (lf 958565) (lf 958565)) (node (lf 1056887) (lf 1004423677678944344) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 8117540244724680163336) (lf 1006706695)) (node (lf 11611234445) (lf 1117002671837872200) (lf 11611234445) (lf 11611234445)) (node (lf 12470404365078758055954) (lf 138554572243056) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16980484325) (lf 14965571604) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154255887) (lf 3539287) (lf 945847186716147732) (lf 3154255887)) (node (lf 64325255864357) (lf 79170474868752) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691900407449987481672) (lf 7896044232040197341236) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528305913909) (lf 134155384815652) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14563942537) (lf 1597475) (lf 972878680487821348) (lf 14563942537)) (node (lf 8389091357) (lf 9150422815860589019164) (lf 8389091357) (lf 8389091357)) (node (lf 1843423) (lf 1080987063388209216) (lf 1843423) (lf 1843423)) (node (lf 141303956185273) (lf 1044936275599810616) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6510092321) (lf 900814494413422636) (lf 8560280139982768406578) (lf 6510092321)) (node (lf 15638012103) (lf 123157382692916) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 74773166194696) (lf 15638257831) (lf 15638257831)) (node (lf 2023615) (lf 1062977062656868447) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 801717702841630732) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 1080981571400237142) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820755) (lf 8043618180232095678508) (lf 6241820755) (lf 6241820755)) (node (lf 16175194287) (lf 122609103093780) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971784716) (lf 3473761) (lf 1098979471933243412) (lf 1224996691971784716)) (node (lf 93696104730989123407855638) (lf 9150593946049359642640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 9298059832039456702516) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1135043461982863540) (lf 1004421475300212774) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12550627475) (lf 1135014318145765392) (lf 1062964968028782628) (lf 12550627475)) (node (lf 532543) (lf 9298059818845317169180) (lf 532543) (lf 532543)) (node (lf 9445746397716005191840) (lf 8043744296414825070664) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8255135803) (lf 1062958370959122502) (lf 8255135803) (lf 8255135803))) (node (node (lf 10773348923200854310916) (lf 963877534318641198) (lf 8117540271112959230008) (lf 10773348923200854310916)) (node (lf 1486246157188947978) (lf 113262180548666) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 136905372803303) (lf 1004418174752014344) (lf 136905372803303) (lf 136905372803303)) (node (lf 17249050865) (lf 8559919828922833928200) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1098953083654012936) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 107214598209590) (lf 9003074066341757288518) (lf 90067113590792198824411146)) (node (lf 12322920488879339945998) (lf 119860189937736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040960235) (lf 765688908842614796) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3293509) (lf 8117396131735627300876) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 98965710602256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 1116987273641623596) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952557) (lf 105014769303588) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161240211) (lf 3441009) (lf 1099005860212703252) (lf 14161240211)) (node (lf 1405189058262908980) (lf 7379472334386467536924) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332555816989) (lf 9298276005921082507318) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440393833) (lf 1062954526829281322) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990879889489084556) (lf 13087637548) (lf 8707691958588081111082) (lf 990879889489084556)) (node (lf 56630687948871) (lf 98967589650476) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 1117012562409111636) (lf 1925283) (lf 1925283)) (node (lf 139105067245805) (lf 990907373118521426) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 8117396129536604045320) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 1008913531397734458) (lf 8707854113463434182744) (lf 8633913991695749628042)) (node (lf 1646737) (lf 16912449620) (lf 1646737) (lf 1646737)) (node (lf 13429788191944845590572) (lf 990868890211549196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246859) (lf 3457359) (lf 9003056020057410568204) (lf 10537246859)) (node (lf 31339638579237) (lf 6715425569931664982032) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882133) (lf 9150485876150976970798) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443662515) (lf 122610042732580) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237127) (lf 3187075) (lf 1044928579017981988) (lf 1237127)) (node (lf 1126004372998078618) (lf 8264952078723155656732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853149) (lf 9298239979323086733370) (lf 14832853149) (lf 14832853149)) (node (lf 136905775554777) (lf 1098983324385181746) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1564827) (lf 15033983072) (lf 8117459203021131530290) (lf 1564827)) (node (lf 5973286983) (lf 11677630510) (lf 5973286983) (lf 5973286983)) (node (lf 16443580645) (lf 105012756471820) (lf 16443580645) (lf 16443580645)) (node (lf 115457138689183988937637950) (lf 1098997069152944216) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764852231) (lf 3309867) (lf 8560280116893024223240) (lf 4764852231)) (node (lf 129753983303820) (lf 981897981551394894) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361377491) (lf 6862999537914772619308) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298240007368016167084) (lf 105014769303572) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956871) (lf 3342681) (lf 891810587452260372) (lf 9731956871)) (node (lf 7852171285) (lf 1134986279256588304) (lf 7852171285) (lf 7852171285)) (node (lf 14564384969) (lf 9297996781644673400884) (lf 14564384969) (lf 14564384969)) (node (lf 112434528969722038816768052) (lf 1004400584578973734) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118757994446984) (lf 123158389325859) (lf 1098979471933243428) (lf 118757994446984)) (node (lf 4362444829) (lf 963856087936139292) (lf 4362444829) (lf 4362444829)) (node (lf 1843297) (lf 1135039055815114816) (lf 1843297) (lf 1843297)) (node (lf 9445854497302812360888) (lf 1098979471933562936) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319057) (lf 963864889196724268) (lf 7453376419664914595896) (lf 1319057)) (node (lf 128106595147913) (lf 102266795671606) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 122604673597448) (lf 16577781927) (lf 16577781927)) (node (lf 2105473) (lf 1099005860212703327) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205138888510980100) (lf 3227961) (lf 945832893064970252) (lf 9740205138888510980100)) (node (lf 16174669997) (lf 1080983770423492698) (lf 16174669997) (lf 16174669997)) (node (lf 64327135158293) (lf 927836086473326636) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040911023) (lf 118760074313748) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 3162467) (lf 1098987168514752532) (lf 9731940489)) (node (lf 135802102669491) (lf 98966515908636) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 981883680853753908) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023543) (lf 1044940128051331110) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 878296495806578716) (lf 1062968266563715108) (lf 14698373275)) (node (lf 1564859) (lf 8265069172313467502620) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 9298140907827865796680) (lf 876647) (lf 876647)) (node (lf 16980598971) (lf 1099000917913403462) (lf 16980598971) (lf 16980598971))) (node (node (lf 30239724199943) (lf 1135014320159031342) (lf 8560280143281303289912) (lf 30239724199943)) (node (lf 14698504331) (lf 123157785346106) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388489) (lf 1044940126038065160) (lf 132506789388489) (lf 132506789388489)) (node (lf 1157563659344281824) (lf 828737101985120264) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 8560054936911655288840) (lf 1138823)) (node (lf 102816082665643) (lf 1080971125167358006) (lf 9003056054142271029322) (lf 102816082665643)) (node (lf 13893197967) (lf 138551887888456) (lf 13893197967) (lf 13893197967)) (node (lf 16040943787) (lf 828739303625916428) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3227975) (lf 8560181039900245147660) (lf 13624500363)) (node (lf 133602945179827) (lf 109960827043856) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441649815) (lf 9150548925446248644652) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974505) (lf 105015708942372) (lf 1974505) (lf 1974505))) (node (node (lf 10182836931262867980292) (lf 3539313) (lf 828753594659684388) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 9150359765465805717532) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057749) (lf 1008908577555349562) (lf 68725987057749) (lf 68725987057749)) (node (lf 66528306077785) (lf 891817741525762098) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270351) (lf 13087703092) (lf 8117540263416377835562) (lf 270351)) (node (lf 12027736546106405347334) (lf 109962706092076) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876069) (lf 1135030259721961556) (lf 1876069) (lf 1876069)) (node (lf 139104664527069) (lf 1044957723190165586) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 7969885227341442498568) (lf 2483134469)) (node (lf 59926403964965) (lf 119859854393408) (lf 9003074076237361938520) (lf 59926403964965)) (node (lf 16175079569) (lf 136353804124246) (lf 16175079569) (lf 16175079569)) (node (lf 16980484331) (lf 1044957718492545036) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537279629) (lf 3277139) (lf 108856349065236) (lf 10537279629)) (node (lf 7852171315) (lf 7896017190651223769104) (lf 7852171315) (lf 7852171315)) (node (lf 53332287332425) (lf 7896026217641687826484) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846315699) (lf 127556167467044) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 3416479) (lf 945853783786012708) (lf 14429642899)) (node (lf 4362559533) (lf 819740898383806492) (lf 4362559533) (lf 4362559533)) (node (lf 139103322218653) (lf 1008916274136809536) (lf 139103322218653) (lf 139103322218653)) (node (lf 136905775325369) (lf 909832140437930040) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1826967) (lf 16912449571) (lf 9002920932959310135346) (lf 1826967)) (node (lf 48933166964745) (lf 100067638165556) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 122606687084582) (lf 7449944167) (lf 7449944167)) (node (lf 2105567) (lf 1044956066809110620) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10134560903) (lf 3506479) (lf 76968230027276) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 117660831105108) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 810742496564248620) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7584211023) (lf 122607492284436) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3178845) (lf 1098976173398310932) (lf 11745222791)) (node (lf 134152768102578) (lf 9150485859658302554128) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711950553) (lf 981883680853590068) (lf 16711950553) (lf 16711950553)) (node (lf 136905641320629) (lf 1004411579695415334) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118759605141640) (lf 878301992559493136) (lf 1044943972181000228) (lf 118759605141640)) (node (lf 8389042221) (lf 1116978477548437532) (lf 8389042221) (lf 8389042221)) (node (lf 106390194929471084095537184) (lf 8043708267617806041160) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445854496202495295672) (lf 945864779774967878) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 319523) (lf 1008900885470511148) (lf 8707755016679445807160) (lf 319523)) (node (lf 128107668906121) (lf 12214501430) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 860285394489851912) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658067521) (lf 1099008066416705644) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13490004103) (lf 3277117) (lf 1062926485121433612) (lf 13490004103)) (node (lf 16107552940) (lf 1135030264486920288) (lf 16107552940) (lf 16107552940)) (node (lf 5973385237) (lf 1008900880973955116) (lf 5973385237) (lf 5973385237)) (node (lf 13577380161132323242088) (lf 120952655151124) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187977) (lf 3178857) (lf 972892974139195412) (lf 1187977)) (node (lf 135801968418983) (lf 109961632350236) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 8265105214304626065460) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986667575) (lf 1098983323579875366) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214830101) (lf 900827138327379996) (lf 1098999263142838308) (lf 2214830101)) (node (lf 8657575993) (lf 1080949679992766492) (lf 8657575993) (lf 8657575993)) (node (lf 13060808272824844976162) (lf 981897974504915022) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 16846250171) (lf 990902975072010314) (lf 16846250171) (lf 16846250171))) (node (node (lf 10847144912192639614982) (lf 927848737702264884) (lf 9003074058645175894072) (lf 10847144912192639614982)) (node (lf 1663117) (lf 13422362688) (lf 1663117) (lf 1663117)) (node (lf 1117024664621465828) (lf 1098983321566609416) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260675) (lf 990866690986377224) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 801715503818375176) (lf 90117)) (node (lf 819750800901554310) (lf 1008913530995081268) (lf 8560262136579375169606) (lf 819750800901554310)) (node (lf 1810573) (lf 15033172032) (lf 1810573) (lf 1810573)) (node (lf 1925227) (lf 122604941901836) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3506497) (lf 7969759128750899150860) (lf 2885787659)) (node (lf 1466419) (lf 6641530507245635469328) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 8265042159511796252716) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107241) (lf 129755190755348) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 3195245) (lf 990910671452045332) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 123155772080156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 9298167918430513791028) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880279) (lf 1004411579963850794) (lf 16577880279) (lf 16577880279))) (node (node (lf 6241361933) (lf 981891931620196380) (lf 7969822193439333613606) (lf 6241361933)) (node (lf 178127595274312) (lf 8265123215508996046876) (lf 178127595274312) (lf 178127595274312)) (node (lf 1876131) (lf 9150548944137946316878) (lf 1876131) (lf 1876131)) (node (lf 8389615725) (lf 1062960569982378058) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1335435) (lf 3293461) (lf 8117369107938839773192) (lf 1335435)) (node (lf 102816082649227) (lf 927848738104918074) (lf 9002984000946279481426) (lf 102816082649227)) (node (lf 1843407) (lf 136353267253326) (lf 1843407) (lf 1843407)) (node (lf 1941613) (lf 945860934504169484) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 3195211) (lf 9002956940865608237068) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 131951059927056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191327264458147414166) (lf 6715425586424339398702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896979) (lf 111063492804644) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182981059645553156100) (lf 3375481) (lf 801734195516096548) (lf 10182981059645553156100)) (node (lf 8254873651) (lf 6715425576528734748700) (lf 8254873651) (lf 8254873651)) (node (lf 12839366271999406669852) (lf 9150485882748046737466) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445950943320) (lf 972875382422962226) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1319067) (lf 1335360) (lf 7453313365971596410930) (lf 1319067)) (node (lf 127008023109831) (lf 123156845821996) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 9298140915524447191126) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054703836) (lf 1099000918718709842) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 8117513223126915891208) (lf 9463472261)) (node (lf 7315234853) (lf 981894683016511560) (lf 7315234853) (lf 7315234853)) (node (lf 63228026200147) (lf 136354475212896) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980517101) (lf 1099000914021089292) (lf 16980517101) (lf 16980517101))) (node (node (lf 11611119757) (lf 3424599) (lf 129749620129812) (lf 11611119757)) (node (lf 3825639445) (lf 837748701165731856) (lf 3825639445) (lf 3825639445)) (node (lf 12691792317210438565960) (lf 7379535397975390371892) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727597867093) (lf 129757338239012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563860617) (lf 3506559) (lf 891813885987192868) (lf 14563860617)) (node (lf 8389091381) (lf 8043618171436002656284) (lf 8389091381) (lf 8389091381)) (node (lf 778331) (lf 136347495596096) (lf 778331) (lf 778331)) (node (lf 136905641238713) (lf 990896933730746424) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6509830173) (lf 837764099630121004) (lf 8117540267814424346674) (lf 6509830173)) (node (lf 57730333745161) (lf 12080283700) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 630578720997998600) (lf 16040927463) (lf 16040927463)) (node (lf 2056383) (lf 1098999263142862940) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 1098955282677137420) (lf 11208417415)) (node (lf 16040452267) (lf 138551552344148) (lf 16040452267) (lf 16040452267)) (node (lf 5973385299) (lf 7379535393577343860780) (lf 5973385299) (lf 5973385299)) (node (lf 16175194347) (lf 122608834625556) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 3375457) (lf 990893079265738772) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 8265105194513416765456) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 7896107282434980642868) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664461493) (lf 1004418176765280294) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537361547) (lf 963877532305375248) (lf 972892974139195428) (lf 10537361547)) (node (lf 11658900732827557789724) (lf 8043681221830785957916) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 15101304993) (lf 1008916274136907848) (lf 15101304993) (lf 15101304993)) (node (lf 8255332411) (lf 1004423676470984774) (lf 8255332411) (lf 8255332411))) (node (node (lf 1466531) (lf 900827139535339566) (lf 8117513249515194957880) (lf 1466531)) (node (lf 1486246157188972619) (lf 138550679928886) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13282196226605860044900) (lf 909832137216704520) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8657969217) (lf 7305541231908302716936) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155655) (lf 3178765) (lf 972852292208590856) (lf 155655)) (node (lf 8486322024707295297670) (lf 878304194132918326) (lf 9003002008747719229510) (lf 8486322024707295297670)) (node (lf 1695823) (lf 113263120072776) (lf 1695823) (lf 1695823)) (node (lf 7449960523) (lf 860278797688422412) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 3195205) (lf 9002812825677532119052) (lf 9597722763)) (node (lf 63225878437907) (lf 8264843985735028801552) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038939215151174) (lf 963864884029325356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974511) (lf 134155384815636) (lf 1974511) (lf 1974511))) (node (node (lf 12013723795) (lf 3342701) (lf 1044956066809085972) (lf 12013723795)) (node (lf 66524816023607) (lf 6641602571436743295004) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 8265105215404137693238) (lf 1810525) (lf 1810525)) (node (lf 16577650871) (lf 990896932791222314) (lf 16577650871) (lf 16577650871))) (node (node (lf 87971467575436) (lf 1135014318951071772) (lf 9003074048749571244070) (lf 87971467575436)) (node (lf 178127595274244) (lf 9298239962830412316700) (lf 178127595274244) (lf 178127595274244)) (node (lf 1892515) (lf 1080981565829988436) (lf 1892515) (lf 1892515)) (node (lf 8389566557) (lf 972892981051457618) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 7453313342881852227592) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 981886984287633466) (lf 9003056058540317540434) (lf 8633913991695816810658)) (node (lf 16175079631) (lf 15033172052) (lf 16175079631) (lf 16175079631)) (node (lf 110016824881924623630630956) (lf 972854491702034444) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652997286160605188) (lf 3342667) (lf 8560280119092047478796) (lf 9887652997286160605188)) (node (lf 8929061901273685835922) (lf 774698305040252944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 9150422825756193669166) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 122609640030244) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659591) (lf 3473785) (lf 945849385739436068) (lf 5838659591)) (node (lf 138001260044443) (lf 810733700471226396) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218715) (lf 1116994970223018042) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445145505848) (lf 1044932977064927282) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1826977) (lf 1597524) (lf 8707691962986127622194) (lf 1826977)) (node (lf 8486466154191170060422) (lf 98967723868206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 9298240000213807661152) (lf 7852564517) (lf 7852564517)) (node (lf 1056879) (lf 1044953867785855064) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1543577607) (lf 3162411) (lf 8560262102494514708488) (lf 1543577607)) (node (lf 15906218155) (lf 1135017070347386952) (lf 15906218155) (lf 15906218155)) (node (lf 12470512451469814947858) (lf 138555109113976) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 139104127590573) (lf 105014500835348) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301739535) (lf 3178841) (lf 1098969576328445972) (lf 5301739535)) (node (lf 64325255864341) (lf 963849490866372624) (lf 64325255864341) (lf 64325255864341)) (node (lf 136904298930391) (lf 8043618184630142189620) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329169461) (lf 860280998456541222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14564139169) (lf 107214866432035) (lf 990893079265738788) (lf 14564139169)) (node (lf 4362510381) (lf 9297996768450533867548) (lf 4362510381) (lf 4362510381)) (node (lf 1827035) (lf 1117015860944044096) (lf 1827035) (lf 1827035)) (node (lf 141303956054201) (lf 1062954527768805432) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319069) (lf 900827139401121836) (lf 9003001997752602951730) (lf 1319069)) (node (lf 13490512009) (lf 131953475846196) (lf 13490512009) (lf 13490512009)) (node (lf 16040911047) (lf 122604673466376) (lf 16040911047) (lf 16040911047)) (node (lf 1958111) (lf 1062977070374420584) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122313) (lf 3473719) (lf 828739301008506892) (lf 1122313)) (node (lf 131403384938639) (lf 1117010368419266646) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 8264979109117012951084) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040943823) (lf 115461539381268) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784712) (lf 3490145) (lf 972886377069330452) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 9298167898639304491024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 927840484922605620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1117027414004498612) (lf 990896932522786854) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14698111123) (lf 10469269532) (lf 1098993765584617508) (lf 14698111123)) (node (lf 516155) (lf 927827290783072284) (lf 516155) (lf 516155)) (node (lf 843877) (lf 8265105225299742343240) (lf 843877) (lf 843877)) (node (lf 16980599027) (lf 1062972120894373958) (lf 16980599027) (lf 16980599027))) (node (node (lf 10773348927598900822020) (lf 981891932828155950) (lf 8560262128882793775160) (lf 10773348927598900822020)) (node (lf 12175328519692063694858) (lf 12482936890) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132506789404873) (lf 972852292678778888) (lf 132506789404873) (lf 132506789404873)) (node (lf 17249050849) (lf 8707493781512778776584) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 6789149491433807593480) (lf 1138821)) (node (lf 90068884532267570048622626) (lf 963877534855512118) (lf 8117513259410799607882) (lf 90068884532267570048622626)) (node (lf 12322920488879339913230) (lf 123158724870216) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846266603) (lf 860285394758287372) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 3342661) (lf 8560117989505461846028) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 100065222246416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415315) (lf 1135001672419541036) (lf 135804250415315) (lf 135804250415315)) (node (lf 1974509) (lf 93464864047140) (lf 1974509) (lf 1974509))) (node (node (lf 14161436819) (lf 3457393) (lf 1099008059235991572) (lf 14161436819)) (node (lf 1405189058732695604) (lf 774704903452196892) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 68725718605909) (lf 900822184887844922) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528440295481) (lf 1062972119015325738) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 120956816408716) (lf 11678277678) (lf 8560181056392919564330) (lf 120956816408716)) (node (lf 47834057990151) (lf 100067101294636) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 1135026961187029076) (lf 1990851) (lf 1990851)) (node (lf 139105067245789) (lf 1004423677276291154) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 8560117987306438590472) (lf 2483101701)) (node (lf 1417261) (lf 1080971125435793466) (lf 9003002018643323879512) (lf 1417261)) (node (lf 1974497) (lf 119861129461846) (lf 1974497) (lf 1974497)) (node (lf 13429788193594314358828) (lf 1004423672578670604) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11610988683) (lf 3490127) (lf 9003074034455920082956) (lf 11610988683)) (node (lf 64325255864371) (lf 6862999522521609830416) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348809) (lf 6863008549512073887796) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880275) (lf 120959097602084) (lf 16577880275) (lf 16577880275))) (node (node (lf 1499287) (lf 3219847) (lf 1062942977795899428) (lf 1499287)) (node (lf 1126004372998013082) (lf 8855247889082935050268) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766813) (lf 9298276008120105762874) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905775554745) (lf 1099000916571226162) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1826971) (lf 16107462768) (lf 8560181060790966075442) (lf 1826971)) (node (lf 7047028807) (lf 123156980039726) (lf 7047028807) (lf 7047028807)) (node (lf 16443613413) (lf 14965792788) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 1098997064119607384) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4764917767) (lf 3326251) (lf 9003001974662858768392) (lf 4764917767)) (node (lf 1433647) (lf 1008919579315667022) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 810742495222071340) (lf 120410953375891) (lf 120410953375891)) (node (lf 1957999) (lf 122606955347988) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3359067) (lf 945853783786012692) (lf 11745239183)) (node (lf 64324987297813) (lf 900799095949033488) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885015) (lf 900818886352961588) (lf 16711885015) (lf 16711885015)) (node (lf 112434676543674628493180980) (lf 860288695038050342) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 118759605141654) (lf 878287698908119056) (lf 945864778902454308) (lf 118759605141654)) (node (lf 8389140525) (lf 981870486714056732) (lf 8389140525) (lf 8389140525)) (node (lf 70925010313249) (lf 1135043453861691456) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445854497302812229816) (lf 1099000916973879352) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1843361) (lf 963877534184423468) (lf 7969885253729721565240) (lf 1843361)) (node (lf 15638143177) (lf 12214337590) (lf 15638143177) (lf 15638143177)) (node (lf 15503777959) (lf 860278797419986952) (lf 15503777959) (lf 15503777959)) (node (lf 8658067577) (lf 1099005867393450088) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1188989884648439812) (lf 3277113) (lf 972854491231846412) (lf 1188989884648439812)) (node (lf 16174669969) (lf 1135026965952036954) (lf 16174669969) (lf 16174669969)) (node (lf 6241853525) (lf 94563637657644) (lf 6241853525) (lf 6241853525)) (node (lf 16040714415) (lf 118753631862804) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940489) (lf 3228003) (lf 972888576092618772) (lf 9731940489)) (node (lf 101717107859607) (lf 100066027552796) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 1008905279020630068) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147479) (lf 1044926379995160614) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 878300893853155356) (lf 1098997064119549988) (lf 8043618171440365453450)) (node (lf 1564855) (lf 963856087936303132) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 9150593976835685220424) (lf 942183) (lf 942183)) (node (lf 16846315739) (lf 945866978798223434) (lf 16846315739) (lf 16846315739))) (node (node (lf 56628540203047) (lf 878301994975412276) (lf 9003002001051137835064) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 131953878499386) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899593) (lf 1044909887320743944) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162371) (lf 891787497707831304) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 8707628889501600137224) (lf 1204359)) (node (lf 96218878664843) (lf 1135014320695902262) (lf 9003074068540780544074) (lf 96218878664843)) (node (lf 16040714439) (lf 13825114190) (lf 16040714439) (lf 16040714439)) (node (lf 16846250187) (lf 891789698409218060) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 8707754992490189996044) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 9664364560) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 8265123224305089069100) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105585) (lf 122607894986788) (lf 2105585) (lf 2105585))) (node (node (lf 10182981046450943836164) (lf 3228021) (lf 891803990382395428) (lf 10182981046450943836164)) (node (lf 16711622837) (lf 9297933718055750565916) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 1080966172667019322) (lf 53332555767837) (lf 53332555767837)) (node (lf 66528306077753) (lf 1004411580500721714) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221207) (lf 13087719478) (lf 8707836073776157229098) (lf 221207)) (node (lf 12027736550504451858438) (lf 113261241024556) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7315726437) (lf 1117024657037197396) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345131228) (lf 1062964973599031378) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 106501) (lf 3260709) (lf 8117459179931387346952) (lf 106501)) (node (lf 3020251149) (lf 123158389325888) (lf 8707908158857985982556) (lf 3020251149)) (node (lf 1080987069697294480) (lf 123159932829786) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104127639725) (lf 1062954524816015372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11611021453) (lf 3375445) (lf 115454224138260) (lf 11611021453)) (node (lf 29140480991253) (lf 819734301314039824) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 8264961099116549947444) (lf 66526963769429) (lf 66526963769429)) (node (lf 16309182643) (lf 127550328922148) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 3359103) (lf 972875381952888868) (lf 12282159239)) (node (lf 4362559517) (lf 837755296893321244) (lf 4362559517) (lf 4362559517)) (node (lf 16980353181) (lf 1117002666804314176) (lf 16980353181) (lf 16980353181)) (node (lf 141303956283625) (lf 909828286174543928) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627507527822) (lf 16912769148) (lf 7969939293626715226162) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 102266661453876) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 105014501302310) (lf 7986815079) (lf 7986815079)) (node (lf 2105535) (lf 1044957723861254236) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208302727) (lf 3522863) (lf 828739301008375820) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 119859854393428) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 8264952087519248678956) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584210991) (lf 105015708942356) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3244381) (lf 891813885987192852) (lf 13892706439)) (node (lf 134152768102578) (lf 963849490866536464) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711885001) (lf 1008905279020466228) (lf 16711885001) (lf 16711885001)) (node (lf 139104664576181) (lf 909832139229970470) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 878304191582781456) (lf 1062958370958917668) (lf 1269787)) (node (lf 8389042205) (lf 1134992876326354972) (lf 8389042205) (lf 8389042205)) (node (lf 12987084341976450695200) (lf 8265069196502723313736) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056315) (lf 1004418178912763974) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 1008913530458210348) (lf 9002902921859335503928) (lf 352291)) (node (lf 1044953874296258696) (lf 119858981978166) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500755017) (lf 828737104602660872) (lf 66527500755017) (lf 66527500755017)) (node (lf 8658034801) (lf 630578715964833800) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13490004101) (lf 3350935) (lf 1098955282677268492) (lf 13490004101)) (node (lf 131953073684624) (lf 1117024662070427760) (lf 131953073684624) (lf 131953073684624)) (node (lf 64327403610133) (lf 1116987273641459756) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657386792662171752) (lf 122610311200788) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1319057) (lf 3211625) (lf 990907372917112852) (lf 1319057)) (node (lf 7010591510958326464662) (lf 113260167282716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 8855401024664405458996) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130803) (lf 1098969576328912934) (lf 16712130803) (lf 16712130803))) (node (node (lf 51129505521677) (lf 927848736091652124) (lf 1062977062656868388) (lf 51129505521677)) (node (lf 11806492703664705568800) (lf 1116978477548601372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 1008919572671791182) (lf 1892581) (lf 1892581)) (node (lf 16846119099) (lf 1044946177043005514) (lf 16846119099) (lf 16846119099))) (node (node (lf 100617059360903) (lf 98961684070435) (lf 7969939304621831503942) (lf 100617059360903)) (node (lf 15906611403) (lf 13825065024) (lf 15906611403) (lf 15906611403)) (node (lf 1080992019110461640) (lf 1098953083654496264) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3285391) (lf 1044909887320129544) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 828737101985251336) (lf 155653)) (node (lf 1035927981531652258) (lf 1080971125033140276) (lf 8707836089169320017990) (lf 1035927981531652258)) (node (lf 1941645) (lf 16107044928) (lf 1941645) (lf 1941645)) (node (lf 8255283307) (lf 105012755988492) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3522881) (lf 8707628891700623392780) (lf 5033271307)) (node (lf 32439284441139) (lf 6862891436130552741904) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 9150485875051465343020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194349) (lf 129749620613140) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570207763) (lf 3244397) (lf 1044953867785797652) (lf 5570207763)) (node (lf 1515577) (lf 131951865233436) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1008906378532094006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880247) (lf 909832139498405930) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127537679366701088780) (lf 1008913529384468508) (lf 8560181054193896308774) (lf 85837127537679366701088780)) (node (lf 178126521434116) (lf 9298140883638609985564) (lf 178126521434116) (lf 178126521434116)) (node (lf 1925351) (lf 8265123242996786741326) (lf 1925351) (lf 1925351)) (node (lf 8658067565) (lf 1098989372571549770) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1597579) (lf 3326229) (lf 8560090965708674318344) (lf 1597579)) (node (lf 129205167055019) (lf 107214866645050) (lf 8560280157574954451026) (lf 129205167055019)) (node (lf 1974479) (lf 138552290541646) (lf 1974479) (lf 1974479)) (node (lf 62129722712109) (lf 945832893937762316) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9887652990688889487364) (lf 3244363) (lf 8117540246923703418892) (lf 9887652990688889487364)) (node (lf 8929061901273753084066) (lf 136349106503696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571222) (lf 810743594733699118) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896947) (lf 111057050353700) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 3408249) (lf 828755793682972708) (lf 1237015)) (node (lf 102816351084699) (lf 6862999529118679597084) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861148) (lf 9298059835337991585850) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 113643749955258445950943288) (lf 1004421476105519154) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319063) (lf 1597504) (lf 7969822200036403380274) (lf 1319063)) (node (lf 8486466157489772093634) (lf 131952938975276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893029) (lf 8855446081551400173658) (lf 893029) (lf 893029)) (node (lf 1153060609204256988) (lf 990910678095855704) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 9396355205) (lf 3227943) (lf 8560235080896750436360) (lf 9396355205)) (node (lf 59926403915789) (lf 1008916280780783688) (lf 59926403915789) (lf 59926403915789)) (node (lf 63228026183699) (lf 138553498501216) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104396091565) (lf 12818087956) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6346382602072256233604) (lf 3473751) (lf 134148203511828) (lf 6346382602072256233604)) (node (lf 7852204085) (lf 8043618164838932889616) (lf 7852204085) (lf 7852204085)) (node (lf 12691900407449987498068) (lf 7600896326860307644468) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727597867061) (lf 134153237332004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14564139159) (lf 3539327) (lf 909828284765110308) (lf 14564139159)) (node (lf 3959791645) (lf 8264979100320919928860) (lf 3959791645) (lf 3959791645)) (node (lf 778327) (lf 138546787287104) (lf 778327) (lf 778327)) (node (lf 136905641107641) (lf 990893079467360312) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4362346513) (lf 878304193461829676) (lf 8560262125584258891826) (lf 4362346513)) (node (lf 12101532535098123534344) (lf 117659824472116) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577798375) (lf 1004379691844468744) (lf 16577798375) (lf 16577798375)) (node (lf 2023663) (lf 1099000919389798492) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3309875) (lf 747674506507878412) (lf 13355901063)) (node (lf 11745419407) (lf 981902379597906006) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610195) (lf 7600896322462261133356) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194343) (lf 111063492804628) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3408225) (lf 1044936275599491092) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 8265123208911926280208) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626072694859) (lf 8043681235024925491252) (lf 67626072694859) (lf 67626072694859)) (node (lf 1135043461982863588) (lf 972882534013272102) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550643867) (lf 981891930814890000) (lf 990907372917112868) (lf 12550643867)) (node (lf 11658900736126092673052) (lf 8265042150715703230492) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 17248821465) (lf 1117002666804412488) (lf 17248821465) (lf 17248821465)) (node (lf 8255266907) (lf 1044943978019749958) (lf 8255266907) (lf 8255266907))) (node (node (lf 10773132750418740527108) (lf 927848737299611694) (lf 8560235107285029503032) (lf 10773132750418740527108)) (node (lf 1486237360290619402) (lf 12482773050) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13282160193960349040712) (lf 909801897895477256) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 8657838145) (lf 7969624018563054534664) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 1044909887320260616) (lf 155659)) (node (lf 1400875) (lf 900827140072210486) (lf 8707908146763358076998) (lf 1400875)) (node (lf 61028197556295) (lf 13422461000) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255266891) (lf 1004393985764278284) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 3227973) (lf 7305739392490930634764) (lf 10403029131)) (node (lf 92484965266054652776169490) (lf 9297861653864642740240) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151126) (lf 981879282807242796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177961) (lf 105014500835364) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161207443) (lf 3285391) (lf 1098999263142838292) (lf 14161207443)) (node (lf 66524816023605) (lf 6862963500321660567580) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555817045) (lf 9150593966940080570422) (lf 53332555817045) (lf 53332555817045)) (node (lf 9150697582724241866934) (lf 990885382885965866) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 990879889489084556) (lf 11543085091) (lf 7969795174040592597034) (lf 990879889489084556)) (node (lf 1630279) (lf 9298275991627431346204) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1135024762163740756) (lf 1990891) (lf 1990891)) (node (lf 8389501021) (lf 972892974609006674) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1089541) (lf 3440927) (lf 7748461248061741924360) (lf 1089541)) (node (lf 8633859947400709554314) (lf 981891933633462330) (lf 9003074072938827055186) (lf 8633859947400709554314)) (node (lf 1843401) (lf 16107044948) (lf 1843401) (lf 1843401)) (node (lf 13429734148749317144620) (lf 1004421473555382284) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720907) (lf 3359055) (lf 9003001976861882023948) (lf 86321394720907)) (node (lf 1482805) (lf 7379472327789397770256) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 9297996778346138517550) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846332147) (lf 118760074313764) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3506553) (lf 972870983906312228) (lf 5838921751)) (node (lf 855786745484361882) (lf 7896017197248293535772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890977949) (lf 1135009369000935482) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955257345633878072) (lf 1044957721042681906) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269911) (lf 14362894422) (lf 9002839868166017318962) (lf 1269911)) (node (lf 8486466157489704943750) (lf 11677466670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827429) (lf 9298276029010826690656) (lf 827429) (lf 827429)) (node (lf 1007727) (lf 1062968272133914712) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 8707836055084459556872) (lf 2617319431)) (node (lf 130303739125901) (lf 113262784577614) (lf 130303739125901) (lf 130303739125901)) (node (lf 12470512453668838203410) (lf 783720897457799212) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 15906676909) (lf 91265840758804) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 3211609) (lf 828755793682972692) (lf 5301985295)) (node (lf 3557072917) (lf 1008885487811166224) (lf 3557072917) (lf 3557072917)) (node (lf 15101272279) (lf 8264979113515059462196) (lf 15101272279) (lf 15101272279)) (node (lf 112434676557187077582389332) (lf 1004396186532397094) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14564139145) (lf 13086916643) (lf 1044936275599491108) (lf 14564139145)) (node (lf 4362510365) (lf 900805692213428252) (lf 4362510365) (lf 4362510365)) (node (lf 1827031) (lf 1135030259721961536) (lf 1827031) (lf 1827031)) (node (lf 136904835801273) (lf 1062950674377728056) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805813393) (lf 927836092177694764) (lf 9003056040948131495986) (lf 10805813393)) (node (lf 128107668906183) (lf 136351522422836) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 105012487553032) (lf 16040911015) (lf 16040911015)) (node (lf 1958079) (lf 1099005860212703295) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1188959098322862084) (lf 3506487) (lf 891789696731217932) (lf 1188959098322862084)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433491) (lf 9297996777246626889772) (lf 7852433491) (lf 7852433491)) (node (lf 16040943791) (lf 115455096930324) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971768328) (lf 3514795) (lf 990900775847247892) (lf 1224996691971768328)) (node (lf 101717107957927) (lf 94568469331996) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 7896134304032744914996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1135041812513980596) (lf 990883183862710310) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12550627467) (lf 10940022812) (lf 990910671452045348) (lf 12550627467)) (node (lf 516151) (lf 7896134290838605381660) (lf 516151) (lf 516151)) (node (lf 876645) (lf 8265123239698251857992) (lf 876645) (lf 876645)) (node (lf 16980599019) (lf 1098987173548294214) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414894044026257412) (lf 1008913530592428078) (lf 8707836081472738623544) (lf 88255274414894044026257412)) (node (lf 14698537163) (lf 117660227125306) (lf 14698537163) (lf 14698537163)) (node (lf 136904835915977) (lf 990866691188293640) (lf 136904835915977) (lf 136904835915977)) (node (lf 17249018097) (lf 74769206771720) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 6789167505832317108232) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 981891933365026870) (lf 8560280153176907939914) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 131954818023496) (lf 13893198023) (lf 13893198023)) (node (lf 15906726059) (lf 1004400582834143244) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3162439) (lf 8707691942095406694412) (lf 11476885643)) (node (lf 102816619602099) (lf 102264245534736) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748119) (lf 8043744281021662281772) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248952553) (lf 105015306240036) (lf 17248952553) (lf 17248952553))) (node (node (lf 945853788618670227) (lf 3482023) (lf 765703198936973348) (lf 945853788618670227)) (node (lf 12416639157) (lf 8043555121041219354652) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294557) (lf 102260219052090) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528440164409) (lf 1098983323848310826) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 120957017759884) (lf 13087653934) (lf 8707755008982864412714) (lf 120957017759884)) (node (lf 12027736550504854519879) (lf 102266124582956) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1990819) (lf 1080987063388209236) (lf 1990819) (lf 1990819)) (node (lf 141304224719085) (lf 1044950575089516626) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 73733) (lf 3178789) (lf 8707691939896383438856) (lf 73733)) (node (lf 3020251173) (lf 1135014320964337722) (lf 8707908156658962727000) (lf 3020251173)) (node (lf 1843345) (lf 123159664394326) (lf 1843345) (lf 1843345)) (node (lf 139104396091627) (lf 1044940126306500620) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720901) (lf 3162451) (lf 97859890610196) (lf 86321394720901)) (node (lf 3557187621) (lf 810727102059282448) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769431) (lf 819754092523339828) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880243) (lf 120952655151140) (lf 16577880243) (lf 16577880243))) (node (node (lf 1761431) (lf 3375485) (lf 828760191729549348) (lf 1761431)) (node (lf 9224227823600260169882) (lf 9297969746852769595420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 109956800512064) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456473) (lf 891813887665029176) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237135) (lf 16107724912) (lf 9002902918560800620594) (lf 1237135)) (node (lf 4899528713) (lf 136351119769646) (lf 4899528713) (lf 4899528713)) (node (lf 134156258181349) (lf 12818571284) (lf 134156258181349) (lf 134156258181349)) (node (lf 2105591) (lf 1099000919121363032) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 8707908112678497615880) (lf 4765048839)) (node (lf 25841409253391) (lf 1080977173353726030) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092909203) (lf 7379508371979579588652) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211051) (lf 105015306240020) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3391835) (lf 972875381952888852) (lf 11745222795)) (node (lf 134702591025331) (lf 7896107262643771342864) (lf 134702591025331) (lf 134702591025331)) (node (lf 136904298930377) (lf 98961684168756) (lf 136904298930377) (lf 136904298930377)) (node (lf 112434676557187076642734132) (lf 1004403883113906214) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 118759605059720) (lf 878297594512916496) (lf 972886377069330468) (lf 118759605059720)) (node (lf 8389140509) (lf 1008892084880932892) (lf 8389140509) (lf 8389140509)) (node (lf 12987084341976450695256) (lf 927851480038883400) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 9187586568371679461560) (lf 909835982755938374) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813457) (lf 981879287706239020) (lf 8117459206319666413624) (lf 15100813457)) (node (lf 14564270217) (lf 109963377180726) (lf 14564270217) (lf 14564270217)) (node (lf 9076870068535266164902) (lf 1004393985495842824) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067569) (lf 1099008064269221996) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1188989885118226438) (lf 3326265) (lf 990868890009763852) (lf 1188989885118226438)) (node (lf 16174653585) (lf 1080987068958376032) (lf 16174653585) (lf 16174653585)) (node (lf 51133264076821) (lf 963864884029161516) (lf 51133264076821) (lf 51133264076821)) (node (lf 8855513644349823500462) (lf 122610042732564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187981) (lf 3309923) (lf 1044946171204288532) (lf 1187981)) (node (lf 135802102669479) (lf 102265050841116) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 1080962874132299828) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147447) (lf 1062954526560845862) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 878301993364799516) (lf 1044956066809085988) (lf 1286173)) (node (lf 1564847) (lf 981870486714220572) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 9298276015816687157320) (lf 942187) (lf 942187)) (node (lf 16846315707) (lf 972888583004946506) (lf 16846315707) (lf 16846315707))) (node (node (lf 56628540137479) (lf 878304193998700596) (lf 8707908139066776682552) (lf 56628540137479)) (node (lf 1810635) (lf 136351925076026) (lf 1810635) (lf 1810635)) (node (lf 136905372803273) (lf 1062954524547579912) (lf 136905372803273) (lf 136905372803273)) (node (lf 3187075) (lf 945830694041583624) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 7305712368694143107080) (lf 1335431)) (node (lf 129204361732267) (lf 900822190994817082) (lf 8117540285406610391122) (lf 129204361732267)) (node (lf 13893165199) (lf 117661569302606) (lf 13893165199) (lf 13893165199)) (node (lf 16846250155) (lf 1004411577950584844) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3342663) (lf 9002902897670079692812) (lf 1155085)) (node (lf 133603213615283) (lf 117657408552976) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 8855446056262632734764) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 108864469516324) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645553156114) (lf 3277173) (lf 945847186716147748) (lf 10182981059645553156114)) (node (lf 136351858475188) (lf 6641611578635998052380) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725987057693) (lf 1116994970222854202) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528305946681) (lf 945860937054306354) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221199) (lf 12483584058) (lf 8707854088174666743850) (lf 221199)) (node (lf 12027736550504854511622) (lf 11543412780) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7852597349) (lf 1135043453861691476) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606975724) (lf 1062964968028889170) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 8560181037701221892104) (lf 2483200005)) (node (lf 7315234859) (lf 927851487487967304) (lf 9003056064037875679324) (lf 7315234859)) (node (lf 1728595) (lf 131956025983066) (lf 1728595) (lf 1728595)) (node (lf 15906726061) (lf 1062926485121916940) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049477) (lf 3424597) (lf 118753161674772) (lf 95118293049477)) (node (lf 64324987412517) (lf 8264961079325340647440) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426865737) (lf 8855256909476329340980) (lf 66526426865737) (lf 66526426865737)) (node (lf 9224480056519836713138) (lf 127558314950692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 3383707) (lf 990889780730806308) (lf 14429642887)) (node (lf 8389140539) (lf 7379535384781250838556) (lf 8389140539) (lf 8389140539)) (node (lf 1135030266232520860) (lf 1135017065582231616) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141303956283609) (lf 945860937456959544) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1318945) (lf 16913031292) (lf 8117513246216660074546) (lf 1318945)) (node (lf 7047159881) (lf 12080119860) (lf 7047159881) (lf 7047159881)) (node (lf 7047274567) (lf 122608834625599) (lf 7047274567) (lf 7047274567)) (node (lf 2056439) (lf 1062970471157170268) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 945832893064839180) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 123158389325908) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 9297969755648862617644) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7449960527) (lf 101161445556244) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892968591) (lf 3277149) (lf 909828284765110292) (lf 13892968591)) (node (lf 16376045746) (lf 981863889644453904) (lf 16376045746) (lf 16376045746)) (node (lf 1117015867454570696) (lf 1080962874132135988) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028069) (lf 909818390569893926) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107144219) (lf 900827137522073616) (lf 1098987168514752548) (lf 6107144219)) (node (lf 8388976669) (lf 7600959364060951412764) (lf 8388976669) (lf 8388976669)) (node (lf 12987084341976450662432) (lf 9150512912042392404040) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8389615707) (lf 972886377539240006) (lf 8389615707) (lf 8389615707))) (node (node (lf 417827) (lf 1135014320024813612) (lf 7969903268128231079992) (lf 417827)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 891817738707189768) (lf 66528037642341) (lf 66528037642341)) (node (lf 8658034785) (lf 630578717038575624) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13490069641) (lf 3375425) (lf 6272640659568023879692) (lf 13490069641)) (node (lf 131953073684624) (lf 1135039060579942512) (lf 131953073684624) (lf 131953073684624)) (node (lf 7852499029) (lf 1135001672419377196) (lf 7852499029) (lf 7852499029)) (node (lf 1657395039200723052) (lf 127556167467028) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1204243) (lf 3309929) (lf 1044950569250865172) (lf 1204243)) (node (lf 9076653869361651925158) (lf 10469670940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 9298122882434240004148) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130791) (lf 1099000915765919782) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946329101) (lf 85767544397852) (lf 1099005860212703268) (lf 1946329101)) (node (lf 1630403) (lf 1134992876326518812) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1117005965339295822) (lf 1925349) (lf 1925349)) (node (lf 9298289549712696230074) (lf 1044946171204460618) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 127005875364007) (lf 107214463991860) (lf 8117513257211776352326) (lf 127005875364007)) (node (lf 14832722061) (lf 688192) (lf 14832722061) (lf 14832722061)) (node (lf 1117020816129425608) (lf 1099000913752653832) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3293443) (lf 1062924286098046984) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 891787497707962376) (lf 286725)) (node (lf 1035923583015338118) (lf 1135014320561684532) (lf 9002983994349209714758) (lf 1035923583015338118)) (node (lf 15906611341) (lf 16643981376) (lf 15906611341) (lf 15906611341)) (node (lf 7315742795) (lf 76972189581324) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885902347) (lf 3547567) (lf 7969795157547918180364) (lf 2885902347)) (node (lf 63225610018867) (lf 702640711002193936) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 9298059827641410191404) (lf 1761367) (lf 1761367)) (node (lf 16175194345) (lf 129757338238996) (lf 16175194345) (lf 16175194345))) (node (node (lf 3422773267) (lf 3260781) (lf 1062968266563715092) (lf 3422773267)) (node (lf 35737953558581) (lf 136349911810076) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 1080963973643763766) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 945860936517435434) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 1080971123422527516) (lf 9002956955159259398182) (lf 121506572230797)) (node (lf 178127595175940) (lf 8855446047466539712540) (lf 178127595175940) (lf 178127595175940)) (node (lf 1990887) (lf 981902372551442516) (lf 1990887) (lf 1990887)) (node (lf 68727329366109) (lf 1098989367538212938) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335443) (lf 3391773) (lf 9002812823478508863496) (lf 1335443)) (node (lf 129205167022219) (lf 963872585778118714) (lf 9003002015344788996178) (lf 129205167022219)) (node (lf 1695889) (lf 14362001492) (lf 1695889) (lf 1695889)) (node (lf 68727060930605) (lf 1004418175020449804) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605194) (lf 3260747) (lf 8560262104693537964044) (lf 9887652997286160605194)) (node (lf 8929043885775664726162) (lf 138548129792016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 6863008546213539004462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255332403) (lf 115461539381284) (lf 8255332403) (lf 8255332403))) (node (node (lf 3691175955) (lf 3424633) (lf 891806189405683748) (lf 3691175955)) (node (lf 138001260109995) (lf 810733699129049116) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492372788973043740) (lf 963872580610719802) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 113643749955258445950812216) (lf 990896933328093234) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319055) (lf 13423370312) (lf 8117396152626348228658) (lf 1319055)) (node (lf 7896134315035445444742) (lf 136350985551916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693605) (lf 9298167939321234718810) (lf 7315693605) (lf 7315693605)) (node (lf 1056891) (lf 990910671653404760) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3309863) (lf 9002956938666584981512) (lf 1105927)) (node (lf 7315234829) (lf 1080973874818842696) (lf 7315234829) (lf 7315234829)) (node (lf 12470512453668972429395) (lf 136355548954736) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16175177901) (lf 6375637012) (lf 16175177901) (lf 16175177901))) (node (node (lf 1171471) (lf 3490135) (lf 828753594659684372) (lf 1171471)) (node (lf 31339638464533) (lf 9297996761853464100880) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900403601495457864) (lf 837768492375031860) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66528306045013) (lf 134148203995172) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416458889) (lf 107212852977692) (lf 945857082320945188) (lf 12416458889)) (node (lf 8389091373) (lf 8855274910680699322396) (lf 8389091373) (lf 8389091373)) (node (lf 778319) (lf 1117010363385823296) (lf 778319) (lf 778319)) (node (lf 141303956185305) (lf 1044940129259290680) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6509830161) (lf 107213926957100) (lf 9002983983354093436978) (lf 6509830161)) (node (lf 14564270279) (lf 119858847760436) (lf 14564270279) (lf 14564270279)) (node (lf 15638257863) (lf 105012487421960) (lf 15638257863) (lf 15638257863)) (node (lf 2023647) (lf 1062977068226936936) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 765688905285795852) (lf 13356032135)) (node (lf 16040452263) (lf 1008923977362178134) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 837764094328520748) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194319) (lf 111057050353684) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224988445433233416) (lf 3440993) (lf 1062950674377408532) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 9298140877041540218896) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033349713947) (lf 8265042163909842763828) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298276040563618513076) (lf 972868785353195558) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14698127515) (lf 1008913528579162128) (lf 1044950569250865188) (lf 14698127515)) (node (lf 1564735) (lf 9150485866255372320796) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 1135017065582329928) (lf 15101272225) (lf 15101272225)) (node (lf 8255266875) (lf 1044943972181205062) (lf 8255266875) (lf 8255266875))) (node (node (lf 10773348927599370608674) (lf 107214061338670) (lf 9002956965054864048184) (lf 10773348927599370608674)) (node (lf 1486246156383641610) (lf 109963645616186) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 13282196222757368004680) (lf 945860934235734024) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 17249050873) (lf 8117197971152999383048) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260685) (lf 1062924286098178056) (lf 9518673074317735018500)) (node (lf 32438747504683) (lf 927848737836482614) (lf 9003056051943247773766) (lf 32438747504683)) (node (lf 43435743043599) (lf 117661166649416) (lf 43435743043599) (lf 43435743043599)) (node (lf 7181262891) (lf 860280996711710732) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3260741) (lf 7969822179145682452492) (lf 11476770955)) (node (lf 92487031319406406334308386) (lf 94567664025616) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038939215052822) (lf 1008900880974118956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175177961) (lf 122606686879780) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 3375473) (lf 1062977062656868372) (lf 12013756563)) (node (lf 1405158271937331252) (lf 774704902110019612) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 68725987057755) (lf 9150666024534118629430) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 1044940128319766570) (lf 2039929) (lf 2039929))) (node (node (lf 120957017759898) (lf 11544059948) (lf 7969822195638356869162) (lf 120957017759898)) (node (lf 47834058006599) (lf 95669054717996) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 1008926169741606996) (lf 1925315) (lf 1925315)) (node (lf 114852675792889672658419804) (lf 1004421478253002834) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 872488965) (lf 3473695) (lf 7969822176946659196936) (lf 872488965)) (node (lf 8633913990596238000266) (lf 1008908582051905594) (lf 8560280160873489334360) (lf 8633913990596238000266)) (node (lf 1974473) (lf 16643981396) (lf 1974473) (lf 1974473)) (node (lf 13429788193594314407980) (lf 990896930777956364) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95118293049483) (lf 3440975) (lf 8707908114877520871436) (lf 95118293049483)) (node (lf 3825639475) (lf 8264916043329066860560) (lf 3825639475) (lf 3825639475)) (node (lf 48934106603593) (lf 1135002771931004974) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662547) (lf 118753631862820) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237139) (lf 3539321) (lf 990885382684229668) (lf 1237139)) (node (lf 1126004372998078634) (lf 8043591149838238384156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353243) (lf 9298167921729048674362) (lf 16980353243) (lf 16980353243)) (node (lf 136905775554793) (lf 1062954527366152242) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269903) (lf 14631329882) (lf 7969885250431186681906) (lf 1269903)) (node (lf 1646665) (lf 113261375242286) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 9298276037806919712880) (lf 15906709733) (lf 15906709733)) (node (lf 974959) (lf 1062968266563772504) (lf 974959) (lf 974959)))) (node (node (node (lf 4764803079) (lf 3260715) (lf 9002983960264349253640) (lf 4764803079)) (node (lf 15906218125) (lf 963883583041880142) (lf 15906218125) (lf 15906218125)) (node (lf 12470512453668972421138) (lf 6715425585324827770924) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16980484269) (lf 122606686879764) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 3277145) (lf 1098971775351734292) (lf 9731956875)) (node (lf 7852171301) (lf 1116971880478670864) (lf 7852171301) (lf 7852171301)) (node (lf 136903762043081) (lf 8855274923874838855732) (lf 136903762043081) (lf 136903762043081)) (node (lf 112434676557187077582258228) (lf 860285396503117862) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 101165808402568) (lf 119859854393379) (lf 1062950674377408548) (lf 101165808402568)) (node (lf 8389140533) (lf 85767544635420) (lf 8389140533) (lf 8389140533)) (node (lf 1827023) (lf 1117024657037197376) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812360920) (lf 1098983324787834936) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15100813469) (lf 107213927120940) (lf 9003074055346641010738) (lf 15100813469)) (node (lf 119310502125705) (lf 138550545711156) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 74773166325768) (lf 16577781959) (lf 16577781959)) (node (lf 9445859000902036996286) (lf 1099005865245966440) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740205138888510980100) (lf 3211577) (lf 909804095509135372) (lf 9740205138888510980100)) (node (lf 11745468561) (lf 1008926176385433690) (lf 11745468561) (lf 11745468561)) (node (lf 5704933397) (lf 900814488306450476) (lf 5704933397) (lf 5704933397)) (node (lf 16040911055) (lf 122609640030228) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187983) (lf 3539297) (lf 1044943972181000212) (lf 1187983)) (node (lf 101717107957911) (lf 95667980976156) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825607806998102042) (lf 963869282075836468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1135043461982748852) (lf 1004423674323501094) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14698111115) (lf 13087506460) (lf 1044953867785797668) (lf 14698111115)) (node (lf 516143) (lf 8043708243428550230044) (lf 516143) (lf 516143)) (node (lf 942181) (lf 9150566955237920948296) (lf 942181) (lf 942181)) (node (lf 16980599003) (lf 1098987168514957382) (lf 16980599003) (lf 16980599003))) (node (node (lf 1368103) (lf 1080971124630487086) (lf 9002983986652628320312) (lf 1368103)) (node (lf 15772377291) (lf 119859250413626) (lf 15772377291) (lf 15772377291)) (node (lf 136905372803301) (lf 1004423672310235144) (lf 136905372803301) (lf 136905372803301)) (node (lf 17249018081) (lf 801715503818244104) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 7305676339897124077576) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 1008913531129298998) (lf 9003002010946742485066) (lf 90068884532266470469812234)) (node (lf 16040714443) (lf 136352864600136) (lf 16040714443) (lf 16040714443)) (node (lf 16040943819) (lf 860288693293219852) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 3211591) (lf 7969885229540465754124) (lf 13624369291)) (node (lf 100617462112403) (lf 9664200720) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415303) (lf 8265105209906579554348) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248952553) (lf 122607492284452) (lf 17248952553) (lf 17248952553))) (node (node (lf 46732801187861) (lf 3506545) (lf 801731996492808228) (lf 46732801187861)) (node (lf 136901614297269) (lf 8264916049926136627228) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605853) (lf 981886979388473402) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926621122665) (lf 860288695843356722) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 270359) (lf 12080021539) (lf 8117513241818613563434) (lf 270359)) (node (lf 12027664488512367419398) (lf 11543248940) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8929278100447367282850) (lf 1117015860944044116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719069) (lf 1044950569250971730) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 9002839845076273135624) (lf 1409392645)) (node (lf 24741897609229) (lf 5637668899) (lf 9003056061838852423768) (lf 24741897609229)) (node (lf 1974417) (lf 131955757547606) (lf 1974417) (lf 1974417)) (node (lf 132507057873069) (lf 1044912086343999500) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293082253) (lf 3227987) (lf 101158828146708) (lf 95118293082253)) (node (lf 3557187605) (lf 810727103401459728) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882121) (lf 819754093865517108) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315731) (lf 122610311200804) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 3391869) (lf 891810587452260388) (lf 12282159251)) (node (lf 4362559541) (lf 6863008536317934354460) (lf 4362559541) (lf 4362559541)) (node (lf 15101304989) (lf 963880277192015936) (lf 15101304989) (lf 15101304989)) (node (lf 136905775456441) (lf 1004411580903374904) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1564823) (lf 16644595832) (lf 7969903264829696196658) (lf 1564823)) (node (lf 57730333745223) (lf 138550143057966) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 12818571300) (lf 1892455) (lf 1892455)) (node (lf 2105583) (lf 1044956072647655516) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9597689991) (lf 3457327) (lf 9003056017858387312648) (lf 9597689991)) (node (lf 61026049810471) (lf 1135020368882270286) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361344659) (lf 7600869300864496861228) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584211047) (lf 97862910623764) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3490139) (lf 1044932977064558612) (lf 13892706443)) (node (lf 12349513906) (lf 8265042144118633463824) (lf 12349513906) (lf 12349513906)) (node (lf 15101272265) (lf 963869282075672628) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028083) (lf 891817740720455718) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 972878685320429704) (lf 878300893047848976) (lf 990900775847247908) (lf 972878685320429704)) (node (lf 3557138461) (lf 1080949679992602652) (lf 3557138461) (lf 3557138461)) (node (lf 12986944728738600517664) (lf 7896134315027861192776) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445854497302006923448) (lf 1004413780866187334) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 303139) (lf 981891932693938220) (lf 8560181064089500958776) (lf 303139)) (node (lf 15638012041) (lf 113261912113206) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 860280996443275272) (lf 1908841) (lf 1908841)) (node (lf 8658067553) (lf 1099008059235991647) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1188989885118226436) (lf 3244349) (lf 1044912086343516172) (lf 1188989885118226436)) (node (lf 11678351504) (lf 1117015865977405536) (lf 11678351504) (lf 11678351504)) (node (lf 7852466261) (lf 981879282807078956) (lf 7852466261) (lf 7852466261)) (node (lf 1974385) (lf 120959097602068) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 3342691) (lf 1098989367538040852) (lf 10805715081)) (node (lf 100617327796375) (lf 10469507100) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 1135006070466052148) (lf 138003542139035) (lf 138003542139035)) (node (lf 7986896951) (lf 1062940778773078054) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946378261) (lf 878304192388087836) (lf 1062970465587003428) (lf 1946378261)) (node (lf 4362543137) (lf 1008892084881096732) (lf 4362543137) (lf 4362543137)) (node (lf 876579) (lf 963883575726997582) (lf 876579) (lf 876579)) (node (lf 16846250203) (lf 972888576562495562) (lf 16846250203) (lf 16846250203))) (node (node (lf 10847144907794593103878) (lf 900827139937992756) (lf 9003056044246666379320) (lf 10847144907794593103878)) (node (lf 1941707) (lf 138550948364346) (lf 1941707) (lf 1941707)) (node (lf 9150666052579048063176) (lf 1062924286098661384) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3219847) (lf 972852292208459784) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 7748434226463977652232) (lf 1597575)) (node (lf 102815948431499) (lf 900827140340645946) (lf 8560262143176444936274) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 123159127523406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 909832137485139980) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3424585) (lf 8117513225325939146764) (lf 15944059559941)) (node (lf 102816619585683) (lf 119856431841296) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164759) (lf 9150593961442522431532) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852679251) (lf 108858027065380) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645083369476) (lf 3309941) (lf 972868784883023908) (lf 10182981059645083369476)) (node (lf 1531963) (lf 783712101364776988) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1135009369000771642) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926621024345) (lf 1004418177570586674) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 188431) (lf 13087752250) (lf 9003001993354556440618) (lf 188431)) (node (lf 118211393167559) (lf 117659287601196) (lf 118211393167559) (lf 118211393167559)) (node (lf 860261) (lf 8265123247394833252438) (lf 860261) (lf 860261)) (node (lf 1153060609606975708) (lf 1098993770618060882) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 172037) (lf 3326245) (lf 8707754990291166740488) (lf 172037)) (node (lf 59926403964941) (lf 109964249694280) (lf 9003074085033454960744) (lf 59926403964941)) (node (lf 50033618231379) (lf 136354072559706) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104396091621) (lf 1098983321835044876) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537246853) (lf 3359063) (lf 120952453365780) (lf 10537246853)) (node (lf 64324987412501) (lf 9150404794865009737744) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769417) (lf 9297978767246163886132) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 129755190755364) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 3408255) (lf 1044932977064558628) (lf 14429905047)) (node (lf 3959857197) (lf 837755298235498524) (lf 3959857197) (lf 3959857197)) (node (lf 1826911) (lf 117653516222528) (lf 1826911) (lf 1826911)) (node (lf 141303956283577) (lf 945857083193573432) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2214830097) (lf 878300894926897196) (lf 8560235103986494619698) (lf 2214830097)) (node (lf 5973286921) (lf 109963242962996) (lf 5973286921) (lf 5973286921)) (node (lf 7047274535) (lf 120959097626716) (lf 7047274535) (lf 7047274535)) (node (lf 2056431) (lf 1062970465587028060) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 972854491231715340) (lf 11208351879)) (node (lf 11745452199) (lf 131954482479188) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970752647314) (lf 819749694476828716) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7449927759) (lf 122607894986772) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 3342685) (lf 945857082320945172) (lf 7600842263877932630150)) (node (lf 16376070325) (lf 1008885487811330064) (lf 16376070325) (lf 16376070325)) (node (lf 1794139) (lf 1135006070465888308) (lf 1794139) (lf 1794139)) (node (lf 139104933028021) (lf 1004413778718703654) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107389979) (lf 927848735286345744) (lf 972888576092618788) (lf 6107389979)) (node (lf 11658630516849915559964) (lf 900805693018800156) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15101305049) (lf 963880277192114248) (lf 15101305049) (lf 15101305049)) (node (lf 8389615675) (lf 1004421477447696454) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 878301994572759086) (lf 8560199078488010473528) (lf 1368227)) (node (lf 58829979639883) (lf 131953610063926) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 891787499385962504) (lf 66528037642313) (lf 66528037642313)) (node (lf 8658034753) (lf 6272523563778688778248) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 900799099506311300) (lf 3440961) (lf 6789167508031340363788) (lf 900799099506311300)) (node (lf 16107552912) (lf 1135043458626453624) (lf 16107552912) (lf 16107552912)) (node (lf 6241820693) (lf 900814489111822380) (lf 6241820693) (lf 6241820693)) (node (lf 1657395039200723048) (lf 127550328922132) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1543675923) (lf 3342697) (lf 1062964968028782612) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 117658213859356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 8265123228703135580212) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130775) (lf 860285396771553322) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237020685) (lf 107212853379100) (lf 1099008059235991588) (lf 51129237020685)) (node (lf 1663171) (lf 8265105201110486532124) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1135020364117213262) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 1044957722653294666) (lf 2072701) (lf 2072701))) (node (node (lf 127005338427527) (lf 963877534721294388) (lf 8560235114981610897478) (lf 127005338427527)) (node (lf 15906463885) (lf 14362001472) (lf 15906463885) (lf 15906463885)) (node (lf 1117024664621465800) (lf 105012755857420) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3318163) (lf 1098953083653881864) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1176089845ca6a7057421f84e8a6a30dfc30f8596a69f0924943433186e20cc29a6c1a3035a053a429c87b10a54d2e0d581b9029d4d2699a9347839606b40c75345a6724cf29a1c46908e6458a9a0c2ab0056088c99fc16d06654cf602d8208a677152c2a68458a67317442e687cea66f0864197429183ba0a4299ac1cb029d4cce5bd8d2b0676350a998c77106614cbe99790bb08d242fa997c47f08de459296dc7e925b54cb61c0845c91fb16f402785e700e623f4403c8e1100d055e0e88156a65704cc180532983be17241025327839a14ec991433386e20cca992c3710ee20cca991c16503214c8630f8099045d4c7e2cf85e6a63b19c43368596a637076c0418216a4070f041da9202a6330f0498bc59f07114c5620b83f2a62749cc40553118f7a1ecc3ab530f826a1292936c60f24da4952986c03b20a54c2e0d181ad02a14c261b886ad0d620cba92ac1db0112085a829c5a5071522464708890a087068c0d6815691e7041401e82d308e24a5442ad28d023d208e4708822909b1a5c34487ce908b224c412c87b104920a6821846d20a5205e2c285870ef91bde2e9925484bb16bc2e492ec83ff1f0c3df81ff04d9056e25d8558824f071c3f085410cb60dbc064831f11c623a449e89151052215449d881712264c1c12e80e901d619f433f820d0b7e0134041802f0c12166c10b8851109a238449087fd11e62114007857903f2049c37b81a10f62056c3ad8332a60f196c1b780c904b54c162a087e10ab54b362d18033259949be2d1926ea607169c30481db01064ac410a9301a4e620d297fd2ed0fce1f3a97ec37d0a9e15341d652fb8e6e1d243e7485d811208520acc93110b905560aa81a502b14be6089846085d30db4174406f806a0e1c037880511154b7e1b492dea5ef00d41c3420783be019c1338206a5eb0bb492a52f38a9a496c015816103754bc649e8854904f24e441352ef826a055a93bd27711594bb63b6876b0b2d4bae0ef8206a4ab077c92a52e98b621d0c2fc52e78ede14cc3d052e582ba13b2971c54103924b7c2ad92e1910623ae47688eaa5bf07241bd52dd86e21de496dc6630f9d4b662a583710ef61f3a96bc6bb02260a9a0cac6ab0b2e1bf437541938326068c0ca52bd8af24af431852d58b4207aa969c5c100aa0e6a968c071259f20dc402c93310091ffe07983d700fd07a62cc81e923d645242d791ed0b6247bc02087ff259b075c961c2cf048607b23ffc83d0ffe22440f491eb229201042d891ef0b324b0c1c552cba2920b3c8f752c9809e01ca47cc1d7106a222447c81eb07121b242f352c784a6038413d47598ee21f3a3aac7590f6a1d52962c90510714b0e24190e0a583225444452bf8b0215ec1e583a8a57b240449888f0a563075c01c824503d94a76303862c83d3452402081d703d247bc2cc929d11221ffc41e92b0a577075c167823503d94ae63c4862ea56f072c0a952b5870e18c4959c88d120b248448252b1859e07aa951c7890da507a62cc9149008207a495192af907a4ab63ff8891070d4a8e8a480410b324ab4923484ba546212a956d1490b661fd612191ec83d3452402081d70b6647b42cc85810af60ebc1d983c123a640bc02e83a9082a477430387f5048607a2955c239248d228644887ff107a491a3fad0e1107a1ffc44888350fea22848a480410b6247ac2cc85810af64aac8ee838b070e11fc1d783b3078247a48e9902f00ba0ea420583e7010a100c84752aba55611fc1fa91e8a557452402085b123d616642c0857b07120ebc1d983c123a640bc20a805d07514aa6385813f05fd4a9e07c807ea54b2284951c93111114a8600c801300fd4a7e450893110694a76870929b8b5200fc241838aa5331ae43bd82a8a52f11c40828120a52b16ac16981eca5271c2c09f84a4a523070c0d08559105224f4471528f82424a3641d8821921a2082945c8a11262202a491c72f0e761f3a433c867127a248a944c76f0a094a1e04780c4a50b1cd43a387ce8c6717241798063041118be319856d0c5d4a0e3038630a503165c33a86ad0f9d49fe047825f045949f62a78673083d1e9611e912e8f471e8c3d987a4a4f7108457d484982660c540a74007847a001a400c801109149e63d8867f127649de49e890ea4eb24c445048958fea2252939c931109549c644b88a2800f001c0018609042922e609a81ba90eb200443a47fb8ff622e247dc5bd07311fde3fb88faa4df1e2431848638ff6218a44bc7f7112d217e4528921116d210e421893310bd49b61f388a910a149ae3189269914224c448052678d3217ea454c7ff115121064988840a4cb2184931c92110994986076925f91d2497648a8816a4b704e409e802a827704ec09b802aa4b304c4097802aa4af0324075525580ce0822377c09304c208c2374c6ef0afe1ba25f0d255061a0c1c5f05255980e0c245e94d179a2e0d2c19b8c6918d614346334d17a4aa345c19f8c770a1a31e268bcd190a1a345a92acc7324a70cfc68a525188e611a48f0524f834a06b40c8524d834e06bc0c8524ba3e60b3c8a5524988fa11a48f3503987660f041de9038a48f075c0f451ada35a0b1415782c1228146b68d682b9059e44d28d6d151056a46b2922c46308e643ea921c479070949069209243005e00cc82c5243a4823fb401c8fdaa48300c401b803d1fb9) (ReplayFast.packedGroup 6 0x14ac3d053f7819203a29fac7c504d94fce28e87d70ab54fc632787710fd614d43d053ef8c2a08aa45cc54d11714fb6461848ea5df133497753a9a75219f2481c7f712054fae41f8892a7d3497c2ae53e7836a053a9f2c1d30ad14f8e10e8620a7c304ec18053df819a104a9eec77b0a114f6e259838f27b31be4096848ea7af04cc17f53b38cb24eca9eac0cb08260eec33f53d3a10609148cd53d182be13b29e7c1a7036a05429e6c05b25d54f2e2e492eaa793059c28353c78ba60eaa9e2c75d09d94f0e1f68506a783169c12292b1277f4b1431853b9a77210429dec1710ef6141a340c7c5094d19ee34087ab0cf54eee40c8882a7730f7420453b791d621629dac15502660c729d9c0cb08214ec62d885fca75f244c33f53ad8ede141a9d5c659071e104a48cc88512314ea69cf855ca74f4cac03f53a582ba1d749d1c43f09d54e862ad939f91d6245a9cac8ad10294dfe2e4933c903703ac40d867ea6f71fec44753758eba13aa9a9c8e7118612329a2d2df2683497c0755337870e20c64488830a657015c02c81baa63316bc2fc5261a4c24b7a98ac1a111ed206e40d8918a60716a49ca52e58b5e4d92971c39f094d4b6e06580eaa5ab1f5c28e8558a577044c35d82a8824f0dc4093529583c64d0247cc5a911f109ae1ba826aa5230dfc98a527f8a824a42936c6f326fd495e1b9932a91fb0eec47e524383be4d124a2c54326a5056e3ee815a92870da497149418a864dea49fc37526e924f601a931892731db496d4937811249b2499c375266d09760ef825c91e7075c4794931848a4c0a42ec60f10b924a62a192e4924300f494a49158b564aea476c1d725a91ffe02187fe91c3078493f428d83ba0a320f2c1d703c90dee1b4837a84b70dbc12d421383b6084a10bc1db042d08560ed821491af071492b455b8a82156a175c36d05d507e60ec81f883ef07640fb425986de09620f5c1d703d5079e0eb81e68423076c10841ed83ae07b2149c1dd05250a3e0ee828e910f00fc92144e98a8613a2276c54309d910462a38410905b221c4164885910e221242dc88710b5206e443881a834323b40d048b391da22ca43dc8ed11ad20664768818907f21ec41f481390f6204a404c87b1011003e470800e902323844084913922a244a458c9151161215e48a8856917b24a445e48c39252230a44fc929113d247649c893691ab24e446a48f1927a23c2469c93d11a522fe49e88be915b24f4456490d921a247246ec90d11b9233e48688ce90f3243443c4873921a21ca46dc92111b5229649088a490ef248443b480d92422032466c933119921be499886e8af324c42bc47f392621fca45ac93111691ec64a287b0927724fc3d848f792861ec247ac9410f6123c649d87b08af323c42bc483391ee15e2418c8f50af1068641881a0905f20bc0d0482d906606823fec82d0341003e3fe800e8ff31fe400747f38fe6003a961c1d70b464b0a277c54309dd13ae2a184ea89171514245448d8a8a1232247c545091d104e2a384128ab315042ac45558a8215522abc5410aad491623c9244a71f07849c7538583924e129bbc37126ed4a262a59288a67b077c99e530f8a9a4c3a9a8c1e126a14cc61b89330a64f02e499352f58ba64bd296fc1c7260949563f292de83ff183c92a40d981b207fa97cc6bb25f14ac62d392b0a57f017495f529983c64a62136c37504d9107e2a7841e84530784114422d83c208b2115c1e1045514062a5850087e70dfc1f942fd86e60bf2180c37306010c0e1b9830288b30e0422c433586e20cd2197c371065d0cb61b8832c8413077c104420583be0812105c1df041508be0f0822e8ddf078437742a383c60a8a153c1e3054d11861c0846088b70e0422d420383be080a1d5c37d075512a62a684a8894f153425344a58a9a129217dc37305f50bfe1b982fe8557078c15542a583c60a92154c1e3055108c60f0823087530df41d443a586fa0e921d3c37d074d117e1c0845e8943153425044a38a9a128a2b4c5490ad114262a585088a0b152c28245038a96140a283c54b0a0d0eb61be83aca70f0c649c3535789a24d5a99dc38126754c860f09320a527153494952d783c64b5a954c373255118ce0ef8632840f174c103482b905606829cec03f07114e6e2028192a73321b4463c8ed118d21a64948868a72f05940c553958da24e4e1c493919122247a8c3c10326bd43268649186a71f0984049822ca71b18d431f859684d71f3c13581ba875b019c2e983aca717078c3b8876b0555035606c80d500554e262c4801f25d54e1e1b9870102660bfa9c2c5410fca15629c1c47708da120c87c53818ede14cc3cf445d87021172864c46d090643229abc13526ad033e06781baa6ff1f742a2937b087e234c46a893d1272238c460815b032e12329bec5af0bf94dee0af8769087e13aa9bcc1d1029d4dde3b8832ea6eb0894197455d8a8215729b9c4bb096230d29b8c54d0a9213729b7c5c90bf94db6882847f245d4dae33286630b2d4da61b9813305f54d9e47389279252249a7fcc5410386146c2ac4fe79fce06040c18fda9fcf3fe40be8fe6a6cb17242fc5363a21a11bc91353618f6a1ef43cd535f807e047c9aec8450711117635d845ca6b7058c057818aa6b31fa4322879ca6af153438383a1094d461e865846f230d4d56745846f1f45)) (q (ReplayFast.packedGroup 6 0x36ee2d8926691e702143c2c83d102202a21b2c5bd072909663c2825909063be212cd4d51d1a00f412c88f3055a53241b28835107a056441181191d96374c6dd82d50e8a3b3c19d8355052615bc34e8eeb0dc9374e76587850af616642d88ef108de3b8477a83c11dae374a77ac365107a2244746803d070d3b5e1d783b31dae3b962488edb80ba0eaa6ddc7851b7623ca765c78508f23b92705c085015136ee2378ee129a20b5a3c2d4d506ca23cc1568e8d007a21522dcc33b06aa34b21b2ce8d11e60ab4a6494a286471c6423d86d084b353247258371035206c4a5b8ecf2956382c0c5817d161e2cec1908ecb049652dc7678e4b035206c4a55818b06e2382c0be8b3b06420c8c1b98b3905123a349cc8ef10b4223cc15694c9007a07b441d887906ca0dd458f883503ae36ec1b38ef51db61e142bc85b90b760962a55d4b71d9e5324a5594cb06425332a5bd4d1296e3b82a66c2491d9552de74693991de2168447982ad2992392c01e81ed107a11bca6953999d1a0dd49cc8233296e3b2c11c94cd1de952de1198e8d29524fbca5b5399a7323a34725803d11e60ab40f6883d107621e4a6c8ef929ba534ca7083651dd73a3447982ad007a07b441c890503023bac3cc8ef51db618c2a69c82329a553763bf94dd29c3536477c8e4b0b6211e42378ee51dc21d04a6fc6af0dc9537674688f3055a392c01e81ed107a208ca6a812106e2536e1a48d14a9b33a3447982ad1c9600f40f6883d29af224494d54d3a9a6535608281031dc2534476754d39d1a00f447982ad023d53461b88373299f044c35d82aaa99b1a3c13c4edb8c123b6c765480d901a0292a64ce8d0466090c11a94c8a9970dc45f2485b84964fba3d8c3752965096612c885b0f6152ae1b88c61295652a61b883752951532677a8ecb27df0dc41ba93eea98f1ac415254c586763342a61d4190151530604180a89db70dc41ba86030c0e08c404c8edaa97f1dfc37654bd8642182498d480d901a20e2a56d4ad03d552ee35787990dd952e65938b25067a2cd2a54c08f04514a361dd85bd009e0e6a769c11f251a07aa651c3b30b7a4c7a479c37106e63a347698ecf054a4b5ca5486b11dc2392c6518ef9046623caa56c6d1121a20ea769ce8d056a52b4651c37306ea3b4c651837119663a34627820f1d9608ac1148615011e52de77a82451c1552b67698373196a0dc465987c30f760c8419e833b1d9632fc591824b0a761e82a55c3211d954e662d68e8ca6a712ac0a84ed39da63a349a993991dca392c23c94ad0b4216aca5554ad9c9652e4746803d295a047c410883b03da08cca5b837501f209daa5cc37106e603f408182a31d9d52de9cc94b5836e06a40a85399a6a60c147468ed30e1e52b4255874d029a134c7258ef11ba600f42d088fd178a1be409682eb2732123aa59c69904fd4d4ea568ed3036e06a472581530956134c26c8bbd178a2f0c5e486f9025a11fc2379353270952c692f948a9da752b41b98bcd063a3b4ca57c30b177952b6a548ecf056a3a32a54c37106e652a2a55cef10e863be2a54c2a50d62392c77c82d31d19529e1b98375294b016c101475f86d61d7c4785453834e06bca2944558b0e0ea422a84a8a8171ae4a0554a3807a0792a50c1d3026a15a43da84a6a93f1bcc25b8722a893177c33d540f8bae51241ed48c5819a503a45fc13502a110460e380cb08221572458c0b9039b07340c847ab8196231445f88b111c6104c3d5948aa93b0ef498f549b80e64b3c0f5450582e21dec28254998fde1d4aa4bd3bb06f5525632787a0a9271c2418154918fae143c2ad548f839e15a2a46c7e5291550be0e3942ea917071c2ae42eb8df204b417554898a3a30c2a43c5ad0711521609d802b052e0bfaa41c6590cf952063d68678a8ff51fc8fa871d247d51fe38c872123f151f62ef8c40a0bf06040c1905ea8f704fc25454798de61c9aa3bc161031551d6088810d037551ce1eb85fea8e30dc40b281baa8df059419953ed825a4fb2a36c08f28d5510ea218386a8d7185411653d18ed24f42a10c16526612afe1838abea64714e40e793228c0323c4a1045ff8bfe15ec30053f3819606fc9f99469a4be03a2a33c165284d519610c8332a8c7010c062545ba8b605ac15154618b661b9aa2fc04d03f1516e96b945b054951760e193f2a8b71ae428252998f7a4a6417f44118822516645888e8a8af030c991545585f61c1415454538186062aa28c13f094d513e09a84a6a89b0e041bf8502a89705940c753ed8df20ba2457d3ed115d512603580eaa72b4e54075544782ba13aaa22c8131125510e2f394418fee222aa06c371281950fe066820d281150f60998152a877059c2968190a87315f42c686eaa86f16c43755435922619eaa19c8d511c950c69dd9254a85f032c074542d8cee09faa15d3eb071150a609a84a8a84f086499247f990c61fe2a12c16102c600aaa11c16703215086487867ca83f059499254078cb6032447188e925e249744899307280e03a2a0ec7b50f7a1e82a0dc6312833204c48554178186193c99181910f42058c3b6823104a150563b887a0a827190c3d054118e061f3aa07c661082150363ba833128171ad43e754098cc2096aa03c23f0cf950162f394038fee20daa00c88311d615729ffc03b01514ff630e8230a7f71de419953f98ede) (q (ReplayFast.packedGroup 6 0x1b443d88e0510aa246c722837106e60aac07e94d11d4e11b434f82ad100e217c7678ebe9bcf093c75f491ba9a23a9c236869f0b1a3b2c748891b1d7e379c42fc40707fe3acc75180890c1e1384226885f07d1379e48d8ebf29a23a9c236869f055a00146f3888f121a1b4c3c584071d65379e753846d0715246e2c68ecb1d221824a688ea708da1a7c1568789047a1b4c48d890524dd2156a68837106e60a8c15280fd0d62215248fc3c90bed21567628ea71c8a06a40d882d1123e215475f84071d66063c3c581811669247e3e187bb0f3a101c3cf4855890600fc1b882d10f123b3c6688cdf123e0cec967481d9d9e201ea6b891e8f6316a436894d106e20dcc76286b1055603f47538e4508de00fc2cf85a50ade08a40ec837106e61ac415582a500360ab475c8e051d7e0964748811f103a22d4225848707fe3a8c04487f3009a01546e68e9d0b8e0f441d546d18b5a1b44403804129a208a40ec83751bce1ec47ca8f4f05a621547254f4fa9a23e54237810500823f3c7cf8f4f1da5392e7258920a54718243164f658b0e15fc2fe4f4f86e20dcc15682c7054a1ac47a74eff87164acc3164e3f86aa2f926f3c7b11cf9201e40380f51bfd201e1148e3f01c20104a6882c703d620f441188071dfe3d9495194cb08de03c46f354cba55601041638ed2a55703f4a6652a3a9a2120c07893991bcd3d9602082c703d620f441194d1255538fe02094d101ea388c6ff8e171eca3e7c71f4f6585a63d927cfc37106e61ac416a82a49ecb07ac42ac471020a215277fc04d00d93b3e238869f254509d613a85fa9d970dc41ba94d49cb73bac0f548f9809a01ca368c04129a20dc41b98ecb1cd637fc368846d1d121ac415582a5002a006c15682d511da20f444888f91f3e371a47cc1b7035201ac0a746d1808208a43688dc7009a0f04a6546d180820dc41b980430da23a2435882ab054a006c15688ed107a22447b283888da353447358041045216fc0ec837106e60dd434f86d1055a53d415182a5004216341188e511cb60e2447c888b0af21fdc30485e51d9e3a0a72dc3bd029a39c2368c04111da20f441d8891121a0e2436883bd0e3639c40a68e5a9d970104a68837106e63bfc476883d1076208c448890d1d96120c49e8389077a4e646f38f8b029a047c79e80fd0e360aac34e86d0a733041408f4ecb808223b441e882329a23b2c955ce23020a11bc08f4f29849252a2765c041045223b4a688f1d1d96005400d92ab1bce01341e08f28a55720f44488f9f870e3d961d78f2f81e601fa78ec83d11223c66237838a9dff0104a68837106e60dd415682d305460a94010858d0d6208c471f8f151f3e11bc77592470472374c7ea4eeb907a22441c54ecf8cee0dd4078824f04f909661b883750c2a5352115c37504fd08a612c93990452168478e80331dfe3b3c11593990452168412c8e13080a4aaa767d3991e3a00cc11582290b42096476b8ecf1eca3c647978eeb29a709149234effa9b20ab4a694ecfa7323c7401982290b423b3c12c8eff29a753ec47654c989c20fa278ec25904563c747b2d4dd04b13c3e0f38ef5a58a18b2115c259294e3bd412c93990452168476b822b070e224c41f8ef5273253241144ef584b2529c77a939884530964a538ecf1e1e08a42028fc684534e6476782591eca08cc11c82289ecb3b3c6f88f0f29fe3d94446890529d20dd4316867729a53c3ea7f8ecf1c6a53f49cc8ecf04b208cc11b822984523c3aa7fcecf29d553f676793991be200cc92394fb907a22447b2d39900663d941c354f18066491aa74c6090c0e3c3ca558f7aa73353a4a7893989c3f383ca558e1ea9f316f42f253999d9e3ae41ba825906e6080c023859f1dae529c1158387273237327b2cecf04b23b5c1e083b51ec93bd601e8ef51b8d53de357932ca9eb0b241698e5aa9e71e3474652afa55e07aaa78c041006a3732a77c58d046153b63a085f6a99b0414765c37106e6534415586b11f3d377601a94cc9097212c1c3422b87660f046ee422986e20dcc1ba822b1d9608a2a75c59f0b5a3ae2a74d4a704b1539e2d987990dc953962788458a9c7120c8c3549b8082538c0f54f6d809e526a794c03d29351b9e2c686e69dff3bfc15694d91d2a0adc7224eff855a539415a94d91dae3cc47b68eff1e513c76a538dd89dff3bfc0208f1d248d3bfe11993ef046a3bfa78ec3b30b6620f441b88910fee0e24651870f0dd61ba435787991e3a11a479354e5855a536415e82d31ca9500ea0185e2a9c720dc3fb8ca2a9c350ac0f554dd86e20dcc1ba820300360aac2c38204a5573b5c1b983751e323a54797820329ba1614020837106ea006402d82311bb23bfc77592aaa9bb0dcc1ba8204a9b30dc41b9837504170a9415185870036082a7b6c37106e63c64a638f6ca9ab023c11854d381ea09faa66d399070d3bae01a8eeaa9974e6449e4eeb8776013c77554c9856a23b2a5bc04f100601caa55c37106ea501630f809904614e66449880900e54ca677592469d9f3b3c12c52cf9046048277cc60f07cd3bd601980311c890c8e2ce82bf06453bc62d0940511d93bae96780729dc34b3c92343238d420c8a76bc37306ea174c033820a9d9f0dcc1ba93289d97161400c820a9d1b169c0f692c52505392e11982769ba70dd4349824f01ea09f212cc2591c95) (ReplayFast.packedGroup 6 0x52c0a281ba9673059c2844b238396062a58fc0850c0e0f9a562c609047e4c6a48dc3bb2409218e1768208909f16fca2f483382fa0482403c2ed054d1ec6412811e8d4f04d425146a587620e1a1fec7bd0f6a0d9e371879c86c71c2ca3d435f810608dc10b930103cd0b96042860724d60f9a146c21f02da0cb2109c109056a0a4c10981ec851300f41908103042e213c9398863106a0a4c2b781ec84b34dec1c54257808216b41c5421382b220d20f8c1090d5211320d0c799010f16cc376400f801e1b440d481b10342384c6ff818b008216b415a8103042607b441a883d107620e441b883f02b2208c4488879120a1fdc12c82d705ba095c14985730d3a021c71d81f10e1e1d143a18e29293a38d20f8c5b329ce1b94717877f03020d8a043c15902060a4c34e8575051a49cc6d8822903b20dc41ba80871c1e387c941838b070e18b43bf84791c521d14372857d0b6208c471a80810bbe1fcc0f88caa84af040c1b983750642383c70f8289024211bc23f84791c4638bc71486af0e8a539c71d9283067a2c7c12b8b3885130c8470f8e0f02060dcc1ba818106920cec71792831c761e646848caf04af0a2411481d906e20dd412b425982061ec412a82e50642096470742e586e22eea12cc22903b20dc41ba82890676329412bc1f303e220cc3f98603010208c212ac1030231084e11982350486383c9f78e3a8343003c36881a082f30b8c188408790f2040c1908ca7020608a41b383210c12084c10b829306c20d8c146862b04ae095404386a50d4e1f8c0bc82e52629068602085ad04b20ab416b82dd03d620f444881a11caa246c1c541a1808216b415681eb1072241441d8879106a0564939883f16460ff40d08233046a52a472841a183423ca472841a18642068410982110aea003414941a18642374c74186090342085c006828c834308a40f982e705ca095412b83211b6a07641b38609042e20cc04386a7034218ac1b083630fc6070498a41a18642201c1af87d9045207cc17382e504aa095c19081ff1cca36d40ec837106ce18243c68783042e20cc73b88f7010e1aa443d81a11cd613bc0e284f1168631a405b8ac4900f0dc471f43fd808216b415681eb1072241441d8879107a208c41a815924e608a41b8810308fe11e4627823506420a340ff82930aea1a74109821704aa021c1fe880717ee329e15683711c7e04621fec37107fa329c3a28b95049e3eb2653cca70dc90ff62d98fbd07fa3e02653c305055a1dfc1b181791d9e36fc3cc8dc0989f3ca423f84031e152c8e15689378b5a010472d481d9dd607b212cc37104b224dc72a82b5198e0c8440e49378b5a01041b882cd198e335419c833b03da20f4411812284b3096472a891b88fe100c79349078c1218c2403c77f0c6109662d6804104520dc41b982b5100e2074081846f090611fc23c825905c632cc65a81eb067621de41e88230231096612c85ad00820dc448d89070486181c0f68839120a21dc3188c51125f0cf4629425984b23c547838f0b0b6652ea483cfd51e963e6c7d68f110d5e1d144838eca90ef181c43b491b923652ac7658f851eea3ce42be858d0e8a1baa48dcf0b07fa3c12483c57d0dd521de318877f04923c547808f09103f1d14374481d8b5a010472894a904b23b2c1198e830c0615f42c681ed107224149378631297e3a22403c2b506e2201a2ccc885125d003e3688e951c0a2c8c74c800f1c8a00fc40e846f090611e47538ec51d5a1abc3a286eb0dd205342cc857d0b6216cc3bf8dcd1d963ae475f8e91078208f430492b4903b0adc1b8881f056e040c40e481f9d22201e1908bba801f003c7224177921a241a007c2ad1d323a540d481b1020600fc16e817702ea063c18d8119103e201c007481da95208cc6274807920a21dc3bf87991d7e201c7488321047a0d8a007cca7001e3afc119823d29523a42007c91b194e3afc2d2803f020608a40ec8321103a1b942bd83fd1d4602240ff893710a2102c448800f070e011c02a83af07523a7240ec03f02062072653c03f020609642d98e910dca0c8440ec69d0d5e0a4c753886508de4b3a0bbc6bf007e3a6440e846f08fe11e47538eb31d5a1abc3a28de7046605dc74882591d963afc30185850afa1694372877f256a0ebc0a685fd1b9a0f0475c417786e20c8457a832104520dc41b9837502f205dc6db8ca7195232ac1738f4f8fbe1c9c497888506f536de6db822906e20dcc12a8bd11d9f08a41b382e50342220c1b88be517ea392e3ef837a9bcf0dc4a548e9106422e5411e8e4b0f323afa40ec371103a52a474883211bce2cfc1a88d149c970dc47258b4b06a62cea725c37106a20d7468f4de786e2319a430c35518d9207608182ad10c215d42b78de704662072430c2ad020608cc6278e91064200fc149886510c2208c931812103fe060475183fd1d65313e12c8ecb1d7e180c2d2881c9647381474a830505ae0abc11482e306e20dcc6598cb506420ce47488249189d246e7488ecb10bf15f442ac58d0dc9201e2d294a91d9608cc30186308f630dc41b98cb3196a0cec59146d1a9a21b443d88e051d4e215415688071c8a4aac2378dd31c8a3ca47488ebf0c1208f440ec03f06e20e2c449888d104a2414090863106aa536a403c6d10f62381442a82ad29a23a9c72288071d22096440e8ebe900f)))) (q (q (ReplayFast.packedGroup 6 0x534a1afc10716ea36cc3048f27191a028c2d0809d0f821ee40d9825106660fd43d08f131e0e18c41ad834906bd3c4e01c94c1161a2c6c4088343107a4ac2783c901121649cc41f8ac506824ac26d9c1071e4e394a6c8c62f258a4ac2646c245046e3c4a5bac3f7020d2db61c594450151240e2a4854b12052c561e092f69207224c4468813120a02a431888f582ea3c1a464c1750a791c5e2df804d03ed1c462d092468d9b240c2f2460b8c2a08ba2bbc5bf0b7a154e74783ad1d4111161de8386872707243f2837b25c24e120bdd445070d041e0838e69072600ec051859f07660e1c2008e87010a223448285490a9611140ba853d0efe05ea222c4011d0e00ec051859f07663d2c1c343998fe611142bc4393820e39a473180a3013a15240d581b30a96167c01d8129070e100474383930efe062c29e4393911a24142cf817b848e4a0a094c54d0a9e0ebc1e083a700ba372a083c09d014615340d581b30a9e323473d8e69031a3a2c2ce803b08fa0e2c44988091b22041c73183ad1b1a393c6e5804d1fa5041e7458e7b08fa167401d838b111249d4042809d035606cc0c684ab07320fa4306860b0aee15d41f2928f112a15342a583b3081e04a4083839b1ad2013c1ea8dca820f11f42ce803b071622241c981070fe504a67458e7b08fa0ecc04e81ab036606342a58b751ac22c5421880a115b9041e094847d0b3a00ec1c5888f11ba24346d9854d0a7e152c737838125f23964083817b0de61b320bdc48d1192230c41688f502f6154c2914399a51e11f42ce803b0716223c4868889112a36cc2a6853f0a9613842718e6f07024be472c81dd0d4249ac38887170af2182c1ef88f7118e2db4245848d0766014c1cc4b6d8a9215342a78d810a222db2947c54d0a9e16fc2de8e4f075a398a935c6a10d9b1e2c3664d919d1639ec23e80a30f7215243e3854b1cea1d3c38c8d911b2e14445bd526396ce14446b94d8d8a9a153c6c64fd3878201ca7e5c0cb038e4fa40754fbd8a9a153c77483ad1ebd3eee2a6854f1dfa0eb47b84f9b81f210ea7cac6150ca1326e9cf867c991b395404e81ab0366152c73d8e69031a39bc2708c8d08d22dd2646c1831cf52c5627085490a963e546468b150a36326a7cac4e11f2a3a1c2cd86071b6249d44808f998f1a4a0a7cac1830a92152c5ba8b830a32193c5c24f858b4200e40f641f189c207c27c0c5ad03cd3dfea60944520a53cb6391892711e93af602a85c107313a469b3872a9d03230c3fe4e5ba54a414a051c0a31d79064630388b70ff6229444783e90006414a051c0a31f763a047cc846903223dfc72d85a50c0e0104829888d120a1e3412186309d03028c7dd8e5b0a9a152c1c092f91e5a3a0401f847f0206414c44988250302046a71cc05d25f9028e74885490a96028c29e8175080638e401d81911efe021472d90531e97224c40982470151028e2018e390efe00ec0c88f7f010a396c2d286070c46028c3e087b90f3a091c72a86311f322404484927511220fa421f90529cb7396c71c84051f95396e7e581911efe396c2008fbb1caa3e64740809d035606cc2a5817f031a13842358b749cb73f2c72d84011f75396e7e981911efe021401d8e5b1d0205fc054880f104200dc0bf848105a2048a794c58d08c11ec63d88892832306441fc8e389b2715242a58b7d1b2614446cc41919e4e0fdc7e5809d1d7a091412883f51f9602743e087b9035606cc7dd87a103221e340c18b1a9e4f152c2a78f158132187c1f94f118d620aa2785c037020a11bc74e930c9e0f1dfc29e4f058032031277fc54d0a9638fa767c04111420e2a765c6b10dd93a9e06694089b4710143d040a39d22028a6c6c3cf1c5d028e051854b0a9a361c2a48d890f821ee40d581b31f76368c2888d8d16e63a9c7bf84e11f324cec357818d080a1e6a753cfbb0a9a152c6c385491b1214445b981ab03660fe40c840a381460fd47bf40a38a16152c2a68d870a9236242a78d7707c23a9c6c586590802100c7e58e39261a00ec44988131cd61f840518eb3838639942ad4ea78cee10042018fcb1c7200ec1238e0e9d233a447404da38a9a152c28785191b0d36362a6854b1b1a14346d14e9d908a046a466c4c3111723344454e91890611bc7e98e551f3139de3f18659038a3946728837a9cd71f8496f8e65a73e19fa72dc2411d7939469d788809c6b12dc25f84bd1b11179e71c8e350b3e3944701803f1cb60e2444587f70bce1c3c01f8e5b0712224c4128e651c860b445e14e658b661ba437587990d5e1ac47198e271c2a060408282b702413946728803f1c0539467288e389cb7120c2378e431c4e3956357933a9ca30ab471a859f255e382271fc38125f138ee70e83ad1c1938d62a6854f075e0f041d98dc51c3a38be02e83a68bcf167c2a6854f194638741d68e0d0b7e179c1d783c1074e01746e245398fd614e4a474e2380fa0a0270fc50f16e9384e3bd81710665383e3038e058b4a3bfa6ffc067278d379e2a085190d86056c9b387269ba71fb43ab47598fd21d626e0c59f087619dc1c18dbfa88217926dbd475265936d602a81f69b630214a644cb3846e406a657ccaf057a0afc7f64caf9fde0b4c8014cab8b8e0ea2652c241194932a6167824103d9329e3b78500994b0b340be928f03d931a6116858525d5313e04280a49687) (q (ReplayFast.packedGroup 6 0x167c273804b0766014c792810326be0aec75840538122139c02583b30b3e3bfc7c78eb1020a0b349af405180a614fc035809109ce012c1d9859f007e0e2444788cf11262094444889501f2014424488330bb639547558f1f02060aec9af4833837206ac0a9471f8a222b72028c091009601242a6854b0736131c261800b00a21c7c390811b038620cc2888c32906715344a1855b11d249740758aca8d47309c25a8c2a8a7f15cc273c53f15b6139c98f804b0766167c048803f020a0e244498825107e238470482c3106514fe29f804100960ecc2cf85d7025202441c48893107e1a8a29fc4e71c123a6c02583b30b3e175c083803701220e244498809029a14fa56dc4e700960ecc2cf8e550bae389c083803701220e24449883f0bae041c2cf8e551d560b3412081e691c30b1c0f545db85aa1f040d986b105da0a9c152801b0bb5139e02583b30b3e01242a4854f0bae139c094803f0712224c404883f0d4603d46e083d50a7d1a8e16681ea8a7f4b246e844e78bae024409440538bae04a40298ee900960244351859f076614fc1c4889310124d7c74782c71daa05349648dd480a7175c094853f0b3e014c02583b70a9a02441c4888f121a139c77188658912357a273c54d0a96139a351c54d0a9604140818ee31c7e3b4229fc0411d1d112e000838880a7167c4328edf00960edc2a6854b00a638342018eef08e60e0c447890d08963b8c24484e11b0d112e2a6854b0bae0e0497c8e551da2112c09440538b3e012c2eb88651dbe0edc6dc80490a92153429f854b0a9e041c01b8445012222244478895116a24340298ee309cf0e0497c8e551da2112e1918efc80a704142448d891b0e35dc1cd844b086210bc27384e5081e103402986a315b6362c0e387e1262921961fa85d707f238340838eef1e4e3b3402583b70122167c01f838907f2224c70688130bcf020c72945db8406097c199409181220b342ed80910096179c72a803d0b4211bc1d98f6d1bd1179e2ed8e550122168402585490a9a11e42378f8f29361c3c1ea84dc8bb7024401e85a1009615342a5848307664d5477e838125f2116c99d8f3301fa006c2c3869d0576176c14882e10411176e9568864812302442418ec8812311bc72a8eaa8097012c048455380420fca048c54d0a9e154a025c5d70252176c02580911bc200cc2d082cd1da5012e08281031b1a4ebc35d804a875b0bb418e4289835606e49a940918b760eb42c28ea1051238ec07980430b423b6402d85870092175c03f83af012201049678f6a888322841c3435f87aa054a144c3ad0b0e175c2d0835e812302447ab81d71db215342a5824f0bce238401e8d8d059a3c0c11a860f011207b41448835107a012c2bc88231dfe047c9d78441088632521afc35f1b1a0b3401e824102fa36f643b81ec9b1b15342a580fd020a11849d745bb87963a1a1d6ce391d420eb402585bb1e6e0b042eb8129075a012c2d08eff275e15de01e8f1d03d50eb671c8ed900b606e43e38283075a0bfc10443ad9c723b6499e93cd1d424c7c2d082bb075a094c76c805b04be3c0c2bb8e3b10c7010c7974577807a15da1d6c3ad263d15de11b808303da20d49398159042a15d4a2f43ad875e0aec2d0810307aa3ef423c935e809316fc2de83ad0aee012415a804a809316dc2df85bd009237846c685bb9c725112024c049095601ac2b9c1b903560542226c2ed054e006c4314049875a16f42df80491f760b3c2bb404b8a9a153c9e340498b7a16fc94783c1006a36f42dd856b0ae614fc72a93af08de04141c48889112622d441288090896113408d815d00ee01cc0df804b00923a042474d8d9e6e0eb41608576875b16f42df931f075a176e241846f27de3eea1d6d31f0b7a16fc2b5854d0a9e4fa42ed83ad230e3b4477f9441275d176e98f803f0ad636342de85bf0bb63eec9f48389111205642b985b71db2517c8c38f1b0d620b54153801b0411517e17082ed1e36040c14853e98b7a16fc9f48fbd1b1a0f040a68de08bb74c7c01f85db0aed36f62a6854f1b7a0eb46dc45db8ad653842b585730bb652b2a22ced900b6218a9f7ce55275d4fa69f7856b27d215daa20c10526bd4fbe2de85bf27de3eec72a8463275d4fbe2eb847b02514fa602083bd29c14f1e78d83ad1da136360dc81ab1b1a054a9d7c54d0a9e3b8c1d68f5aa63f175c0944d8da6964c7c77f85bd1b1a3d6c947846f275e04142b5811f104220ec0f58576a75f00f42bb531f83721f1c17f85bd0b7e16dc9a58d8d267a3b626f0c54d0a9e37841d68dd49e6f15342a78f37075a3b5271dc54d0a9e38ea401c84110054c6e02094e08aef15342a785769d0f15342a78e2e8bcf041c20285e68253041c7018129080a3a1a980c5b30dd54bf602083868253028c09492fc8123152c2a7809107e54bf672480a30b420104967c387112620fc935c243248d49867378e3f1cb1240e0e39260820f041c1fb89029ca708ec5bac1830151240e08380a316ea49ac7938e530b3600ec0948903070d49ae0518b75020e3c9c7298e7b0c1208fc2cd803b02521e3495a4f4b8a2e14746c749038c1208fc041803b12053c4ea20931e9e0f0ef4a4e8db3a8820e1a5bacec306bf2dd41af8e86991b0274128412982520ecc731435f9b66041c7938b75191a00e405185a106be05d4a608811107a) (ReplayFast.packedGroup 6 0x2d5468c83491a9954c649395309a371ac41534b339666337468d834116ad560e3ee87df1a9103460688068ab0341241da9200aaff1864118557d8a22146c6b0557b8b960e920eac1d50ad155e66a88b570692346aabbc6db26b1558e19b834d069e2d2a6d6c0190461351e6a39563096e12c469a4b8189662e0269bc4bf096a34da3ecc7d91b59342e37a8d0a99731bcc65c55758b4a01baab9c34d069e2e32667c34d066e2d22599d57316660cec6675573869a0cdc5a3554f8b12553aab8c5df20a255be1da9208aadb023404581baaad701841d452038de60e3c901848eaad318641164285850a4fb2ab3cc43096630e2ab2c4d1289d558e69d84af1a85351e6a38d37097a34faab0c295266206b417f4fe587823f9293fc51102ba49faaafc1c71bcd4ebe9d78728a78f0a749e346bd8db61af2aaec9cb1392165aaadc8b31105555e1c795570ab955662e185faaaaf51649ef5555803a0ea2a97c3152a5d554e2c3858d0ce955461c0837d06c6274a586cb0d16160cec6284b0d869a0cdc586554f8b1e19d2aa6c6110ca1552e0b28295066155260ef81e305f9551e3df87b70f3924ee46a893aaa8b170c2fc466fa1c2157c871466b8cde19aaaa1c29d066155063e986c30e4d54fe23190feaa7b0d6c587553b8a7a1022a9cc5df2a61210e4218292aa6f1294250813d075154d60f183810d76165a4edc9d913b6165aa99c29905fd54c618580aa82af04cc18c8156aa5f0a649eb552d85a245caa95c2bf227554a63b4815f09d5549ea938c9f09663262a93c4bf096e325a3d4c3b522b1104e06584128e5b177c5d247298e5a1ea4394552582ce117aa91c6cb022e1212a90c6c90d8a30c2a88c4a72a2212826bacd751ace1b24674551f819a104e0968412aa3b1b2c5e6551b8d8a1b0c5e14413871e1be420953c98a664f22a8cc7dd0ab9545e010801b01bd545614a92a8aa2704fc18154bd9da23b4c1dd8caea09704b424650258fba311a768ced1297a40948be4caf995e412a812c2bf05a644fa457d00d057a4092209c8af0825544609c845ea1d743ac1d99104aa1f0a5499845078a0e14040b5932caa1b1f842ae550b8fc21552a5eced121813b4e76994bcaa0f177ca8355098a56141a901c19f082540e69019038aa0f12fc3f093a50ab954162e0839caa0705c40b4845eaa0304fc180520587664812a7fd1a107664652a7ed0af0766426aa7dc03300723faa906d055076a4832220c041088153d692f80e49b6b17046da53b991d622cc2aa855d0a1606649dc54e1a8ea117aa6cc74d0bfd32be6578fff0576409aa6bd29f07d10d9e3df87b706cd534e169848310392aee55d830915695336602830b17bd532e0318208a99340141e0914ca97f47d41e09034a97b457485c82bf226d52ee02c84a8a7df1f749f754ad82e20cd2a53c06725d55286026806ea09732bc8084de78dea379a81cd0392095527682083b320ad126603284990755526e76a9110a91f117c2544f0580223c12a2fd45f200951ee8bd83b322b551b680883b522b9517e1da9142a8a31c6c91c544587aa157c21d544180420312a1dd47508c14fbe25f8e919d221572055c6f50e55029e0558003014d4fa61e8805d19554f569b3855ca78f059419853af924e24429d2c8e9122619e29cec891162909a6134867498db4e741a7833718d94e76630834318f94dbe5cb8ba9067a2e52038c0350782013438b880300e14d56604834717c94d4e02e83a89b7f36fc1c3533b98120d7457b531f82420034054531597522bb41aa8b96a5fb00641164e538066394a783c59f1e0d3c3e2d38f0e84271aa41094db79caa36da948c61725214ad62d292b483e311a40f84adb8a1a2b6a78cc03f1e31111601d84448d4b00ec3524ca5807232926f3c7d31bcd49b625a926ca487529c9214e3b821e38ea45bc1c3116d20762d6881ca5f300e4a6948e1807a2382273c59f09cd1d661b88758a5df00ec1c552838b4a4a0a967c23d29794ab628a93a4928b14544a2415b8a82056a947c5ad25f93db611f8f6ca30f00cc3885185899a52827dec1cf287524fe0e992ee90bb1de449f41db83b62172490c1d712413eee126946c962b167c58a4f858b5a11fc40e4f6d8106182410a4f578b3e3cde02081ea9e5f1c2ca284f278b621d041ec936e9e3f170c2e287ce9e3b1ac416a86ea82f30ac40bc4de78976379a174c6f505d13c6e10c8e129e07156ca2c84129ddf0b1c16590109dd316242c085f69dc701941d34455803604e422a4ee18b960ea276fc06103753b6676c90d5056a42f276cc2cd056e44ea76ac47d0906442a0fbc5bf03ed3b4e76982bd057643c2769d0d105a646d2768ced1239a0b4c86b4ed1857a0aec8884ecd87820ed48c24e8f97922efc25c8bc29ca73b840364e3b836606c4565d40b055122de28885588a4f12d456541f189c207c429388db116d38e619b833b16612cb619b833b1659383632c80cb1106220440c88b312264f54075466b8cd6165a4a1c7e51285378606586590825375635886e4903b010440e4dc1811e08ba6dcc7b70f7e1e6a6c6c7e70e9d361e3b88295066206b417d4c958cb239aa619c31b02a52b6e25689412866155a565c7dd28f1176e35082908a7f0b4c15f8e9689cf0ecc9ce4053859a09047c240518bae04a4028805281230b5415340538122))) (q (ReplayFast.packedGroup 6 0x11563818454abc700cc47655d38b4e4be2a97c7052a5d4f1e3ba93c6a7931dbc9e455018e165402a53c5d3294d505e29d9416aba31efc3db85c32ba2574c3ce55dda1260ecc84654bb80ba52eaae9c6e32bf15726ae4950c9c6b38d4af24ee188363b82ae8c6832be9572e2e58596aa9f0914892550794d229c421f8a5ea34345ec8d090aea7a7091c11e824320cd4e8602e8ee0a7274e0c23c846322014ba602d9600a55f0e2c29088db91b6223288ac09709f605ca00ec0f9003941962d68041255d3b36832823b22293486915846f2221326e64d95fd2189326e236848321752e362d4803f09064e4c36a401d8d160072402d3d32a0d007621a801c8d7b0c2c5ec46758fc2326ca8545cd96ca0cec69043678b9a0812134c7e1274219f207dcbd106762bca00ec7bf0f6e0074134879d0dbe506a067cbf9182e0c2c5ea401d803a03d43df87b70f8a0c14067826906ce1e743d082512ab21b6c36f850b0c3209bcb1980ef01f631e429787cb2852128471a903888530a549bb40cf803a1efc3db80cf0b864ba43ce861104de10a433a40cf803a03d43df87b704d20d9c3ce82510db60b540f0861904de553cae5859700e2172c1ed81e101ea07440a280cf01a20a349988169008a00aa134c64f0039029657e833b17d501c62e68268803b10d435e87bf0f6e58c4a0d86bd0f7e1edcb18801c80db31bc4a18c82803b10c403886bd01ea0384aee82792bc610d42ff95cd0a160c14b1495db2c661dfc1569241003a3b340368805106e1694ae880a52ba50076339837d1dc200745c6563397f2250c60940718d7a1efc3db80712c631b7c3ce40718d7a57342858305086203d407085ff2bba09e4af18253086a58a46598071046a58be1209084ac5b2e5c5d3830b172558ae28587a0abc7098c13c5121a29e425411b919080e345ec0389120abb7578caed53d3a7a644b411f9072ac532e5c4a18ba2abc708fc1229000aa0f466c854823722e11af621a87c5086257d435e95e301ea541cb12c401032531e62e5841b0ce931ae6358c78aa0f10c431186532c4656ccb0e96252a0e2e9cb13cb0706a2301ab12cc05160a0d445d246bd886a1af2ad9cc0316060d445d146bd886257d435e95b32ae9588e5fc8b9906a22be2b10c3c11fc1587e6018bdd0616310ab0ec1c903862bda35ec4310c2203d43df87b70f8a10d432482790ce219cc13184010f3e1b6c36f82d50d7a4ddc0c994290702559c98e561b88fa0e2a35ec37d1dc20e9400e84910d7a165a7f1cfe307663fa2b0cc3c1076a483a766c04d1d993be60448ef8962731cc589833b18cd41f6120823520f93f7e11a8fdeac2f1434580561588fa2072b09d25926f150ae7c085ad008250aab08c5a922f9446e026804f2235583e874846d21bd5836082846f26bd582e7c093eba7d64a3ab04c2df05da0b72b03c9b71336581618589a4ac0716942cf917aac03173497555ff806a4c0a8f3c48308de479a823d0471fea11b47ff5047890611bc82355fd88de45aaafdc69f0da557e636f85fcabef12dc25e8a58abeb170caf9c5af0bf5394e0268e52a85350a426e55ef8dc657baaf8c7bf0f6e1e741b395ef8db64daaaf6cbf92bd72be4af4c33b17cd5336a668c46abcf300c581833b17e1559e4d1896d0676267271ace352acd579660b93731819578e36f8d8cabc33034609851b15f1577e60b8c0d0976304aaeec26704f1576e7ef82391fb9468611b91a099673fac659900ea5a3013496853d384724f4aaecc5a70b3645ba968c03325a207aaaebc03f09064c0aabac1d12b85029601d80a5224e40041da9574abab09149df55d3876a41b255dc6bb157557462d381eaa837074421895c2814b182411f80832836029263ccc7916a955d62d2803525ee55d4449804f009a20fc0f5911aab9f1b8c2da55cb8f7e1edc3ce83672b9557363df87b70f41572e36d866aaa9f10a4aa755c98fc23992ae3d2f11d4d31e668c834518f1571626e9042ab87053c0aa813509b956963ef95a506f55706a8685df1cc953862ef867e8f9b1f142e595372af51f2e3e687cb29c156fe23690fa8d7b1efc3e286bcab7b1f8c1bd4d0b8de6342aaddc5ad088156e6a85939fa73e19eaadbd40124a956d61da9098a7531f849d44c6b98d62d1419c8b16ab671edc3e295b18dbe1d42635c351067631aaad7c6f3091556b6ad6833d06aa2d12ad6cd2f06762e22ad5c219053a4ddaaccc2ab05b934ce3388b8d0db656625c6c7bf0f6e1e741b386db26392d265c6833d06aa2d225c6cb8d067634caad4c7dd096a4f542934ad195822b42ad3c1ad036a026c92c55878f9a1f2c30c82312b0e024c0dd55a58b321ca2acfd2bb06c507e602a81f8a92b1efc3db853b29292b06acf8a8706922b02ad1c6db05b956861a0834316b52a161a68337150956463ef959090d7215c435559f867a0d5454254798b3251e2acec4cd02a5342666f83091a11566e0e4855cab331844acbc64b0b2d53d648e878e9d2353d42ad4acf8f7e55dc322836726d52afe3ee86f3096a3a4255dc11308bd2ac65588abb159d2ac655f830d06162ac255fcabf17995656ab584a8aa0b0154a825593838e4fba787c6091e1d56463e98d4cab1f474c1d991eaab1b0d04689558b8db60a6416c5589a21645d415d91c8819f1f343e5957f019e561e04a957eab0b) (q (ReplayFast.packedGroup 6 0x8e440e82d31ce150462a69410acd3502c1554ca984ca4baa2d5c5ab1951066623480ed8b5a4bba073c0e7033203b2440c7db10fe220449389132cd21caa991c1ad0661368e3b887eb1b464c8a9cac0cb272a3782276c55b286613b2aa1c7752a854c66b219318ae0715ec2c386eca5fb0814101858525f94e7e9cf92deae0314ec3d156ff8ede1e82147c6a106420a3a732c65b0fc23994b3954078fc2501cb39560f89e611628f3d1e72c1d546ea8d8bceadfb2aec1b150858f8a4ba41805079a0f208d484256f983c20942b7bc24720d559662d2859f0b5248fab08c59f2c2147868f0846f21c154fe2c2857d0bed547e0f09658a8333cbca539500a7631c0417f5221852e0bea7e2d42503153f0613c843704ed3ea620a93e89f2700dc0be80a89ec7169c77a95d28bcb16fc2f24eb78e824ec2743ce87220e11bc9104e8788f254fa71dc13306e61c2ca8087cf06060c541948e3a9c671984a8f4defa8325302220ceb71c6611046f74e338b5a01047e08e330146491c41e8891070e0ebc1d98e871ec538ce7198e7b8a92153c07983d72df138ce2208def1c6600e47e085ad248e20f4448838b0a921f1c2a78e7b1f8a39547c9846f08c6041c7d493e907b21d04a144e7b890639ea220cfc10b5a5bdc22056fb879638bab7cc69908755bde1d7854d0a9e0f041da80a32dde3d8a9c8c46d25de4e44afd4fc18482090c71984051f81481e903846d23f547068e090d908da434a8e0c48308de4702b7ac5ad077e1102b79c1d302a54b86b3992e12b79511e28a94469183235446056f186ea19c43e756ef8b8e0e920b7c6af261d05ae0b7816aaddb04d4b75c1cb02a15ba646d8522adcf22541ca56e382e24f7422e96e2adcb05c4b71c77b06615b862378f9cadbf171c76d52e38dfe133c97156dd8b06165437256db8b621b920b5c16b00555b6618d8154adaf0c6c3a9445188a21c0ca9b56d58cce5562b69d6310f9d5b460da84a8a7bb05c49ee47738ee61ddc2cb56cf907e574ab66c5470a8635e2b65c5c50e06165ab64c5470a8235eab63c25f294d000e2a3854300055b1623e8fa6ad87237429148d1907e2342b60c03b2d4e4a941c356bf859e2072b5ec4911ea949a634287ce9dcb0f3c77243eb8a8e150c044860f07d518a630396ab24d218a2b5dc7ed2d731bfc3a74d6d8a86150429885371ad95ade121926ea573091c95c400391322254452888907ca000c1c356a78a8e150cb5356b588fa5ab62a185412d595ace2a185450d3e111ab58c08f00555abe00d932cad5b1e1c29056ab8a8e150c30383e286cb151c2a28364ad53233c26156a7810a0f929bdd37b2d455a960bf8522ad47150c2a2810508915a861f2927511b15a7e0278396ad3b14ecb1b569b8c0e0fa2b4cc6590a363acab4bc4d300ed5a5636b86dd0cd55a4e1b987010f9d5a460339690ad1f1bfc3a85097a12e0ecc85347a9ad1e0f043d454bd829a52f2b48c5d307515a3e80683b3200d5a3638384a6aa3b16142be85fc9aeb502c1524d659aea547467086c51ac929feb468a6314fe1b24503568daa3a298436289fcaa3b1b0ca8e568b8d6e1acc3e756898e061f3c35b84a8ad0f11f424190be90cf219caa056858b920822b41c6ad0d561f3aa3cc1c50fbe51e41bd43358ee20cd2b40c75d0a261e3aadbc7e5039256dab3fc6fd0df6165aacbc63b2b2d4e363f6938d0df61b5c3a85675838a59d2b3ec13303a60c640a9481b838a032c3f18659103559ee18d85feacf30c6492b56778bea374ab3ad49701d559c62f6967087431dbc3b587bd099e363436e951107424bb2b39c7e1291559c62f992ecacdf1f9c3cd566d879658eab35c7db2916239c474892712261c8cb34c7af0cfd599e36b8d8c80ef1bfc253407580ee000403a56658af615fca9b951108be006c1d45639ac723032b31c3a52af659862e787ceacbb3c7c2fb5521aa425972b2fc7ef09b215a2b2ecbcd185e1b2c625565b8bbe2f2ab2cc1df04d94ebe2ef93af29c14fd69fa8302acaf01841d356558cb65382915c343069e345290cd219247a13849155641ac8214dc0c954e18fb65382b26c6590fb6177c33f8911122e230cb265653a92e03a2b28c133029d593e01e887703d55936459920290ab16cc42a8650ac971abc22c52538b0e17da633d2532c96316419b8c66ac970d2c19c8cc6a4a731cc9298cd4aaab162caaa5649ac923154637834f190d5926b248cd306a633a2b24c34b06b234f24e5c4af14c127264e489cb0055591e2198280ac8b1ac415556438af616143285131847a44c2b20c4332c7f030c05c8280ac7b19642094c51835e063a497cc51125e3172b1dc05d00fd58e661785df185958de32787a2ac6b184c32855c18fb65702a00c7df0392495425f9400ac6317bc2f492ec90b33a9c46288b310b115de02880a2824716b42bb411d8246001408e562999ea335455b8e7719d5585e2e383d10bf53ace3f08eb2a9db48dc1dd92068b87170ca765603867a2bd2ae5c37d2b9557f657b8c092b5b0d245f24b8b867a2e2aac2d5ad2b0935463f087d71aa12d4e28d850d16a557e661d8c450a2e2c0a99fc51b2c2d11162cf84448d4b1694352526d8a1a49b210fc21f267d01c630c8070abeb16b4b0155918fba5642ac1c7db2b0554263b79508aaef1dacabb55338e0a54ca9efc66127bd) (ReplayFast.packedGroup 6 0x9a2bacc37d07021334251575786fe0e0450f93dd14855d5650b836314cd5d4e311867c92b325641b18962aea31f742aa84bf096a257453f8962a4130df41c0920908d247fa53dd75114ee1f8453d57518fb61f7453a565f82ca0aaaae0d24d04d93f7e7ef8fdc856745e489e82b32295329e1bf8381194d4f6e32c93a8a33b0a5416c452d8a5a51328bbc4bf2b8129fe1be8381026a13442514a3b83a6597a51cc37f07021dbc2978500931314c4a2648298ce620a23d5c38f27b612cc3d5482986fa0dfc06e841e81cb10cc4d580e522ee28e41d785930b0228ec53f88290dca1374ba8482986fa0e044c497531052467423683b523f946761be919caea70ebc00f801700fe02e40c95751870256024c4c9890e8213961be83812e9e0ecc272574fa44a11bc8854a7f94760e04b698a7eab3347c41e0903094ff28e453f5581a43a11b49194a7f8b261604372837d07020d8c01481cb26c6063c53f81652b3146761da920aa2ef0e0425c84bd095e29dcb698a6694771a4c51d49c78fd21e843b880250b1e08bc3d1941d06fa0e04a1486df138e1e968ce87a522ed271e4e289c7066e26fa4c4c381131128ee21b8a39283a1fa43d08771147612e4ba795810f45467611a8243233956061d7801f002e0df41c0807f2b0250a436f9749ae922642876c0c3081128ee51d90ed2e9f030cba750ed9462164c2c0858f0b120ce44ed4a39a89a164c2c0858f0b120dfc51c8a6f0a2629e43f4864308121e84061877113b628c419c8a3a947351341bf85190a1a29cc3f4864308121e84061877113ae28b419c8a3881cb10cc4d5837f0702261407285190a1a262c653898281cb26ac219898509720e040728989a43a11bc88140e5935610cc4c2843712a6071c25c855711d24974471837d07020394272d1fd08de43b2072c42512f6032c4c281c706fa0dfc1c083b3076a0e3c0728981013a0d8c20489750d1a0db49129215130a15041d7837d06fe0e041c7840d13020d8c2698975131250a43ee86f50f7a23c428084e5130551360b3944cae9f0dfc204527d81ba49f2ba6c1cb031d4e462d49390ae9728441b18a58ae932664ba3c34b13495d1635b8458ae870c64a1e5741839651c2ab1c35503e953160fa95632989508e0e59422abbf577cba08c43097a30aaba0c4bf097230bab9fc4bf0972350ab9ec13509a630ca790d73d059e3c82b9ed73d218a0ae485a573d856e0b448a0573b977657e619e8bcea67f4cfcafc57398f9e13e47dd5737897e33cab9ace0f1d455cce2e7870b1db54e865d693a117f55cc62e786ff1db55cbe4568bad27be2fea9d0d45927bd184e33393a08c23184430987ce914316b4450572d8b661abc376572ba21242f415e90d4ae53193431e8596aaf3301c5fa833d189534c63f3875697171b842da4b47aaf22e2c5a383551a612e2e19d8b8a8dcf15f43735727920a18bab92d16308de42f2b91c2c708f24c6ab90c1392e215c7e357845eae3b1f143db8756ae371b5c36e8596914301044508388ae3345bc38d9172a8a3514491a571786b6347a61cc4bb095a30e2b8ad715220e11dc889571588f2120c91c56b183c201741be80432d615c4e0ae875d09d95c4637f84a4ae1f375416b570d807e0e1ab85c59f0b7e36fab84d14d0e324542549ca9706162a4ab82cc0306162f7298dc5ad26355b4e09a86ff09a61292b54c21904d9203e0ae880eacf3032c25993ab28b259caacfc1c30a22156aa90d2c1251d093630a824d1b8154660e39518aa2704cca65535da6ba0472a5cc70b2a253c4e1e08f13162952ae2788abaa77712f49d753998b3623f2967c73109b94aae20a96908bdf17bcb3f4fbbad16117a7d8d6a911353eb62c3857f0bed3e9634c85fe9f17002c08d4f758d5e13c422f4f21859a0ad486c4f09855a5482756c43f0f5a511a738c7012cf138a6258872a995b146c4a14ca5a776039a5bac295270d2086acf92a8901f070c2889305286613aa1fdc7e70d0e5b4a147c57d0b1a1bb20fad4b92ac6568459d41f3810a2dd20acc28f1d5a07d479080410b5a07cc7d6800f07f6203c15a824103da20d40ac927301060c8410b821303fe15d47c58f7505261abc27880fd08bd0fee7d28ead03ea3c8415a82411f0a39c2147cead1f620a3c0f98fad07f6203e42d8f0887f716b402085ab107a22443688fa5106a49cc12081f51e4207cc7d6832103fe0fec7ba46d188fa4bba147cead1c5207cc7d683751f763c240fa8f21008208d448a8321106a49cc0ff83ff1ee907d6a688f8b03ea3ec423686d10b5a39c40828ca483eb53447c586d10b5a1afc73892ab08de32920f9c37106e607cc7d881f51e42534436886b11d5a3e2c73882a5048a11bc156881c83eb0a3c0fa8f091c523ab496782b524e620d495841f583ea010475641f586ea0dc4a028f751ce2040c15b81f5051f027400741f59c52091c042817d0152203c410811883e73ab402081f508da3e2ca688f2105721a8435f85a50c4608a40ec87c306e21eec1ba878904864b0c3ce88351072056448292831eea52ac784860906420a3c2bc81f3195907d62d2837106ea5c1478494051eea5c24714803b261a02144448893104a39c41688607045207d479094d127323e2a0fac15903b21a8408185790fe607d42ed5709a95208ccb5f8eacae0f00fc3d857059d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x14344ac86f5105a23c44719750905b196432d895f10522552389c15f0ed2150c1b589b70a72071cb3988e30e261bcc56d882c8e2714e4b3988e30a8626dc1be83810e2629641b18a110dea20b647886590cb6279c52647138a7259cc47185430a1a20b438986f511e2196432d8a4f105227a2389c5392ce6238c0e394c511e239ac38992e1134920b629c967311de238c0e3837d070251a4a6288f10de212a4092882d0192032c53054c58cb2196c530ca0f10522982a34c539038e269418592e0a7ef0cec4d249ef8cb219844f74a0586fa0e0437986f5140940ee29c8554941b40ec1d9905093ef0df41bf83810f7a1efca3449e38a721c9c39486f5289922de29c951911d249740e3837f116e278c9fb9407013a531452348b78a725464477888504a6269419c9255143e0d44185877112f222dcaa58a0c916f00a400f8025002e27dc4bc89e3143e0d2ca3389c8904f1f7445b41858fba22dc4728827038614440ae82c3030953163218408a80f071ca03544d941a177c50c475f86fe0e04478875f0eba29aa4f9c37d07021bcc37a89f2a683071c9a0540f852a0b5a9f5c6612aad49961859400a40f0df41c086f30dea5d524f6c0cb019227b2507c37d0702283c1b18a4e92b30df41c089588a4f1f7429c837d07021c9c29386f52ec529861be838113be0d8c4f4499b86fa0e044d68363133529260618192940b29941b18a14939753d447245398956281493284ab0a72272cbba8a4914b9272e90389cb085a49945309206a4cb481c25689aaa40f2964524c539070249124e5c9cb149212c451f49cb896e272a29cc4030a7107fe35481fea1e7072c0c58a77835a054a264c4c91117222c1c24a6194c229da767c369134929ae53793dd146127fe3f1867e93fb196432d89ed94a620a44f649cf86fa503c33f45399d9e273c4fe89810a7229b44d2833d220e28a229cca59095614e453384bb14d626940e583812726062c36f816513fe0cdc51449fd939e43cc93289fd240d499693284ad0a7625fa932c53b1309481e53c84ad14c527f64d2833d240e12b44fe897ea40f2614518910783964e5a4fec1cb13f943ce29b897f095e10b44bc49fd934a0cf49cb8a24939f273c4fe84b1096e28fc21689cf13fa12d4530c4b114b927f64e78ecf13fa299c25d8a5893fb57dc2168a40939f3b3c4fe89cf134a0d5429a8a6c939f27f44d2835106aa0cec5308a25139e4fc453149e79052279a530c355095e14d42168a4a93fb3b3c883920714c2269419d8355069a0d445128a6313fa43cc4e752078b2616042c78589095a29dc4d2833b06aa0d341a88a3114f2280c87989daa20f29ac4d2833b06aa0d341a88a2914da27fc4e990f38ee21f9c36f864f0f393cde120942a9d9f12ac5024e918cb629526d8ca2927ba2992503c085046e183c10b4a0586fa0e04353427384e601fa500c1b30f9d27ce4f9836313fd27e6122908e93eb1a4c14049dd8b5a3cda149c70105f907fe0848321052649940ff49d7a2aa0ecc8b749bf86fa0e0490383b3243e11b491b444f8a8a150c227430f86da0da418749738e1e05e24b8c07f2ed1255e2d68ece9017202c93a8db0811302241d7976901f25da400f801700fd214616782cd22111386ab194c481130224bbe84e112ae25c416782cd251e22344828973059a0b3c2c9858110a125ce1bf877f221243cc3cc9283220d25c61c089f7137e25c432789fd00823a1c2d393eb03d925c64b9837f0702281c1a489f527ba10b429e495789c25df4bb4806b12e227dc4df897312ae281c1aa89a492af0dfc51c864f1402102404e80bb085a10842178957140627e450281bf0a22032c3f08e9092e3022416682cf05825df42c980290b023b6487091090dd60c6415348a9870243e2270c08906fe22a4270928f112620fc7c082cd21e522a61c0928f112620fc7c082cd21f11386044977d09c222a44fb853113fa280421f8a7f13fd22a616782cd0b26160429d88518dda4422270c37f289a214427089d71486030c204842d0c9e29bc5398519135521469478893107e3e04166910281135df4012858f06fe0e048af9163011244b442889bf045e26949ee834f069a275c4ee897109c214ec8b64851af0a0e048b1837f22be2144839808511523e4c85e48a99016204c93a8893070e15b46d8977f22d921460448249225902261bf915f2efa164c014808910a207fc18f82a9064244ea044c37f22be183c044838122c6224445483e909c245b4bbf972507055df6bbe97832f0b00fc85e5783aefa0e048b182ad217a5c9408297818f620e12bbfc5a5080245c2bbec2ad2c155dee1eb85faaef303e4bb457778066169c77a9246aed35da42c0858906fa5ddc9339038a6470a5417e82fb0f7a4c8abbbd769134d5dd63f793e4aee72904bab843f147d5dc62d292f6aedf16b4923576da5820e22bb5c7bd0f661d4abb4c42d06fa0f6c34c89b513621f84bb4959b13495da63f0837d07b6175c47489130cfe196421089a883f317040fc576787024e0c911d10908de488abb2c7bd0f395d8e50d836314d95d661b6836f13bd5b4632c9176a8d35b4420f539389564e4a074c1c701d150ce0e394690ab54ab609a9758994f14740e187d7095a4ab4a1985588a5714ac653576186fe02e4bafc53b0811597eb2f818aaebb0bd4104575b838e) (ReplayFast.packedGroup 6 0x26dc0128017075e14b41c78a590ece28a49f884350a6a10cc4e989631b463ba45348981018a177c28a80a1215514b61c0837d0a7247ec2af91fd075e103429589b70866590477491ff0bbe297c5388515130d103609289b706fa0dfc1c089ab12d2166c2068a3514f24f74539852d14da10fc219842d14fa3ba452585df071e47fa296c40d0b364ab453c440d9356049420686cd0a3e14b432f840d0d9a26ac28f96411305197e4d585130d9910363c089ab136e1b0c3e9859b12d2151c2c985810dca04941be837f070228c4767920727ba29bc28996810cbe24d43af840d12ca100490d47818b3626ac092837f07021b342898a6b0d9a26ac28987810a3e26dc36187d312d2151c2c985810dca049429c8433085a3ba4bab852d140a29c432c85df1f9a3cb2296c37f07024f7429689768ecf0dfc1c08db08d9b1d9c4d589b70d8626ac2c985810dca14e41c086cd2ecd1d9e2cd89b08d9b157c9b1467582ca072c32ec4030315166e4e7876712ea166c18a88f68b3726941be83810ece0d8c29c89b7135626f428c895f11ce249c2a89541060a166c3d681330cba0d541a980890cea13741ea842f266a261a32fd20b0802484232ec9bd0f06166e4db89a50a7226f44d5851912be239c49387dd137e1c8c1b4837d07021d9c1b188e5123a238c2a889690a8e164c2c086e50f1e23c41a9859b13ca196432e865f09ba18b41d786cc92eb273c4cc48f786fa0e041b18125136e1bc437989f314520a549eb4767824a267c29c89b7135626f428c895f11ce249c3b386f52c0a55023b3c38106fe4f7429c89b7135626f428c895f11ca24744df87dd12d2102c2c985810dca2854b40862313ca23dc4d2835506a625d44e080c3081209c41378393288a1d9a47bc5930b021b944df89b70fba26f44d585390a32257c472891d2d021d744f288eb0aa225a42a3837d07025d644ef866111ee1bc4379942914fe284a4e7c9bd069e26924dfc9b713561b0c4de499b8cb253824b4c9ab136e266c4df86c314ae25a453c49bf933604944db837f070226a44df8a311d9e481c53c842508424f743e98a75148a29bc4fe85df0a861d7493c49bf9352266c4d585930b021b9409289b70a721f744b4851913ce257c47388e5124e2474b4084250842273c77489bf2ead25a641489b70a7227c42138425084225a453e8a4b13d3177c73249e78a7226dc4d5851912be239c49387dd1352266c2c985810dca279421089ab084a273a4f2c5390112090c8b949cf936e14e41be83812852137437883630e465504b02944c938f10fc246819b26e9266e4c583af1356164c2c086e5024a26dc29c837f070210cc2118a551dd2295c51185df0d864f7491b8a510abe48624c5c42d084628f24c4c889253525961bf8381242611b490b495f8fba15524acc77126b1255637a830b0e4d0dae3f4877106d524ee0b2974c90fb08b4a0f4767860a581c389c1332669149e29c85930b02163c2c489db2aa2257c4e044ef86fa0e045148363141513963de879e86d71a4c3ce415f93de3a444f24125824a0cf44d2412586d604944db837d0702298c4c5815f06c629b4b208a7924da2624539415f824a0dac4c58713024a286c1b5898b09ca26dc531876714e6057c28684ef11c6234c275850d09de239c49389a5061611b42934767824a0dac4c4898a8e27590453c44ef8fba40ea272c37f07021d6c3b48b3914e50dae09283491379049651c836b136e049427785430ed21d9c219842d09ca1c4c51f887d14bd139609284ef0ece26dc4aa842d0866145495684e50ed2150c1b58a4714821f6c32c86f312762502272c12509de255421685350866145477484e492ab1d9c09289b70a6a10cc2168ee912aa59044bf898712f226042ef838f241125569568124929f0dfc32790ec90fb1f6c32c85df24f11d9e0928767084620b6b20897a8ecf13bc0928767149a145429a8433085a3ba42728a3c8ecf108c0924763887e293a389c9b706fa0e044ac44ef936e13bc5388a5b024a14d421684231dd2290c52885df24120e3c9568a6489df10cc092c125135d065e83e8ecc824b04944d889ab0c860c7c012858f06fe14340cb853b081210bc061822f138e14e4044919922da08e491841978a1a26dc936853906fa0e049fb898106c625d44af89a4824b26d453d877f06d626dc29c812514b6253c5378a050a82065c5288829084e27ac4b2865b038e59cca038e6511c64ea42ec85dd11e21d8c3b392bc832f1504502836b0cb2065c47887630ece19644a7877f134a14e4acd88e9122607249d4867f06721764207c5dd2579065e32c853911c6243c7fc967313062594ba99760824b29ec1b589b70a720df41c085430ed2057c389920714ba27f447888f7102a21f448788c710f62554529882d142e0d8c533843f2b5e511c277848d081e0e3c4c28125032e29144cd8967134a56f44e7830507aa4cd2416c54314f627f44db920711ee231c478890f14ba14e44b08a6713fa279c218882c93cf29fc21d499b93fa5d842188623148a177c33c4961887e412a4aac9fd084220b6a708a448e2729ec4db85390e2620b421389550cb22934936850d134a283c4afc30b072525564aa89aa92b31bcc37a974a92ab29ec3b4854306d626dc29c926d0a1a155447188f10dea266a416c7690a860dac4db896124da)) (q (ReplayFast.packedGroup 6 0x22401284d9105209bc21d44e98df225821c8c9a5004a0e443f281c907025b4c1bf8539132a26b49f589a88873009429c848d07025b4c4d2837f04e20e440e487e5132a26b49f5842513510e4629c848d0466022400fc02509b226c200bc0250a72007c00b8439072112362468305004a5d2436f82de891b26444de83531349122e29a9774881b107c21d439180fe1364bb4437f934e066e2178539004a136c04482331c465da20c2c7e72b61057eaed8cb2825721bc41b41258f7e1e7a072c3c1232501be92f88d680531c04180402581ca10c42068a3901ca0ebc0148125136e14e4012858f06fa0dfc1c0806f0a76253c4d5812b129628c4516895b091608bc3ee850d038e29fc90991fd232e056c514860f11ce238c37988c311a612340cd84eb0ec2061424190fa82571034037853b127501be2068a39005201bc0958a5b12fe144452e412b8256143428d89828257261428a8a6e80df103451c80e5005226dc29c806f02560e44767920712ce261453789ed02be05740df854309d2285c4b0812d1d0113a60148967136e14e44d284e9060a0c5450186c928f113a64d284e9005226dc2c9858107021bac501830d23cd13a62068125005228c46c3842904be4e221c8c5390fba056c7fc81c712a504ae01489b70a72296c4bf882714b901be4d5839100de10fc095439187220392245c40d147203940928a25145a10fc53f8a2880df0494037899e830b249c45e89b70a720612037c0e500de0e4653f89ac82bf29fc533406f91c6234c4738927117a230c2068a3901ca0ebc01489b70a721bcc245848d025a01bc52e8951130a29bc50b8945288e18343d3876102be061639184850b7a167c01f933682bf00a452e89b70d7e1b245018315233901be037812b881a28e44d7406f936e1f7429c88e711861bcc246819b11c6234c07283af081a1dfc1c084e909d618343b0815f030a01bc38d812b07a60f5491290450802100c01a92292142091c95a412b8a720e04bb483d7243d01be24189b70d8e14e447388c30de61234095848b124e38a42de88a901ca0ebc206877f07020f5487d8ff50802100c01a806f162a43fc82e8889256a15e40508946830b238c469853911ce230c4db86f3091a066c275876109d21834245892701ca0ebc4bf894d136e1f74379840d0efe14e42d483831112223c93a8579121a16f41c886d30e560f9c042818482bf238c469853911ce230c4db86f3091a066c275876109d218343ee848b124e03941d787230b7a057c4a6859f10620e0a0afc539136e1bcc47389270fba230c24587230b7a238c469848d033613ac3b084e90c1a22f4242803f0b3e0e1c44489490af103964d380e50a4e00a40af8985136e164c2c0858f0b1210dc53d8a750bbe13bc4ed8351134913be01489fd136e14e41be8381046602244d284dd13fe0d8c4889531142d057e21389b70a721f74277897b149a3fe447489130b3610dc52a852d0bbe09bc4d2815f13fd166e20689b70c46190ca248a5489df14ac014837d070250a432f84ef06fa0e0401484dd06c61ed4378840d0c8626dc3ee87710a722694acd88e7124e166c35f86cd88021e7a2cdc5390b35197e4db87dd081a13bc3b880290a720df41c084370a5a08cc13780bb011226944f784dd28524ee41b186f10f6a24b43ce86bf0b37278c2cd87228a5b10dc4db87dd081a13bc3b880290a720df41c0852b09ba50a41b186f10f6a14b4285895f11ce249c4d2879d12de1afc4f1865f0b370c2ca26452da82a1032295c5392ef113be213840d147200a409289b70a7228c44bb8a2d143e288c41388e711c6230c49388ad134a13bc21b8a3289df04940148a31136e1f7429c86592a72480c277452781ca00a42068125136e14e41bf93c9084e4c9cbb08437144a28c45168a1f1466288c3118a7b0a1a542c2ef86592749039629380e5081a049429d894f12762712072c029081a26dc0728a4512ba14ec45b40e5846605d4206853b01ca00a420680250b1e10ec414887d0a59149e4b780290a72007c00b852709ba25c2293c029081a26dc29c858106fa0dfc1c08363026a12a437887b50f8a1ef4295850b0a4e29ec200843b1052107c29680c7035e069c3ce83310d7e3c740a789a500d607042cd944d06160e4cb3a89668b3700a453d89b70a721c8cad2892d061623ac50b950b1431149e295837d070204d425487bd0de20d8c243850b0b3626942858029136e0d44293465f936e1f7c01485390b2616042c785890e4624b4475895f06a2276a2cdc029081a26dc29c93590d7e166c49688eb12be26c22cdc9b7134a1f7c29c96070e4d14ae1be8381026a12a43de87b5081a504c1be8381026a12a43e287b500520dfc21d882913ee107c0d7852b0a5b00a409289b70a7228c450f8a3312b627a44f0452b805210ec414840d004a163c99287a10c9e08b2014d2ad005214b4206852b136e0e04211898b0a6a10cc2168a4d105a294452a8ee90a2a177c912452d805210342958423149a1d8c5284029881a14ac4db8539005210d429a8433085a541c774852d2c82166cb268a588b3726dc2ef812506fa48241c7876712c626044d28515103601acab8452d824a5dca014c52d081a0494014801f004a005c1c084350a6a10b451f975712ba287cb2093f1018a25e44e485150142427a296c40d024a) (q (ReplayFast.packedGroup 6 0x27be5b984b516f527b657e8c2b0a2230a23e0c1071c4d12062408e5508d211fc73744818f8227bc24089ec93df11fc74547c193ca142c3e087b913de1e7c6c949ef93ca15242a589ef1c3e2dda4f7c5490a963d2a4f6c47d1d1527ae1e9937093d3164c6ce49e791d2497407449e58a1606ac0d9818e93c72b7428c8ae693c3397c094874d1ce9277e7d182d31d5514fe29f8e8b1c920af472c453f8a7e3ccc15d8ec880970134027804a93b731143628c4293b312ec7fc49d586321c0473887570b924f340aa484388be1abc3b5879e8df30c0418183150551123e37c93ed1016123c35488431b69274e065940893a3183c3a9480b8df2412a348c69124d1183e37086d90b2d07ce307880b03e526ae70982aa827326ac09c84a2939f1bfc3a949cd819226b24e4c3b1213127164908150938716c4376406580ca3b7a4e0c5f30bda165a4dfc1710ef6141422e8330937b136cb3b40998132187c11649bb8a765d324dbc53b149126d60e5934d031526ce06d802a93630c54a1e453382ce14ccba649af8a9614bc49193610f9d02d64c5822107fa165a056c1cb035a062c05680b5124113b60ae81c309d926b60e39344935712847978703054d047e000800b023d26a699082712809269e0d98e3a934b169c72949a39c1e457a4cfc76f0f39208641096912a0126763e287b70ea126662cb89390bed26562e4977a932700c403949918b96598243bc87709d1005e00b971a931f005cb94498b802e565a4c3c0171a6517be00b85ee8ee7005c3b94985802e5b2a0b5c01702d5260e00b8fc49303005ca12497f802e59c21d0c017074125ee00b963092f3005c9c64977802e59fa4bac01727c125c600b969492df005cb09496d802e57ba4b4c0172be1259e00b95a692cb005c567466b802e19aa4b1c0172909258600b931c92bf005c9b5495d802e4a5212ec01704b9256e00b92fe92a3005c9794195802e06524a7c01725d9252600b92808277005c09d4921802e4962487c01724b500ae00b802a8b2f005c2cb458b8bbe527a1e6c3cd0bf5160e2c1858b24cd23160f181df062e0a4a458c1b1140111462c3845090df072497045c38b62170a418c4b31c651da6020976e8da31f94acd465b8d6e583a2d5c0390b5518062d486d08b2b16b4b0845918b422382271c13724410b9e37d966684ef1f946a840d5802e094c43e80d4841f12dc90141f189664faa0cbc6af1b6d033619b95a0804f143c9e24023906221bc0cb81e303c224849bb89c3129e09dc29d88b102ce27543b4843513b21f842a080b9249e21f432d836f0b2a009c2c180230b22162c2138431139a55541f9955d019a07c4311867d0c02245c37888b32756523c4e841f1929e5d7c490419785ce0cfc43e820f04ee03844a781df03c202e49e981971292109c21883f72aaa07c412085ad210203e47ef83b525a107c64a789210a7622c40b381750efe16540f1802703c2448c894912f03e2117c89542e790fa21bc32d8277129e078c0f0892126ee0dbc0ef80b9086a14ec45893d3032e28bc0b38427086215043f08a2b1442287433e80cd122e243c45992f1118a4eac7538a27046a08eca5c906920ea282427182e70c0121be4d9843704ed20c64a78277016e24840f0883084ef254443e825304ee21bc4a749538fd64fe24a8c87d04a609fa4a7c1e303c224849bb9566929b070c98249298a2224a24a4c1e12c5e44ca490c9211292268a4a5c133060525264dd833d1339251e12880bb04fd248649089ba928310d4219827e9243078c0f0832d02ca248249ac03b298124864d1835512d923c60b3974c90fb264c4d1887d133a0ce419e833b131e26ec478896c91ef04d4b4b48f183be078429d949501865702472c0cb2ce9235e0e482688ebf07143f1875e9183074c45f48b7838a56f2454d435125521f60f181e1065a0cbc0d787bf2a3d21de460894090df030c32396f89063193c128482d81860942414c6990bf1209e0f181e126ed1e0e18d86ec87f7005c1fd406f80de52323c0caa5153a12d45504767892237fa3b1c1c90cb2007a13cc25f04f11a8e398873d0f9d166e96083868b274dcc351458fae66495a2c4c47f08de478a295c03f0a5516061698921007a21da29cc7c50f6e1d3a296c6fd0ba914ae74e83888a4f4e0c9c9922289df069c628448d9286334a1c7c51d12850e0601a92b486ff145428f851b1b4d0df61a48cde84eb070c0e081bf1599066e3498250811302241a7834d16f9022667b83551655009657e8bfd06aa30c200fc7e31ca1005e277819b0a72007c04480250a4e14e400f8089004a136429584ef14a614b450185890b1e007c2c0859313b6066c00b837f004a0df41c096d30636299c1c7827501f21234814452b884e005e277819b0a72007c04480250a4e14ac4148017134a1f8c277837f0b36259c52981c50ebf3834ade459b8a72007c2cd80888a5750b400b401f89de007c295472b8b520e22295c233002e19dc29582808cbf03e4140460da29247b411c918e89171364245452dae8e14b22cdc4d9004914b629c8089004a1364296452789b2291200bc9b50a4e005c296c9b109df13bc4d24527885e26d2277c37f0a7256da275d029076640ca246c37f06fa10e61da83c123ad0e4626c967c86ff10e41bf827f084e0e441bfc43906fe0ebc29c848d0466) (ReplayFast.packedGroup 6 0x24e60189740924700c494248c980622d0a426c0312cd120ce01896f08ff300c4b4447cf80622b2a3e3c0312cb91f06018956c8f7300c4b4547b180625a0a3acc0312cc51a8601893a68d3f00c4b49469d80623c7a2edc031109915de01887588ae700c4a05454f806251c22a6c03128e9152e018940c8a9300c4995426b806209aa263c031127112360189338891300c4921448180624bea230c03112b511060188922864700c496e4291806225220eec0310f9d06ee01881ba8373286461741b38396493c0a941ab80625a2ca1d412992ee1d4a08fc03100ca0ea2083c03103be1e443ca86392672165a051c7ef09965ae203ec039006e42da028c5c71dc9012646e8520806301f4028854f0a9a15cc02483af1c5e00c43dc87c70252028c01f83b326e205343a88e551eb611bc08287b1143901f602483af0ae615242a786991f3501460288049075e153c2a685731c5e3d7c1d989ed0145012602885730062012408f83d70146167c03e8f8f2c1a12042208107080638b203ec051023e01f473a411f80920f542b940498092047c2a4854d09ba20ca08fc0510356047c73a41ab829a15ca08fc03f00a215cc0a6811f03563ed4241872b1126223c412890d036601f47c741b3890600fc0188481088215242a5929711ea57ea0d5c11f00623954b068f8e823f16b4758407d9caa3bfc7da82bf1e4901260288573006206ac0d98049060a053418d89e10aee38b40be818b16510126387803109021104024811f00fa58342d285a908023f6203ec0311d1611b434f857700f9047e2b987c70f7201243a8870f0a9e15347178051006206e42a5811f1dfe116c22c82ff01fa008434e858d26fe0fcc1488e8b13c2398c4f88e4f1cd215dc0ee82e300aa380c2ed803b06450a462a7854d0ae638bc018803f2bae3dc47a98f331dfa3e242bb81dd05c601547218291064702143fc411f8062120422085490a963e8c73785a9171a00fc241877f11924d72024c70f00a2047c05180490b3e04a401f9442823f3954018854d0a961d047c78a2d19c6339421f8ce080fb380c01d930280a3047c2b987c709561ee4240807d0762014424484c71caa0c8c2308753060a1c3c1eb8031145a123451244619caa277c2b983d7006215342a594731eca1a3423080fd26be16942d48fd88647131c72a89df064615cc1eb80310a92380c74589f100761a8498184b50e3a339c72f86d38d3259ea263ce6f0ae60f5c23c84c68b771a64a3944c7895600c42a4854d2bca28b467043239cf615ca08fc577025201f41d8805109121f0408f80a30062139c447890d0646131c76487190da5131e03e83b100623cda08fce55023e3aaa191ce271caa3bfc72183231c2901f6240844100fa131c2018e1c898f16ec2b9407d80fa15cc2dd80a3077a02743e08ea1023f00c498d407d8ae61204220854f27d2047c2bb8e1d08023dac03e930c823f277c2318a2e80fb15cc2a793e90062224c41f92b11d41014602884ab006215342a78ced145a15342a785491b02360c25d8d7680a301f41d885490a9a57941d8857300621204220840307ae028c024859f0f820e0c4448893111e225441288cf25a60e6c2638051023e1c6474547c193be118c23c8e550f8101f61d884ab0ae600c42a4854d145a338c67c807d157227ac2178cfa945b06e40d58c32901b4ac401c880c9453161c2bf85fa944f339c25a8ce2944b00c43dc85490f8e35ccb6b8ce693d715cc0358481019626b2369c6d32bad15ce2bb8a251c1237442b9934b006227ac387874d0e8a028c0838ec907821b4c24195fe93d728946e88573144e27ac0514a27944e3922512c573269628a45168a25014528b651689ea945f39547ad4a2d806600c4387874d014601241e08ef0945702a400681189453372c2bb8dc5006228a40768893107e09047c04a29890611bc6fe8e551bd1289e018859f078258347558e551dfe3b2415f8e96944b0f040189064944720dc3fb94f89443097c1284a0f8afe17e24f8c54d0a9649824efc47908ee3a2a15fc5a9057d15de2408403088114fe1e985fe8513161c375404b848a56ea018ca230096283c510803113e23a5c35882ad144604a429f8577090211040d08eab029a3ac4233854d0a9e5bec7558ea11d860ec44ef85a5007e5db2018c0311ba20b346e5403194460a24018804b859a04a2018c0a31442012c29f8a0f1d5604a475880310e8a4dc41d78073101211bc449893c9447288450789f10e8616c45118f1d1d2d288e51085b1141e1d0c4f88f1d059a3962510ca211d920b3474548f9806623e2510c2cf05a2392250fc789256914fe21e8e550a7d28762cf8f18943700841174a17876656ea4f8ca1705720adc15a8ec91d3604a43a189eb02523ac43a189f090531d0c2d894370b0e20a24f8c5490a9a27c42c98a199872310a50bc305141d285611f8f7e857f0afca714a138d1e4c62508c239120d283e50782cd0582397a507ce9b05863922505c5c90bf5282679483f2940b097c124827a9407498c6b74a018a1e2c024efc48925a514fe2a5854d0a7e38fc4ef8e6e8da71a7c3508a011d5515d6369857524dd280677f8e9693ff20fc4ee49fd8bbe2c1a4fbc59f007e0e2a4f9d707253527b634c85490a9e0f5c7cd49e58d324d92240c48113ca15242a589ec93e315242a68593185d)))) (q (q (ReplayFast.packedGroup 6 0x448677194a729260e9287fcc191826147457c50fb82d6140a876d48915f942a67a58b2706a62cd21a2c345164d428e60c835317f1427e22e8526a1370ca408782aaa1330ce41a88b24a1070ccc0b48a69065d42068409083046a41ca840c23b048244b283ec5b320d136ceb2f82dc8bc3167c6d985e091db500c47650798ea205346c64e81852a3a0283ac51b0a322c22836c7750d2141a63d886e48ff31fe4b4685969b8b2d0c6e2804120d5416601f9058a0bb1c1c2ea504b86e206ea822c023002e1e7281fc4d309b655ea81dc2432261405e80b900ea0371b0c5fe5019960e2bcc1858af6970b14345c25017846a406a800c0412e153ff6121823d20013fee5bd81651a253fe615686e89feb41e411d82412265295652a90729fe715ec2c386e49a4b16b4a504b5b846a466a5a5c23523212cee6928b4b16760d1c5ad4fe58c3a0772529ca5322e13f8e7f09005048a40d27efc24121293f6e5fc95b718253f665df8bf9060e2f527c4c7ed0e9e1f247c44fcd848a45ba7e2cbc517722eac5e4883117813eee9e991a09f6b303c60684ad18253e8e672968f0eb13e263f6874f2d763e227c7c2471b7d13f609983730e160d8c3fc81dd022213f27c4c7bd0eb13dfea5c96911e5d13f60d684a909fa117a5f1cbe318120c2c6254f71a2423dc411f954e9ee341ac11c907e93f347b44fc91489ed70c9c16c4f5f8f5236fc1228e8a96970ce41a98b4a9a4b0d441ae83451a3d344e6928d3d068e344a7adc7e90f3934961a983391a493d4e3d8857305b93d2e1a5835706b22d6a79bcbcd2e6e3382799ca51077e32ba796ce1d05fd3ca670e93d69487290c5e746338c660542792c1a7036a054a4f9c48313e53c7e3108596836f06a40db814e9e33025411749c18ef21dd44e04eff8b5e3b226d5c7dd0fa636aa77ec5a90b5a16948bf4ef188f24432774c7c50f6e1d4a76fc5c72d1939661b881dd06470c8c72c4ec38f7a3b0a768d035076a4762767c9770e9d3b3690292349d9318443284ec38c423872758c77b29593aae2ea85968dcf16cc37386509d431ee4996459380620eaa0dcc59303713a7651682029d3738740ee4317862e183c3a84e9780be0822748c4d12dd93a2e7f183c12b6938368a78e0d21cd3a0618a93d69cf712341044e7585ea077209cd2d7027139be23f8483233d39ae23f848322f1286623f8a189cd3286424193629cb31dd42cb4d4ba8221c1c2cb4ab99572352a4ebce5913ad398e76883bd14a35cac528952b22e5397e2c6822e93930ef44e44e59877a0ec48ac4803900601ca4f1c9e30a1a143c5704e55802e2672729d47f28a1394688783c11ff9393e83083c11fb5392623784832145390e3dc8e3f8a9a4cb271dd06308da4172716c47f090647ca714c47d21c5389e4c883a89c3f387c7fd83b521dd387e1e083b31fe5387638487050b2d3856117858d0555186e30d81dc9c1b0aec8d54e098e661cfc0ee4e03a29a0ecc8a14dfda0160f048b74de9a17a11fc8b64dd18e721d2c0ee4dcb8cda25849e3822e9b8b00ec5a14dbfa41a0f041d9903e81cb36fc07290169b7f0ecc1da90189b6f12441d34db1876647626d1cd632afa2d7a6cec7ed0c1e364e4bb87509b073f948534d75ac42424a6a8c5d5129d34ce67c87bd030934162e8975c985330a43284cfb83de08a42b982f90c22165a03ac80900e933e636f8ced8fce1e72672c7bd0f661d425bdcce516f62d32672c35306a22da20c4c189030e06ea671d33b06a20d4c5844cb3853600aa628c1cb117130e62de8b4285430a842cb4c2992ee11825c6c7950f612dee1ae8d3c9687167c6df4b39828e05043e04ae7828e05040dd4add828605240dd4acf9ba61d542d98976930326040dd4a73835e06d408a41379e220a9409b8a72959b28ec21d4acb92424ada55cc3091a0929fe1858bcc94fb19842084a7b8442188253cc7730a0129d601b882310224c7a3c2c78503c929ce01483010b8a17da538c8cf09812036122880c94df1bfca9b43f187e22f32536c60729ad29ae192825094d315cc1534a67a4ae39c42e285fc94cb340c1aa8cda89ff13fc5304a4b9496299484d82372329299611c82452101298e344955894c3186c1f94a5f89fa22c252ec78d0c5d296e195822e8f572f145e08bb9177e2f243d58a9094b30cac1184a57886628ec2ff4a27810a20321f8c3f1144d29561218a53848242a21f8c4bf096e33e204dc16b07e2026a528d72b05a60aec8e34a4fa0d6452c0bf90b6949b0aec16391a4949741b48ad823f224d291ea938c85190212d4641416d82da29160b4802a94872f245e1955f177129060d393e693ab0dcc09981ba8be70c6438084db0fce34c43a985ed0be6005c230866d13a928fe7098aba81a7074406981ba947b0c5499a4a398d1a16bcb0b4a35893613cc27a81dd00623b82519c7eb0a6a15a2518c1d3026a5672517c0d504d91d9e1e38766945b018c02f81ba900f044c35d8806944b0f0498d4993809e0eec4c94a1d8dfe134c3a94a19943211a423e9100943356fc88649f1812a06ea12ec5af04ba58d24f6c6e513d61aac35685da93d7494c37249e18b4e079a032cbe1177252bc5e64031806201924c8c0311321266601889988d2300c434843fb80620fea351c0310d45277e0188d748c2300c4308495b80625ce24a4c0311f75) (q (ReplayFast.packedGroup 6 0x2d2c8a746d58daa3f7c8a754c5835e09b211dc23b224952464e882aaa6eb0c940b94a7185023f04077826c8e33223c38c8a708dab090cb7b46cf8daa15bc3675277a4ee37824d6c50f292226b4471819d11a64dd2a57c08f04c655a2a56c23d225901de37b94cb00ed52863568793138512866ff92930dee128425185d12995526e37f8dd2a92b0efc1d89028a91f0dd47e054198e02374a09ed4190406529c102813d2d1952362e385faa9131fb4140548785820b148b9544d93a20aa2937c69905011fd63fa914886630cbc1988223148936a65bb8d41067634a269ed5bd06f6560c6d44b8586fe14645c24ccd999a0cf46814d1da89a34741a48d52811302249378cd496d32da469e835b1699040e0818105237551c63809470a8d31cfc3d89468a1f343e4234910295c323945705485ac165c92a3ec241215d3f368538fcd246951c64b09470a66f163499b5475903a45ba5bed47d188511ee23d8b7d29b635126b8cc1917f20cf45f34b69869e0d345b44d4d98320d5457c4d199a320d0c6a64a558a1a14646b84a5394a6091c52a45b98fae3f2a066c0cd09c2345223dc5b916f91196232847b21753aae4b0826d043a38747554db98c9e190c1404d519b723542238d163217a11c48b953d398e6250c6474ff5a7a63fd2a38d3f908c151a63be8e08a8a3138466a4ecf8c763b3a4aec9d112b951365a48b58a8931edc1364f4b835a3d2aa1dc2cd1f0150d63e487bb0e9d50b65fe95b718553b0e3e28ec2a84b0aa4aa987ce93a3042c4e854158cca1752a09c7c90f761d5a734ca191cd150363f787eb0dd1502e3e487bb0ea13b4e7698a50a3af475cac751a9a1ca453415d91a8a81316cc30887910ca14fe60fe852ca7ef2ef4adb8bc899cf339cadb8cd2a7d71e4c3b78a6194c2102252fca5f24154f9e68d86b12097043c085904b05494f865e6965b177d4f263f188e4a78f11cc23c90bea78b33ac4728ab6a7731f9c3a853ab802e14f230dd5530f61185e30b861aa7535c7cb8853a78f264d2a9d2c69f1cf50d761ae835119bd4e3630e86191c111fe63cc86e68d031a043fc51d7877a0ec48eb53898c3a296a995d32b18093b56a4d8ed508fe48f29c1c7e71b25326664c8c6ea6e71f9c3cf4e9b86e63a6a767c64b1d9d4dc6852817d22054dae9968526a6c70dc4929535f864a53bc155535d8c3a1a8a9acc70927994d462c2857d0bf548de8828483246d416601d9058a6971ef43d9874ea68b4d14a024a7582fa29d29a2d6e51e29283e2c38a0ea6772fac5fe833d18614ce6b0596871cd64312767c7e71d9d2df659f8b7d067a2d3a99bc57f0ca1480691783b3240127f64fe8b04a657177c6035327902e123298fd533131d4c7616682b521ad4266167960a9e9706940c54a57885a295a2f9c3730be5041e324810689db14442764b0d8a3e548a37cc1330df107ce11d81f29307008c4c14a15942a2c3264bcf4b192d28561a590989423169c50849558fbe25524d5c6b1135502b601180ac8b171f6c2c549878046261a1d0c97f07411dd601d8a14853b1dd414e4dab8fb636aa96ac1c325a90246358809081a70dd40694a3d826628f24ecc7dd13b14c660209486a1371ae484d530387a25b7a97fc63f0c6a4bee0118596891b07bc24648d78cb2235a7b1c2451ec5258eaa4896292d3008c4b452f3a55207f4a9a52ed859a0b3c87452e181be06ea150c16905413bc62398ef0a5bb00fcbc052d1a99e0884a9a4f1f80463c7a956c31524ad3bc623b8ef0a52b118c23c90dea50b4a1494a834f06aa2cc290dc2cf057244f269bd21b069a0d6c69b8d52a52f1a1c34a88b082770bfcaa4813a94cb29945984f2d9e5a077c17d529599b60d6c5aa5285971235341a68d02a5030224937cd4506b62d3a934c6bb2a064aea4bad54912e918ae959862aa4cf1ee425246bd985e1af45fe42a180460a8419949d1821e06ea14ec29d065d17be2f487ed0bde2742930caf918320d545fc525b8fda1d4292cc135289e1f243fc5253a4b2494a71ccbe517a20c2c5fa4b45968a38e466d83411a3138e671c834d19992d165aa8e3916894966afe835506762fda929cb092c062bda921c29b065948966cc8d29067a3502911d73f1a7612ec69a42a184420a84198437d86fa3302910c0cd2e2d486e90d84bf2ae62d6290dcb61096a2d9a90cd4052a864d4290bc90f09493c7e4af8f1ea42725ec7ad520d812a08c2418cbff17f62f4c4188bac99d32ca4669835519d1482e2a6894893971f5c4e5855aa4131bfc6985207869e2ea2902c95f03b9480e1d991f0a33b46746374d4b9a9607728c9cc97232524be636892e992f325ca9e8c7ca3ff1fa43d051fd8f520b3470f51fb990656dc6374ed387623b4a767c9771d9e1e440ee51ab855a0c728d0ca2d25d5467e35782dc8be317c42cb519d96220d3462a519b869231828cbc7b1286d448e8919197190612f464f5197897212ec6424861867621828cac7711eb54646adb8c9ea24f46446994c99990e0d545884c97869e0d3458d4c918e820b7a645cc8b1922327c2588c969923449c2568c98991732446458c8ea327314c62e8355161546464bc86fd030944ce33186650c1e2672898c70b09b93ac6282845d1d6144be0f78205091b08a424651278976322e25a8c8a963331ec1a68b18a24731fc64884bf191d) (ReplayFast.packedGroup 6 0x55425582491a12198cad393250d46579caf6876f0f2656dc5a995989a13009493092531c2614f499f959888ab1154215869902aa136c26984371e0a1094b1183a709d532ee01195d697c33c24a8d8bcc950f1b540aa8b9726462e8a4b2cd091aa51d667248e3a88571d644da842a8eb310ac22ac0232b1d10ae219869908561d6496a8cbb08aa10946ba864502aa12ac3f48271086e1e84a0e87a30ede1dc49f59257004240647f386bd108625940c183c12e9d259680c92650302393a22ad2d502aa0ebc2af84550eb232ec322869925aa08cc3bf842b0cee35d45f089651b7e3a2c317890b107e4ac43d449658eb232ec21b80230d3210ac96a81550abe0ebc26e8d7500ca259424b8577071a109428584ab04e2587c80c8e39150e0cec9d08556a4cb579c5498a872a9135d66ba8645297e19dc3bf82330c5e242c41f95d3299132ee34987590fd210ac2128cbb08121e843b78f1528d532ee34c875902aa10ac219926525aa0ebc26e950100ca58b47af948f12d2055465d879305bd499634c92d509d652fc2158d75075e10cc2128681048e4992543c27506ee071c54352d5a5aa10cc217938aa7bb13740aa538b82aa11540675323895656da96ac155095610cc2178fda94fb147c58147598d2620549c58759084a09c49ee84330d32494c1d78155095610ac21b867704a2083496a8681264636fc3d48f630582181c53e52d5ac3e40645f192d506aa238c5d695c717f54f7634c842b08660ebc0aa84ab1d1610dc21286812be11d6634c842b271610cc40a81550d36109427583af04a2494c1b893dd07ea3c543bd850509221d629eec40909ba14f424893dcaa830d545fd538b885e498240acce3262910ae349842b036e29049a695db0d32100caa187e904e2027421b802304924c943d0941d0f7e495c80c8065152638e4ae782d7129e4e2c2ea89d1071a074c212961f2a820cecb978814aa87576c2158271269a0554255809d086e09249928433084a550caf3442b8866027434c95db08560924138842f0466109421b926102aa12ac33b95f10d021ea46df80e505823c3aaf8cbe320322a4cb0f954124be4b52215c42f0d32576c138926109d657c449f81d308563b8c0a755f1813a05542558425086e550c5818c452bdf0d5460155db9482579434c95db085e588c3bf81b70cee57d4af787a91c3e13ac6df88e110722414121862eabdf10dc212842f0fd23c14a568e270b0a1dc46e055e59f821a2c13655db886e10cc212809d19c655b2a35cfc10d164b1265dc7e91eb6077424b92ce95732ae45e68cdb061632ea9eac4bf2509428e3ee93d50fba1c8a2a5c54b28d6428aaebd4ef1369572e5cb8ba7061a2e42686c94f0f392ae655c8307061a3432034c92100d1570670e9256ab7f171c75b55a58d925692aded3d917fd563e6c19334a9df02f4057944192424cd24f8c51b0725024e04989f0a58b290413650a38a9653ba4f0c62f258a27827f4c0152881360e05f80b112411156a8084dc823f115408f83a9003205ca689cd83077e0ef47f44c639a2631bc631833d190d32668518b9896f72dec64c44eb887213aa4adc49312b55256a4a958f205d56d66df80e504721ea2ad8c6630aed395674c82b51e2d198e01186630cca3952ad7cc03069e3112903d55d1722481c5cb55a799ca3d6a32ec65d031d405e63e95b719411bee37e86fa9ffb3ff480b55a19bf21e246fa559d9022029aacdc6091de9565e54b8aa7067a2a52ac7c3b523a533a65b48ce8aae72a5c5408355154d38a67168e2921d152a6a548fe51b8138163048e04a5674acc1c35543ab6e301c54b95432a314bfe5c6879113224bfaab8cc452b6e3022aaed55d18120d2c5e7556d97462a3c5cd8aed27e62ea2ab3c5d51cb1558e3de85d4aabb0d641a98bbcaaaf2ff41c98c2aaaa34d8c834554f977a2f941a18c08a9c300d4020900494fb2f345e08bab17922a443ee8a7c996741948a54a018a3a28025a5d4e11695087e10f8cb3065d543ea8795ecaa9709c4a5355498aae550e92f954181d250bc5d7c0c9175d54f66098bf915f230442888942a4cf3b7c2cb898524cd3bd62d38ef503d93ed681b82d31fe134de3dc845887e30fc469b9284984f309c7da553988f6561425d8b48a8d708842cb462b8b4a18ac1c4527997f22efc1868c1696a72d4c5fe4d1dab7645225a4cb491a3907ae2a1875d0faa19641b6927882570c4c09581eaa34312348d0449f893e38fa340d69128d505be09a8d4b0d021f140b795caaa6b4bfc1405487972e2e4419b8b94a597521c9654bd997b22ff41838bc2aa6712ec5fe526597462e9c5cb8b9324ca2e62a98c1351e5e5a341044f1fa96250ba040c0811019309e6138c35095e30aa613c4b30972309a37dc7bd0df63c7a549ca93154954ae5e28bcd096a2f22a93cba32b6e2e5aa91d60b2291547e52f81ba81b7036c9e5550b8d3a165aa83ce1d060151aea8083a51dc6173c180539da8d64202423c717273a211aa7ac67329e952b621b8f05084a0ea25add4ad04862d6aa56d4ad22e1246e91a891b209953e680583bb22a953d606e826ca9df4fec2cb54e384be3f02a18d43101d14bf612f92fc8e1b07744c8870c85fb387417e54e1847a090c89254db8b3e16948fa54d78b621cbc39d86df1d91532e9de8aba9fbf11dc23c90e89697))) (q (ReplayFast.packedGroup 6 0x192c31d9325266636a45c184b51d3a2dcc69f833b1a4d3a7609a84a50f6a3a72109c233019a2c9c1b0824f03260c6c12583050c9e11ec666831f0d6e0cbc3de930f0426250c825cd431b3312d469f4213a09242948b6921d238600bc2d6821299b733544a18cf2999b35045bb83551b312e0e8528393220605f45a74361849e064c1b04879999a336a1b0c24b164e2e0c35b824f0466193c1b08b7903ea1384694837c86c31adcac28305055a0c5418d8a3f2a722d2491986c3214a46648b692330726470c2d58321107621e41b046b79c262aec35b4b83ab0211dc2319226964f092c1279003032639a47248b791e422c9c59acb830a3614643278b3497072cc428f864f1a052c9e12590031cd239245bc86b71e42093c0c984ab060a2e0c1c98b2719820d243278cde8d6f0cbc19686b72a052e0e5c192849c930c5472482dc97072e0c3a5937309a61efc3e1876f1a6d2e0e5c18a3f05ba0c725c1c31516f23c845e4437fab0a384c1bf8b890a262e0a206c3f708192466a6e8918a007093c327819300493f9e3df87c31e131dc44ef4e9d8f7a1f146a54e49947e39a26a9c2a7025e05425bccb791575351e1e994d898e30f04add4b799c264aea48cc2051d3a426c24647d19c26516a29cc1112229033629c80cd028e05343e887990f2a15a23e8c539019a051c0a687d1063616cc12586e52c824c2492947d1a81a19ee20085688a7305341258e490a720c5418d967b05ba28fc293824b046603e4156827f1aa6303440e89d68a730334b2080cd1c923c24137814d060a14e4311864f1e2617fc9f08bcd0fa2335455b8cf5116e246433d47d1a46e12f46744539829a03347248f091e423a54293826f028e01ac125824f060a193c789831d075a4a4ca7a840116f215a463887d11a8e0d3c29c4f13880228ea784c0f904fd2de65a78b7915124f245b54e9595763c6c95d4e49885a03320ffd163225a457c0ff913a9c77554c7a94dada98202a4042912883e70ad4843918d236e470c8dd803903e534a690d9179056a472a066c0f9019a34a40a6814704fe0c641b983af0046092c327864d0c7a1fc470e843b07ee19cc06e94f524fa27546ff8a5f252534a607c8d288f931ef43e287c91a9535fe82582a69aa70dd401186f72c7653d400a8e2f26a61c1c2bd8585261e319451f82dd1fe61e543b7816e9a5309fc06683af049610ec644c3f7150d09de37b94f4819b093c066831504ee193c200819319d109de0668315049e08cc1ea83cb00f60c640a380791306193c20086e904ee193c374824f13063cbc6448024819b092c06680f908760fdc570c27f150f53d437b927c819b092c127823307aa03e403d814700f2260c6dc864d08020334156831b150e1b94a6f930912bb257423d4a87855a260c1198277a6720092066c3cb00f6051c03c8305063a23dc127898307ae03e41ea806b0046092c1198db90c9a1004210863d12ee033413b972d010e4c24a28895da48a521213bc74f26721f449e28cd4819b36e4127898304fe01ac12580cd2e5a021c98486b11db2491413b8a871b3109de13b853906b62d3c54488e516d514e66a28ae11afd0336127898306ea4d2c7908c89019a4cf4132858712b9033629c934b1b72092c13681af0666033251fca3f299d322684f8f2098e32144839818322d9319655d919f08bd2a1e1a18d288cc70a5474087bd065d19166448c71067a319222ad2b30c5910ae011842b0fda1a64543866308aa19144bc863f0c6a14b46c9948f25fd11562158699150e569c2158e711aa6392454386d7054a36b40aa84d909b6134c13884551fb238ec72c84251f89396615782c11d2938ee34c8dad08aa10ac7388d5302aa1fb4543866304e2392436b82a50dba1cc4387802308c216dc71d81cb282d38ee5dd82af058244fc789900297772eec578833b177936b62158699150e569c7248d5308561a645438663291e05543518793290e4d24699ca15177a0d5c57b4a879c76191c34c842b1c76055426d8d5308aa36b46998a871b7e35d43c482c5179d2a1e3f6940b150d393e5dd95f9177936b634c842b1c76055426d84d304e239246a98455051e34cc9298e4f018610941288dad074d393e3d4954f05825cea724c69908563924727866312b215dc39881549c9f1a6472483711aa610ac3f680231c9e18dc3208d9312ee41b40434e4f8d1639241b88d530d3210ac3f68e710046393c6729083044216d46c94e4f8d3210ac724815509b2136c2698d5308aa39c41b887ed0f621bb42bd8fd904e210941d28fc50586387a690cd21090611b487e4e498d2610ac34c81551c76198cad387310aed38ee9038d539aa638ec01195d70d3210ac89392529c771a4c011842b0d32354c0aa84d9224e134c89995d705be1fb41b88233055a1c3c01186770e621b8435192d91cb25d1429e85b72bea0094997933f03ce20dc3fb85e32e9d35d6b0c949c9aa71a64215802322661fb40aa8e71291e51ac16f86a314360b5a52dc09514b5286e30e832714362132699c0231a13575c93044558d2611525a9c7730a112a1e2128fa288ab115434c842b02aa2a1c345825109b2136c2558fdb299206dc4da8b5327ee0b347f883c121c92d4e69982df05ae494c19386a2950f1154215815509b22a1a22ac69908aa10ac0aa84d909b6008c9a681b729de) (q (ReplayFast.packedGroup 6 0x2912681c14d05bd33fe4f68f2892bb25dc92d421f843e1ade32380cc8bdb261c136421f885a340c67f864d0c9e1adc156824b04660ebc10f86e529be3754355930f07ee06e40f9421f99fe18f401186b71a06183c2f6931126ae1b6432782ad049e092c11983af08020fdc0c985072c96055403d8079043e2572681c2df0d6d33fe35b864d0c9e136c323970f0fa129ceb8782de8d6f191c327824f049629cc82587d121e607d404486b70a4d29ce323827f19fe136c0aa807900f6193c12580872e5a5c0c3589387041229cc1eb971c94e709b45398a2e99ff136c3aa8ccd87ae0552567c68f159d2dce0058072918b33345b98d030a2633fa18bc8c5062d33ee0f08cfa9317077c4c54e559cb23952636c09526bd19c633893f89433142c50c4a27848a289a19fc33f18d90dfe2a8837e9a8f1a646a344ff812e13fa247c12d091d04de3588136935f1f9c4d74dcba8163e8a18bc701062d33ee6e5956893db078c67d48278b6227b205ac8270169411697995009ca71f9c8224cb38fce41e2572c3051ca51f4614080cd0802292416f8281019a135c6dc87f104fe092c326863d1b72135c25583af00462b9465995c100ca4fdc3e88cfd249532ce1ba82670ae641d2572d1ad1e522b940328cb2a0eb008c4c781fd00ca400c9fb506f96560d4466a4ccd999a33ca833cc3f0a22310a68fc51d191d1e160c1818120b5085604194c1262608521aec0390f090d668c9835d21510cfe1a5833f06b2347a1aec35d2325365e06080448477090411d4a1b94360772585cd432b6e365a13ec37504f92b0662c8c5318b632b458542a5854e0a940879324868b2854660834518a502f6560935b017a2b2a827d5bb22a1400e80182c585820b1416190c4a0074bb48a882d1216d2b4603d8ac780f200aa560d5d707aa43ca3e4c7b50f910a8615382a105492a364e882a290a32144a9690bc88cf2b445608ac706762a32232c46522d6119c8624cd9a9964aea66bcb03160e12d457f43678dee49f41b34cc983a6135c0a84a9f95422a7c9368a94965b33245968cd6996b330466c8cb510ee335a4f3d4ed209d278e4f189e69fcf0dcca1a831c9b6715943f84dafab0e107a6d5c4950926547a696c1c72b5134a61b882a29a2b01741e58ee099fb4cfc4f74cb98dea32e2661d4b9224126164c2944e80c3018406f4b838f221e543e3406980d200aa134c7ad04d12cd683a89ee95cb2cd45c149e795be2bac2898ae48aab279c2aa4c7983f60c725a4d27320de076c83341cf839e14dca2b4b3d8a6e2922108c321042129e601a803f1fd90d861b08d66815f02bc05e802a936702bc05e89b293171e443ca86db131526ce0e589c49297330c669833b165121e619b8af48faf335468a8341169d138626d831c85e728b417992e0834f06bc0d3818a86fb0bbc1788329116206ea0fac37d03ea13849104367a94e080c1b3805f083d1cfe4a18bbc86fb13841be81f489cb51dc6d9437f9b561f5c3f08dae81af035c4d9432f866e2cf2148c1c727b504963db81248427274442641ff8f6a13920f9d60b03fd07564a5831c819b084c2d9824b019a0cbc0f9864f2e5a021c20083f72e060a3c3a287330e7e075451d828f0e7e008c21d829129ea09fa148c6ad1a5a49f413f41d5804609bc0ea8427052254dc613815883e70cbc10980cd0e8a1ccc2d9824b049e193cb81972d010e100421683f726121ac40118a79060a4c3c43c81f3170a0dfc23989432a9d07cea1681f3268645b243cd3f710f22d1e6948cf290f321e42568cd719920cf467e432f86360336109904b042610042d98f1d0496093c0c980cd168e0cbc3279252968f084c80180cd0aca100412781930b661afc12583050c9e1b944a086ad0d564c241ba81dd0ca611ec5a493bb168d03361099003019a0c1463c83af0bfe3f9c200824f032616cc35f824b0c9e1b943f890692612194c5a49539275e2d1a63cc2130802093c0c99003075e16cc12583150c9e537c372863d07ee1aaca148c7920db09fc543843a98f31fc41378c792aa1400e10990032097193c374500384260ab42d9824b049e08cc32794df0dca1004984819308f6582c997498b891a262a7f3c159077e0ef46f84d618b5e52326a2c08909724a125bcd4b916f24a4a109c401042534de4a1922295872b24544833b158534be16e8a3f0a4d34b637b82071d3534a66668cda9a4f1ae4a37432983760ca4a264d018ede5d12109c2132c82340268cd32725d515a621685fe865f0cbc19687b3034615a226ac4d509960e9a680c64f004a092c6808e4916f239a2680cd010426092c16e8d2703a63462693cf211a4e135ca6c4d279daa28ec26b93e09a3315a43d9832f24a5340610987eb0f3e1efc3e1876f03a615a42668d371cd1333667b850f19e12e169158d45066e34b25c1ccf3165614743278cf696e7143428c8d00964f09b413f487990f20dfe68c834f066e34ba109d003049e064c109824b0c9e0dfc5c28e1324a527be8768c2a86c3143c6b04213964e092c127830506c2084c66d89ef2502493c9268939267527be1828cdb1a522de44f489ef0372555a4f7c3190fce3f9c9b949e9ada64a4c18e421386c22c9c066824b049e0c1418a831b0326084c51f94b526162dcc23d8ccd06662e0c3de930f13d227bc1aa904a96e7093c0c980230496) (ReplayFast.packedGroup 6 0x141406884db09a601d40e8814f084e3b8c0f080e12c4601143d48dbf1d164224040896e8a0b0344a0d40d39b7e14e47454075886a10dc069807507a60cd63a085fe80eb034c068843700ea506c04dc5b3291e1cf439894091d92184401188331f8101d6218843701a603440e89651029e12ac077860b0046109c022896f03a2570c38792412bea14140a781350262026c03a83348c1704d437b8ee3083629c219acba9173a2e8c5768b9f194e2e8203ac1d1029e04d477195c3269a594407086df27ce0cd4a438fc500ea2f545f38c0d18262be4608957d10ed160e0af83c11f751566a80816b9ce21372069c43101a20b7c06881d1029e05ac2ac858307ee034a2acc1d12b86053c21b899d0ab21f9c53896432a2515660e895c319ca26740a7813502625944a4780ef274a09b4855416b83a2570c21b814f026259440b587bf19ca5a1453842898af60a22282cfbb02be23f452541058ef60412280c76f0a0d041e64e85df193d01d67dd815f14963f1403a928c820b14141fa850881a701144b340d1886a523c0a281d1086e034418d83151f8203bc12980d310fa041c1318095064a0414305861506560b7442a87950b66352c21884dc820b0744a4780d1062a03bc0a28fc101a6041c192826306360c14255850105ba10c408295268a730ab43bf86e30f2e1e4c6a581dd0c06125c9e087a8820b523cb11843719c656cc3cb87932b6e58740ee932b180e1bc49f740a7989e029c85890a1020a4182192c09513a20c9470a4501828a03447e080d3020e14e46a3831b055a0c14255942d0862140229cd32102e2109c78a4501ac4610dc07095b32b6e4cac57b851b144d0cc64e88325109909e62559556820f041c2008305024b12ac7fa9526820f0344092831b291e10dc13c82d510aa0074ad1810714e109e6218831505ba28fc18d8e49004a10dc00e81ff14e21bdca144125828a03447e080d31a8e03bc18a831b055a0c147fa812505aa09e437b84311fea10dc070872d262a3fd4255941d26ee50a429c8a27162631acadb851b161d09e6136801d262904967fa87a3262903460a28fc101a603bc09280d106321d14198826704c609e2198c745291e0c142558dd12136279a13cc26d0f7e10040b5cced06b103460928fc104a621f40a280d303a203bca47830509560c740b586e90f2e1e4c2ac850104c6025413c89a70f62137437583c70afa01140688331045d140621b87f91fea14022acc2671ce914062858ac10d7e10dc1368653163210c4ac1872d233a1ca49d7892d1a9223ac2ac416b824a05147e080d303a203bca478305095605ac4f38279812a0c9472f944c82d703bc7e0830502d60eb47908ac108023fd20b5c26d0f6e1efc200879d06b104960a28fc101a607440778437024a1d14374831d02d609e428081d50e0a4c04a0e416b886204943a2831d0dd23f04129887d028a034c6a380ef291e0c1421b80450c920eb40fd826726ee05ac39c8ff5171a34a239cc72d1582345cac4464984da4fd43db87bf1e3a19243d04125828a3f04069948f215e0494131809527123742092d0af06321d2c39c81451f82034c0e880ef291e0c1409282671ba2297c84d8e691e4241bc560412584da04941ac50af828a3f0406981d101de0c14255831d215e14044f3cf2127ed140604a89e724d21402857c4371a8e05147e080d301de10c418e8fc1060a137485783ad1e424f845608ed520dd42bea5c826d24d2049473480249a932e1c1a68d489a1f1f242544c6fab1a2d32588cd0f16220d346374d0f86960d5c5a64cbd860e0c346874a7f94fe32f2855c427200635a2854ca4b07622012082c10513e5427e3d480e5046e3a2a844c4eb0f520b246ba507780ce174c2188427075131866308341161d415e6ff826d29ea55ea15fce8b20c242c415f9088906320c47ed50219fb6579cadb932a814f091c0534c4fa15e48a49c8923e814f4c3401d88931026313c053817d21e940764e88a6b1e2128266ba87891b7d025e088809689f71ef43d99408812f025c27d8a0893cf0dcc4ea89d1203922be45789e69f8b3eec0af8e338776292a6d0d1f120620eec8ea4b619272063c0d88161289a0c5415548af9c6622bc1dc8fc493cf279c5b08da122dd2d865b082bd20420eec8d7407580ea2272820d52b27ed407604a9374944f289c85545018a0a4c8411787770a0122be45790569f8b456490782bd236538ce1db83c316c2407415e90409b430af48e24a27a2ea48ec51392149103177c4404831976656dc4184bb3976630d45ee8e33183d35beb1195b32c3a56dc5ff8c0726562afa6b4cfc5177d2df6adb8b7c96b30d5c5ac4b81848e41da396cba70e5a2e625b0d4f907860edc8034b5782660542288c511097e12d45ab451196c2498c2888b8096c335bc2598da096af2d842888d688ab34e142ac81c316ad421e5178fc097ef0ce41a98bf69a1b1e74ab18d0ca0f3071caa44c6d98da09421f7c3ef0b2d04e679781389a530dcc0834c978d8651e21accc9706b129a66948a68a0eb523c7644b5996b22d5425a8b509f47022c06f4f07959256dc56f4d81843e27d259ac5410a8a151c6c04a7d966a29f462249c580f22712419c01712ee20ca72cc7211e0d375623190ba840308044b14b53ab5e2f22522cff329be2d4a071c1c5292e038a146c32d051a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c6e23c8dd48d071fa42d887910c6a1a0c5c6950a83a3153c0e84b1982ba4e8a58bc677162700741404b0f910222da560c4b52a3129f653e87e1204929f662087db188529669ce8a5293df0f24655497f92fe33b210bc609042d05ee01d817b27fd27ae0209058913f16c44f543c594fa27ba037cbc9152201ac1e28bab00de2ef21e2cbc9152201ac1e28ac114b22ef21e2cbc91522071c5dc806b17961f84a868fcb11ce2f0446183c524fa0fb45e393f700ca23dc5e284e917850f1647388c3113e0ebc5dc806b071a1bdc1e293d929ea4f845e2813509a64fdc140830504324adc5dd4ac1813a09c45de8b9106a255744b78af094b31b44525d25f01cd289e5d98c12942b1d2434a85fe93fb11a412b49e783ba0bc44ef410da65a04340a949a78072491a4d2c033265126460f0892101ab08bc11680d51271209e3a083d3104d14fe34c853e92df14ec0c9427d8d2609f203fc015003601fa06fc05701bd259e248905c92830efc4a0494ba8f2303a4a0c3b1207923f6ade8bd2916330141c98c4090ef4c8420447cba94e330a3cdc8b508911e1e76183028c37417c9b846158f5e4fba24ac7e72a8e3c2467644278f0e359a15fd19118f509e650a8d3318c20d120e8d44d060502e624a8e3e816f466c63e40ad8f364d846a8406d8e8209e200ec06d03620dd400e8b23016e3f02036c01d017203e403681d1015a0542036c43700da10c42ff801d0e9a26d213cca0f286d02b6056801c80db03e403641cd98f23f02036c0f500d904967ec8fda814f12f45e6406d803a074443b806d003a074425584d9136a2c8c0d3830506320c6c3a28165151a279a04dcf2119b501b600e81d110ee10c400e81d100da4d34ae1855f039901b600e81d1086e0c143e5939703262c8c2af84270a760fd42008db301363f04036812504c6185478c406d81360c1400e81d1272e0ab400e8fc1086e10c4255870509ba064c28581a716460744070806d04c63c646d5861d1a42077460680a7092e2822036c4dd095601b42488d2104f101b6036909f1ff501b680b8a0900d9026e00e8b2303a24e5c21b826f1162186c04d82be916300741378a3d03a210dc71d84e48e0b1c147ed47cb803a064c29d84310abe137459181d128ee069c21b831d1b661f2c13792068f970074213816502ce074421b9425297241dc27e83632aa61f2a15fc26f057d21de0568150825f04bc0a94833a52a4782406c2fb26b24f5a3fccf1904d903be2d395d52ba5007607c80ef003a52d2077c0f901dd17363b887eb0f3914e63aa8d310dd90b9e60784b1182d03be077801d02a9055e6749331065d03be07c801d0a7210c417384370b9a03bc2ff81572cf607445148d530e8622fc7998e3f0a4e41bc62c45cd886a10c42e642e7886a10c429c82e68e9726441d54739877e0ef480642e7860a00740e888bf02a24c2c09987392db217341ac82e71aa64cc41a28c6b18ce12e476c45cd860a173239cc437037235ba2e6d5e12c6514e607c84350a7116066708cd519e633bc25995b68a73109c00e81d102a222fc218813304de0c14282cc2710610cbe4a5811f98de0d34197401d88620072069d067160d025616b8bba80eb0b8c5e8401d80ea03e40e8801d2ca101d604a84d300ea09bc4a080f901ea109c077801d26f2034c64882ad1dc608cc16f86df24c2038470f87a91d16528c41e817d2b39034e03a826f003a074421384d3095620c46b482af05860b0480193e72169025603a826f128203e400e957480e30254458861d14b1007600e831909b20c1425584d300ea09bc2138830803b01d429c843500ea05340e884370bfe0514182823309560384077801d03760dc411490210b9900760d88075017609bc213811f086e094400e86e90fe20b5430d93450dca10242be853d02e2483200ec075017609440d880ef09ba008c0a681d104de109c08f84370bfe0c1403882d50db600749a284090a16141424b8707016a034c2c08bf880e3094418e870b0e724d14a5c840900e2141239cc1b120391cb6042969a8e0b2df4995464993fa2be208fc0750a72047c07788c90f761f0c3ce93628b9b37c47e389a51d71047e03a8539023d16064a185cc8a7310dc06642bfa41a094208fc1af03a206c415f89d100ea02ec137811f062a31b208fc1af03a201d405d826f1282137415f8a6b084e06c44e88437063a49a4154942506c6161c6d9811f0a5e39a429c42bf80ea10dc066814d00ea02ec13789410956192416e84370bfe0c1411980e11e424f8467382bf1c3e1ea46ba8dbf02fa203400685808c9301d4137894109ba41dc24b82dd03a918562be906880eb03e403a460badfa4aa229ccc2b181a306c6178afd185a070cb6840d181a2146c28c8b1a80eb03d403a4223844622c2282c7970f2622c2111c32b29510346650851f162d02065948c5506a2334a03ac43701020f4c03a84d90bfd01d604083d300ea03440e895c30e821cd43a381d1036e59440f0804512de3f04131822314360b6c8018344810310d4040409b8afa1b92040c0751f82098c06881d1029e04d4b2892fd010210dc30a948f03c203bc25584270862100477195c30a5a026c614857f1c7e39a4a1682df17b1020628281d101020344b28814f084e01d497e84db09a63b8ca4781e11f82098c351852d0c3a183c00b83588103) (ReplayFast.packedGroup 6 0xecc73490f109221054717427387aa157c13983f521ed09ce1039113218a09140208077222209cc1088b1f08163e6a509c41526a524ee49d8a12840f007450a8fff04e6081c8888a1721d203346774a17880a418c1fb90f7010a100488690c5058a09041aec18306b9081e2029063218a0f0410382c520c928568628a15080a10048869063032609045c64a1580ee444486285ad04e608cc066821f049e092c83190cf134e20d493a8a15142e43c250ac273142a38bc518843a942b102c20a8ef921ed26962698dfe8c2703e410f4517810a574c5368607048a23cc28b80ee842322ac41f8710840f43a442385a1040e08cc1259187219e20d404192730422345c8784211a94e4bd4129821103c9081e2d08847040e43c41dd8241134909ce86286932226184c867860904e63ffc33b82392eed184e349911304e63ffc33b86992222431442396c721e2090c511427384e60174309427384e6184e69290f08903010cb364273886e1204831804304e60ebcb1d4273a18a010403b91110cee2d0c80085b72196285413993cc890301dc888848122120ef47fd4481879e184c33b8481079e431403b8f63048a181c4ab90f7082a4aac9a983a707ea259c7344ffba18a56ec025823304ba444a744c0432c753496862804100ee444433b83b3187112063499112840f5b1c86794a704a609747ff8207222208dc8c3883524e6076c1fb90f684bb1a4c32f42079d1201dc347825d25ca081c491848102a9285607c8a151b02444a50aca150486431250ac3af2b764312432d00320c905e6b6788aa80ef1a6407c807702f209fa03bc69928e60f5c51480f900fe442443280f907ae28e4b1d90c52226010c03b906290cb43c447b83b1265a44049c9886482f3094c1eb869928e628a407c807f029a134c26c90e9265a4c0c21d927d07ee0fe41fa911320c639a4986888924e63db4867825f02f2432a39bc3f524f901de884824507963454692911127d24c0c7d485c70816107487b8b1f115601dc41f814720063e0203bcfa52da61a64744974300ee22e4865873702f243a239bcfa5142a1cdc52f4d25877a012a0bcd0c52ba620ec439830503de03e41eb807f145251cc3878e7102f2079416f82a6908f432c4238c298b420f046144847a19608cc7fd9063048a444c34983c1108e4b1c6924ffb848610148894fc58486444a799c2b103c938762c380231c3a524c2bb82a89daf4aa44f6950080cf16cc03385d30756125c1d48ed703be1cf430885970d5a504433994a69d2f06d417f8e969a1f37fca7a965720ad243e4878d0e9e633cc492491f29e63492423691e29e1318243c692b498fb19b463e4ec39d864f5a77fd41d2b9a1182764c7b50f7a1f140ca4e75903a08cca474e5f9f9e1e247e34cdfa9d23f1a44fc741113d3346af28280997f5b940fa8b838a62064a5b6cbcd197e0c2c66f484580762db2090c18108fe00fc090884507151a0e2d98683170533062d79643127617da07bd20b08be03dc03f4c5d827211724d9c02313652b1e00e827e925f2c4c0e584db26b6030c1a3c1cb00462c8ca3b8ad126150cfe19f8347125d063e0e58023031e064c985808d02c2010c563492f99be317419c8cd0868f1dfc497834706a6330205ec01d017a0a02724cb1b2e4902f601181cb09b602f271dc16506e21a8402193969c5b2c6c16382b108c6434a70ac0231b05375612482611f8136ae94e8085298524ee3a387351dfd19d633a893a86fb15cc1be4d7f86da0da462f4d6f9e22400a6b3c16d2649354e1fe8e1c97ef2fdc9b74ad7803a117c22c807f117d22a63878fa48e4722a439148f5a6225c749d243e98492538a054d2b1107a204441a92750072181c04283e9278202a426f88f48133097c124809895ab2b6456a84b515ad354616381229a930f1cb4843d181f20f44b1d41e583ca20f44489141251e352481383b5236a0efc8e38b15239a0ebc12b8f3121b2470423f849123965bbc32d855f0836248c26e4d499a9246e40f2883d1122450494783af04ae35448e7883524ea354c8e683bd0766471c8da90d9238211fc24891cb1c5e100c2058b1f2115354e07c81e5107a22448a0928f075e095c34c85ff145201fc6a991c708f243626a9c4d3265a47026a4d14103ca20f4448825707ea35226a8c1e5107a22448a0840104ae35268e5847f21b107968a08d49211600e46a88f2103c935468a08d490482422a6a4d1410ed245041218405239d34ce02d8862944716848c383bb144534a62d08d178776269602789a499df1a3c1404ce38692241a669ccd306b633861aa8bbc99a72bc41a78af699870c741b18ca5a57652e264ec5b10e82313cb6d419583ba1a8ca1c81949923329445b4c7d8eda4f8a63dd3b7260d2fc65f295b717e131e6215827e98df43748d182bb228931b64b0957e964f09245934c6b8f6a5d924bfc02312fd319e00e821e98c31e5c3c986df0d3a17e2627c7970f261ec4a8547258fbe1c92614c04d1349305e1ea86a09823415c93e44138cc2104a5f3c04301e61a825eac9eb071519be716866f08fa43a25e8c4231e29236e46d838a978f1a041b148f3807223cc4d34bb98e8a3c725d9c13502a52e863498b128e435c24390871d22f92e7e00e827a971b060c5764b7d880a58923fcc1af02ca1fe21bec37d1afd11362bf857b0899)) (q (ReplayFast.packedGroup 6 0x1874654841f10c202dc0168dff055a00740ba8a3d017e01ac9e68ff504a6191410a8aad190616e46434215abea0854a7e862d1dea2d244804215abea0854a7f862d1dea24244088dac90c304cc01180b7147a016c3dd40b796762bb443080b691f71e246ba42018ba20802435c2b903ca0b447f783c121ad0ae615b82b900ed216e9958bf886471ef4191484b803a49ba30ad1770bbe1852424c6db0dc6165a3ddc00f03962602390c133256d18960e98848832f003c248819688cf003c00e8149182d0dd6a028dae86e711dc23c807686e3072c4c1403782fe00da190c24b1f290a1e00794690dd1076e2d2884b03b50766128865e80eb170402a804103b21694947900100ea56ec83288890c4a08e444a88410af223ec1cd8db503f23a9c1848287025a21ac17442af8b4a0e1a13ec06b02a908ae0079196845315dca5441ef88fa01da0dbc40304a106c63a0815481032c4404041a983520904123917e835341ec12190b283330b0415782c32169056639097192291055e339827e81df072c61940958b5a00ec923883d10722414408883524e6338a03ac59f2885003e007806b036e025434980cd291d003e04a885b20ae003ca4786b7049e08cc42d8e991e8e3c0470b80410e2220d441e9273112201d4a688f3d033210047a140759d323c5c1908a0707ee3ce2007c305012a01d40708159001e0c141b9827d01de0b5c03240ef860a0dcc032821f06e20dcc61482de801f01d418280e102b2415c1b881a903620dcca05941309b6003c04e818b185212ac26d84d9060a06c41b982d702ae3954037407580ea415c007809d060a06a40d88373003a062c549837106e6502ca6386df08cd01d6007809d060a01d40774159845207bc1ba8c7881df39541b881a903620b5c0c58ab3156a0cec541407581f201d204ad48f20ae02541158df11f8e169466f823306e20dd40078eb9013a0944b7a80ef280a05643c68f7b1f6e23cc2af835b015108ae04a823306e20dd4007809d04a250142cf822b07822c54add88931c8a3a8c40980851f2508ae6e68dc7143e378a03acdd71bb20c84114837106e601d204ac7bb0466415c114837106ea53ac007809d00760944a02809501f205347cf822b02b219dc6fa83bd070e40044468ebf1d46241458c4df59d723f1c66f931d1de9025682b823329d6003c1ba8371013a0944a0280951d723dec50f8e7c812b003c01d8233045216fc04a8159077a3964add8e98812b1eec007837106e6025415694c71ca902561b883d501f20dcc04a8c298d6201fc1554a1f82fa23ca04ac1a9036202741b8818b01291eee007823320ae0dc41ba8c8d280a1eec50f8fc71d7e3f546fa83c12131287e01d8a1f1cbe08a41678fcf185237e272fcf812c1620e44828e5f1ef60f046f14e5f84524a0c72f8c292b41287e75c8ea31d8a37341e08607143d1eee1ba8371191a501401d823320ae3a0c3dd80f9029a08ac7f3867705ba0ab4a6885271cea5cd23e1c78927811eee04e87bb0f861e741b881a90362062c16f81f49d0708cc7418ebea0af0dd400e94b299c72b1467189349d073f54a698e82a07b06bc0b381aaa04f1e4c3cb848ca04b1a743ab4acf8b662b3c4af86a296031244a7b4af595ea2c0457f926d16051b3e3e492168aeb091c2ba41778f1218bc0bb86cea04310242128f14a03b0704725501789063bc423f92328aeb1e242d185749fff090c8604ffb9fba091c8074fc58b0e54bc1044f9b8b2e253c30887a09df3006c00a83cb254d297e0d88a5e9acf008c6b34c6d83c231b258cc5a52539145628a8b189823037460843298f860ca224fc1a5093d284e1e58a129953017c654416982d2490a247c02303de08a43f4920485d7123c17542f386e60bca69ed2551a793aae0118eaa9ae70dcca3841378b6204da4adc95b1d4111562d284548a97008c2a54d2586e2420a52fc1a314bd347e3c893ea935f1dbc4d743298d720ca224fc1b5093d345e92290f8951f00745474cefab7641aa649c5352c6d2e3600b966e96871a0479748afa97a22ba536ccd318122f3c1a68b088f0b1e14848817d21c5128e25284a30b9e0ea250bc7451e41034657680d11a3e324a50ac249271d269e4d387dd0fbe34e24d3cd730fca34ea074d4b101d1211e1088b1e8ca313740a945178b66087c3284207a6225c743104037806e046e1c38893104a05ec04cc00d023501de86280992212081c889884700ee145c7ff4847a222026488483bd040e444c28990c48a2f090cb7a409981324312139c04d0b4a0f046ee409984e63ffc10391130b4a02641d783c721e2013c6ee4099840e444c04c8513848656ea04cc09921ee09cc7ff8035040e444c1e083b5222243c42e3851720c6100c8868513040e3f12289c6070b4a491c4ab8835107249d448292831cd2144c24883e308160e9228bc2072226181c2d28245010a145c4d380ef11e6443441a877f02ea157c93a853d09be5a6a04cc2731ffe081c88980992222211c1da90f10b8e10541d283f907ea12448318e6910cb09144ab4847840e444c2d2928f112620fc1fc92f920c502661039113108e0f0402595bb20c608e404c90ce84e70f54139906301e6010c862807722220534b1d90f107662192139d0c5040e444c2d28273221a145c87b8273040e444c862824500ee44441ea95bb12ae) (q (ReplayFast.packedGroup 6 0x10b42108d7a87d70ebc01985a92d8200ec0bc83c9078e386439583eb111e3f247be88dd2d5a0fd47dc4e198066384623b871907ea3dda1f5c0330b525b0401d81790e560fac4478faf1eee2374b5683f51f4d167623b83ea82f3167401985a902f237ec20085c082f305e42028e008e3311dcb62444b88960e5a2cec17907ee399a0bcc3f7080a00cc2a185411c2205e42418e4087d715142a0871882f300cc202817907ee0fac2ce8e191c21397e2a185412d4938462a185410906100494d8e31163f223c46e81810a450fae2418e5f1c4238dc2d7868d08024a6c7188889111e49d446e83eb163e38443bf8f949cbf120c2a185411cbe3906200929b1ef239044474e5f8b5237ea720c17f2d8538662418dfbad4e4a94977491587661cac422d2c106c91c661de87190e5505e62028033049608cc20083f70d6e21140bc8e191c620b04b0a4179807237ec7bc8f0d02f224526fdc47d2d7d21167038e931d6a16a4041847d03062112265c4cb0fde273a58fc5430a8214822e0c47d090639e2076c3b306c900ce76380331fae17047c38401080a3f0c72096a724ea22240f780ec8b8300cc1fb8fd682f34a7c1f540339d8e17040198f6f076a548445540338066390402580331c82151c58f81791f0d2c7e2e083c11fa2171c1df8fb3075e00cc7208245082a0fd41d28fc30922255c2348fa0806700cc41a92752d56397a455c5470a8a013c1da83968067170401985a724d5211e2a3817982f22c7a2e0cdfb0b82390401c82450b4e151c4238fd11cea0fd47c38b1f05ca22ac409883f1c160d6c7c04e758b82390412286230a8a15047e184091f523dbc73a8fb308e61a941d888cc9ceb05347a88077058e3e12423c5c11c8200e412285471cea3f0c1fa88471f0d39d62e08e410a8615043c681830a4a5b3c46f45c18b82397e1fc8f868b83010c07985470a86151430383e3114649d444b8889251e0ebcb3688631ede011c02d839d0b823bea72cc7bd06520bfa627d51d1eca008cb6d85b1286e57446274e55899a4c3ca2781d30fde266451d4e458b621d042fc4e43970a3354663833d19ed38fe9da96ea938b004400c89c49c5b22dcaad8de09c4f076c8964dbd807a36f21a3c1c52ca50a3e5918163068d0a1e14782869c2f11e423190fc86eb49f41ba41878086061c3504e09848608d4a7f4a4d9066392471682b1149a43526fcd03912830ef44a0472fa616072c4d9818a8d5b1cbc4e185b10e761ab4b6a81dc9beb1bf4af94df1826a4ada6f1d52f0cc602d47404dd9aaca322a341c0230d05375e34c87430bfd37462d393bf248d37363d886ea886b50742ea8dac83832bb40e081bf1555023621a96468117022c0468a1e9b8f010c0c384669b6b1afc3d1400f801e40f259cc00f167136be00790249b5b003c7cd4acf801e2b3a573c00f15cd35ce00794909a97003c76440f7801e03da49dc00f127533060078cc09a63003c77f4683801e1a0a049c00f012506560078194989f003c6274be7801e2f9a0e8c00f03a132760078c9c98c3003c63048f5801e23d2413c00f104d1256007849493cf003c4f3474b801e1d2a1bec00f06f90cc60078330864b003c19240b9801e02e2546c00f151933ee007907c99c7003c74e4213801e084a4adc00f12b5337e0078ece9953003c9334189801e062263cc00f29ad127e007849e98a3003c8d0416f801e05ba386c00f0e1930ce0079468982f003c7504b49801e51324e8c00f13a113ee00784fa9677003c9c64b11801e38fa56ec00f27492ad6007920a946b003c6a54a2d801e3d4a2c9c00f0b25287e0078adc9437003c7134a07801e39ea4f6c00f1c11277e0078dd0935f003c6284999801e28d24c1c00f145906ae00781aa9303003c4d74031801e00c24a8c00f13311a46007869087f7003c1fd46a3801e1a8a4a4c00f13bd184600786109247003c4a448c9801e248a45cc00f11912136007884c8f9f003c3e747c7801e1f1a3e0c00f0f811ee600787b88f63003c3d846a1801e1a8243bc00f11711a76007869c8bb7003c2ed4573801e15ca2a6c00f0a9915260078548898f003c2634461801e1182430c00f12a11106007844083bb003c0ee41bb801e06ea425c7930dd11dde13392e88db3003c7214645801e5b4c37f8a5f18a118661f6927c8c2f003c3f4876f0d3908be02e8862845b3d94b6d402d849208b4322802d10be37047f9801d011e518c78282d7052a185a116c645005a217c6e0808f017e264414d82d6805b003c04781e10dc200b40e58d830cea33ec0a9935d045d00b6016801d011e518cb6c873d0e62003c11686191fc908b600786e10db2023c0f0822d12c2286c16b4645803a023c3749703051e03bc6e086751e0a518c30bc20908560a020f7c47f03dd17ce15882c721ad17be6e088768b7306d4aca4317801e024c11842a5854a4dda077c0ef06321c0442593b90dba4e1c35880230be639c469884d31bfe35cc7e040ef81de00b419f421582920ca2077c02d0cea0d6205bc08719c900b6007870106322c4c4de87ed2a5e0e440998e710046582436f86e112be1a7c0168dd302aa1a3c2f780ef00b6218c30b87772a7500b6738802d03fa3f02016c00f270e134c3808319162626f47388dff2c121d0425587ed004654bc370895f0d3e1b7c33b8e8107220c5c4f686030c2e) (ReplayFast.packedGroup 6 0x223c4fb930d070a3df47c183af0d1913c62228179007600ccb5388a724ea237444484f10a020b941c28695075e1674346c7410d1a1a0c44f459d82f237ec2cf8fb91cbe39fa280c2af0ace05e422296a724ea2224019859d1cf211a473685011cfe167c58a96c11b920ebc1d985371cc1140622282af0a0200ca2cec445055e00cc23f846f1f2216747dc85018a021334b25459d855e159c22280330b3e2c54b868ded075e0ecc7b08537892238bc20e81968a031abc2b285b1104e0f4c3a095090ede14043e38493252d13c60bc8fa71ce611fc72f447788de5a8a222c2af0a52111415785470a8611da222c44509e114864238e6689e30abc2a38543084614dc5b74445855e157c0bc80331472399c73996a708c649d4736842308022224357845f1d0a1114352801b1cfe27bc73042af855e150c2a08c3a855f27cc20083f502f21aa451c82af13e614bc20083f50b3a05e401d85470a8a15045bf8b7109e22ddc5c488db084a2e1c31389510a4211bc7b942af93e614bc20083f50b3a00cc2a385450a8210f451a8b5d16fe2dc42788b771712236c2128b8712a211e448a889f055d2d764f9840107ea05e43548a3982fa05e251ac9f308020fd42ce8179075e13c40be81791cce3a142d296c093e716742a08b03131305e40be81831cf124360bc8e8502fe3efa2ced6250b3a109421081750066150c2a28541121a0fd4298853b1ada367c6d28da71b1e254423c846f122a209c1578fc92dc20ecc2488f68855f05e401d86270a423df47b982af2d7924560bc803b1f5e24547bb495182f200ec7338e85122b189c290490d8b3a150c2a0840907da30ea46dc0331d0a5b8423c84531f5e2c044138f6911830ecc7e448559d0a11fc7df484788f23dda3c5c6ff1ca91c660118a34802f1cec4e194a10d3a005a157c17900760ecc15746958d2a3a12354ce671d0a211c72343eb9d6a0fac75246959f7e0fac7c145fdaa9a1a8c42a446b88d65a8a2e0c5b10d2a110434e85fc8b3b151c2a18541170636122bacd6b0846355a290d6a72516382a278c5470a8213c4216842116e113c62a3854116ba108c5b24365882a302a028c36500a237ca0bcc1791c01139e2b596e71195113e2e383c91b7600ca1dcc6a90212113a168c3bd262d05e601981791c620b441dc8e3707a6209c3a0877f0d0638f423ac5430a8211fc01f85a5255d0ee60bc8e310772386c23f8258877305e4718847f0772370c16883c7078216aa1dcc2d1078e05e471885450a8211fc4fb8889116a5a8c71284911c5e108c6c442d182f238c42a285411c5611d401f82d11c6e0e2e2cf83bd119a0e22168c1791c6238ac23a82d107ae0f246e183b91c350b46715803f02f238c423a838b05a2386c1d885aa871738ac0bc8e3108ea15142a08dc3077e358c4608d5e85a33ea471082e5147238f20bcc179006611bc01f84791c4a38ac357855f05a238dc1e985b1104e1d043c9879709ba1a74011849312a10b462af80330b3e10041fa8e3d1c425aac93a8889070e2c541d783b31b86386c68a84910cb61a8c26e4259876621142734179807e0fd4710840105ca38f2028c5470a8a5a7a019c25900a20b440bc803308fa11b438c8fbf1f223ad49668835112a49d445596ab1ec22cd47bc425985a2014401a890d02f20fe412c8fbf05ca3de212cc0330b520e2c44788dd0a8615043c5852080a30b4401985c104b20b440bc80511f7e3ad402082e51af1014612c81790066381c01f88db1bee010c2ce8fc900a23ebc278857480a305e4019803f11b616747e483d71a663bdc02180511ed21cac44a898880a3008c16885430a823ea4028805d260643ec2668d8e8b3b010c019803f11b6008c0bc859d122a3ebc7b4805d028605340a487c11e9a00ac16580fd13e5381e72381790066010446d8e8484b300cc16882591c6211f448680411c0d35e61fc8f7891b716a446d4b35878e00c2486c0330b5209640bc8e3d1c62236e46d96ac8b4700d401f8dc88897151c2a285410762130c46588cf112a223c225457587a23da2172ce5b2d550b4612c817908060fd471e8e210c0e5aac93a890104b2381c12c81791c7a5adc019425985ca00cc12c85a31bf60b442ba83f51ccd16ae2a385411ac6108c6aa45758076168c1c5888f11ba5ab4449883f0b563ad2168c03304b20b9401d85a307162234482888f121a0b442ba4601803a2b7a23bc4231af10b9623b8601006609642d1854709060fd4172472b8a8e1514a8246018b8200ca23bc0330f120962172ce471cce091417243eb810a151c2a196a11cbd0ee62a385450a820ee40278fb1072d09661f58179006616a401d82591f5e11dc2ce8dfb1f923e0c2788097812e3da2278c03308ee15142a083b1119a1caa04bc5471f5210546fb83bf1aa900c62488415074e2cd404b85670061096601d80330b5205e42788f9d08da0964b5944f182f200cc2d486011f7e157c27884831d0913c62a185411bf6363c2788f828c0305e401985430a82180423e888f11ba148c0bf8e8487d70fac70842af908a0aba1f5c3eb075e00cc2d496c1007605e470c8f831ed2245423e83f51f7d38662d496c100760abc444888f112a23741b28f5507ea5ad47b04e1187d600ec1d781791c220f4c1ea8f671f9237cc15792c1115538461d780330b525b0470885470a82)))) (q (q (ReplayFast.packedGroup 6 0x3aec23b87fb111e27f2023c03302fe1d1400483c1008e03b40028e7908d205e2076c00907820fba023c3c70a8e15142488d5708461372004c5430a8200240238dcf02fe37b46e4847f163e095a023c0f3000600040a68f5c8013000c00080970066150c0048f411bb63cd40bf83f91e8a3cec0a48e5d080a03b423f8f4d1e7e0644b5140098012373c0bf8ded008e20f4448825708fe3722023c2c113b9002600080f31cc2011c00080f31d3e025c2c8883d11220abc23f8008855f27dc02340f381e6025a076c3d50a6d011e0018001012e3eac7b38df3078e08ba002c46f26f624f2001c005007e11e400183bf0709000e00182af1b9d000e1c482af008e001423c80330a8a15042d680031be60b946ed869901da1c3c47088d109890b961728003800a11e41df800285cb0e241578047006637cc1e48dd6855f0b941578ebb0713001423c803f0a8a15041c542e5812e0fe41578097000a11e401f8003077a3df417284051f910abe023809700860f42023c001008e0e241d782af1bbe025c1de8f67095615142a087ff1f4a04c447b815303a630d2023c389075e00041de80471ecd0e260028479007e0e162a285411116130a157c001000a11e41df80031d3d03ce079848082ff100c04b400988063d82002c09701ea00142168005012e10840bf96c8800b00246e483bf012e15040028d6302ff100c2804005801237241df817f0002398400285470a860abc6ac8d550a02158c2b08998855f00047308097082a399c2028e8504b35dc495296aa82ff151c2a285410ae9011e6eb8032801300047308481012d00162a185450a8239b4231800902fe39fc1de8047098600143cd88ca82ff000473083cb0b8e3ea49818e471cce5b4c02082e526fa3a12004ce6d08c6000473085450a82168c6e4817f077e39fc00483c9115213020bfc5a31cda0ef402341798066150c2a2893d1112210445a8449077203f472b809105c20bb41c240ed8b62171c48f40038a8a150400140478a8a150423184c30013150c2a288cb119e22d444784470ade0e22001c8cd2631000600080091cfe03b40bc83b1008e025c139840307f2000a0bcc001008e3eac1d980ed112a3abc444928e80130004023809700123eac12c804988fe0b42004c5470a8a15041d884790986139c2254001812e0fe42018273008e000444c88a500060ec47d796ab1eed000e44a8889000600247bb4003913222942a38543000615b41f140099f063de42d284730705000604b83f90bae011c2a385430a8a22ac395817f07620e5c1ca8009000215ac1c3888924ea0f946f281791db9011e01982af104e1dfc13980970a861504201804708a23efc7938ef71d0a1cac23f80491135011e04b8403008e0ed401982af104e1dfc02883af0b4a11ac26a872b11322294b558f7908ea399a26aceed08ea3932235c0330e8216c479385c91bca17dc33b8628855f011c04b82af080a2302157c097008e11ac02883af07663df4b5588a3112e1cac157446b87660ed46f94451808e0ed41398df687df01447b9844507de3aa2222c097080a3e721f7d6ab254a4a3a1f5c7410a7d011e0238899112a2294444928f04e63b04b55928f1d4a01461fc8096808f025c2a38545072e011c02883d510c501462a38545072a16dc019805107a63ada1cec24328750e164278e4c85a3100c7d342af9a663bca139c405012d05fe04b8deb1dce3eac0bcc3d71a65025e1f583f507d605fc04b8e7302f20ef41d883bf1cfe39847d48dc882f305e413982af0a8e150c2118d5882f305fc04b8e73088a0fac1fb8e850b4a05e42258e6082f300cc04b81791cfe16c4139817f07d61054aaa96ef0b8e11441f74179812e05fc7398273088a0ef42d54097855e11140bc85470846025c7de817d16d5025e1578273012e0fac0bc8bd102fa11140bc930d111e23742a185410a461dd47864273885a0aba04bc09704e60fdc1f5427382fe11140bc803b0a8615047df8faf1f922434b7482d0812f05fc22283eb0a8615041fb8fbf1f5e243429188dd111e221c1d8809682ff11141f581790076150c2a08521073a09cc0bf852311b2237445a888f08d64c341c283af07ee0fac7b480311f3909ce1f580331cc20f1c95583f709aa39347428dc904e656fc73f439d82f20fac01984f1073a39fc1fb8e85261a1494444439d82f200ec2a385430a8a15040bf852311b2237c46e8895104a223c977856b1f160e7226ac3d5055e15941f58033082a017477092bf09aa286c3d896cd0ede1b92290ceb51cf216b42ce852111c23d122cec44502f200ec77545218a42351c7dc45219cf2014c0bc4445888a11fc2808fa708de3e442908f610b3a13c47dc459d888a11fc2808fa708de3e442908f6100661abc0bc85b107a61d0441386eb0d060ab442a859d113a20fc9588eb48b3b00cc455872b1bda3c9c77644458a0200cc73c8e7308d239b42908e6109e239fc22288d90a4b2254455872b1b923c9c7264521966a0faa278c59f02f200ec1d98845070d11160198e790a0239cc2a18541104e1dfc4c4852487d7111427883eb0a0311e42398e7887d705e422285012d4e49d4444825707d6391a280c4f1095611140bc85430a823de4733852102fe148c46e888f04ae3a92278c44502f200ec01985430a8213c47bc8e671eee05fc23f852311ba) (q (ReplayFast.packedGroup 6 0x14435182d701de426cba6444588820fa40048437013a3fa47828863086e134c9a694f70a0633f43d2956c888310dc011875119ca00d41f787010912004400c827128820312028c0512c9256d40c843ef8ea23394380912e805b1a6434d8751001200b434581dd0856495c02183ef08ce426c16b80c314d90fbe21b886300ae33421f2c7df068d03a63ee80e881ab213416e405980361f3a002c7ed08061094219842f01aa111c18283ef003600143a284d3207e305c734942c800b11042018425086610bc06a844707de006c11796910d261fb4011867707ca111402c86e112be27b400285b7074a29bc3b98c6480b3100c21283f9086610bc06a844707de006c3999691088a00243f683e50dda5c0c1d29665277a3c44182805887df08bc34987ed0cee0fbc65583a90b6e112c3a780092e060016182870f055a57d47ed942d1bfa00149b694032bc5112e26983a6888f10bc212969108564fa471784d3088d0356217822f089612ac21784252d22008c220844500120354930444b895610bc212969108661fb422084450012111c18d873308961efc22797030749113eb81956b0c8a3512225c7ed08931a2c0ee44479ba65cc421544458e864fa42154441885e109434c8f8887f70efc1de905487df1ef437f874a87cb1ec435786670f990f8e7f582431fb90f264ab9170877342f42419172814f029c79b439783de255a1cac4a9083a16e21c5cf2707b2053421b87410b623adc7b2807f045a19942e2828914ce15dc15582d687131d042e1953f1f5a32721c2c5a92c350df611986d516960d960479462868b0074548434197760c5e1808af706822f92180c34d10f10bfe010829f04610bce24b870c85cb002438083fa85a316c434e85fa855f1ac415786e305a20aa40b089ba85a30594a0f82af0dc615f40e58b23142a27549f342bd85f21744104801b10990abe29d819302c61ac437586b105aa0aba115c41b074906563cc939a82c71b740b187910046065431a89770d21065600e87e70dbe058c3c882bd0456008c36e819519be0a0215ec1630dae1b740d8801d0c9e09ea15dc02312bd06c6129887d12c1058e33a87e70dae1b7436f82bb0362064c7a58793034e008c00e81cb164626d48798b4902c61cc40ca82ff18da12241288cd083630af40d8805b10c624bc2fa800883630aec65d80f503610af615e82bb00461b5c36e82d1197606c421b8fc112c229c20d8c1b100120a02168c2bd018603c429d84ef19a10af601186dd049237042c2853b1a610aee15d80c30576072c00e87331e960af413f84c7062e094215ec7330fce008c36b86dd12c20af215dc73300461b5c36e87e705762c4c4af82bd83ba1e4c0c942bb8e86002458942af839650749a384ef28964d243e08d730086258c02d8300800300043fe4273800220aa135c001105d09663e082f28127072c0498990845711041154191ab962e440778b97060e2e4a0bfc26b18a105e69bf863281e7260c10440ed82661eea04bd1f322960af48d3406f9de2405c0f79102806b339456e403380de2efa004c6dd00461b5c4af80090e6615dc3f68033295227b43b784610e8a4e9c1828a3b1f8200d421780971bf254f406acd832dd5025e2e993cf04d900d634987ed086e008c4af842f006900ce36e843700461b5c4af800913da1d149d387330d261fb436f8271063200cc021966d294a10d2019d3a7147610dc011827112be15dc217876f060a02744d9953d00662d145f895b727ee0d0457b4033968a12e401940599db24fda019cbb10fae2b0c064943080131b7434987ed086e008c36b895f006600243de87930ee21b7c4de80350856552c9a4832f23fa2eea01ac023008659b4431805b0869002601987930ee21db421b80230dba253c98887bd0fda1b5c4af94a9006a022ca3184ef01de334400494a4806b1b7c36e802300661e4c4a7842b0ba64d2401a405189d6011e5a591fa806b1dc4217808123fa0d12019c6dd0dae1fb4011895f03ba1a4c201941c80631e44567400989b6010c43192a100fe016406c80d51e090016824847f1fed000e1be8f208003000422780048003000474f8001000a00cc0018f5d0e820f4c0048c4f1ec1002600080050082000c7ae82731ed200cc3a085b100123d6435780512db61bac7aa877f055a090c7464009800227f444488b508ee3982002c001000a398400080051d3e3d9c004817f1ec211fc1668a24800b00240018097006200147d582d1012e0fe401a40058062011c00280ed1f2e3d246a88e7e81db05fc1e380310012025c2a383c106ca00d47bc8259080a3efa01ac3c1006a150c2a280ed08d224f44448893116a20245b9844881db3dcc12c8444800b00c40048ebb1d52001472340318012000c2a280311d5e03b475d4031808e0024001854500623d047a480ed878e12441e08c0e80630024001803300622c047d583c100930b0483240318012000c089804913ba419441d83c110e63eac7958767006225cc7794049858e0ac472b403182fe0f1c01986af09222c040188459003604449d68ff30755011e0048003008e3eac757804900063e340028e728093000c7398003012e0124001893d144a222415682bb10823c8c96b880705c2213c77340478066151c2a2817f008e3ee473f847f01da3e5c2488b011aee044420e88b881db) (ReplayFast.packedGroup 6 0x15c34c9559164d00e60eb80550496423c8f5914923da169c01c82330e2220f4408804b059a05f47c9800d2c9d075e02a81e1229208cc13e902f03d203e41eb869900fe265451493512b82585c4c2827f04320aac8d282b5103a4cb44194055a292423c01c81d7046609f481781e9231e03e401183e723d60f5c34c807f132a17ec51493512b8217fcb0b91830b6e474c2d68055084e47b41458835111224049588257120e0ab4365877f138647ba145c609010649cc2bc87f3158a0a2c18f82ab2349109e1fb8f1320d90f9e2eb82510466101420083f7211e47748f5859f23d245240c188f2877f0b340254397875e34721c4c61908750e160208a78870749c4b4d4381a49e4cd21adc1112a490bbe1518d27054d000e156800320050b3e16f82dd13a20bbc1554247859a0b3c03b4237807a090c16694f2842308e4acd41ef85923cca0bdcbf726aa4dba07ac281043a09fa042c4d3265901d66f792a2809701d4025840121cd012e03a804b0806416a025c0750046091c85b817b1fe2012c1eb80f90d3251cc9a88a2904fe021486d80f521c20ec4b0582ad002e400a07ac737288902167d4961721ba16c430380f4809705ec7f890b7048e00ec03a90e500960ef487083f521ba0214303821107ce102c07c8f630cee5112025c04b216d05ee85b824702f631c4872417b80ea05ec1fa90dc82f742dc34c824700461694042860701ea07bcb05817b06b60e020f7c075075e0efc1c490e081eb42dc03b90030f8501d603a838321b60e1407a8ff109123ea420440f58706436c1c285c721c601d482d823701ea42dc4ab96f503de3adc870438580ea416c11b90b721ca0e146388ff0870b0e0c86d90e300ea416c11b80f5216e0e5c1c290e108e6255a1cbc48900ea10221c2d0b712ae4aac23b4383a16e438c03a905b046e0e0c33b86930d32439c87283b3251e22344828a5c870701d482d8237216e1224873807520b6438c0258397076a0ecc1d88ff121ca43843a09472846f42dc122849721cd03d607a90e7075e42dc03a905b0426433411b95ba81eb0ebc85b80750096416a03ad0e300ea0ebc20290e707060e1407a90b70082109c1eb848107f2437413d8a0504a6433411c81da884f01d41d7840521ce130485b4385875e08cc12490b7219a01047844383885e01d620283850706109c87290b701ea439c03a8ff10782144a03ad0e5008659b469990db076601d2213c7411f490e1685b804121c6439c03b8385112620fc96143838706439485b80f521c2109c1df83b11fe23a2486d44278d3217fc87190e108e6439c12b8889112a130c2d880772ed659bc21344c38d3217fc50585fb218e171c86d8ebd08162b321c1d0e321c211cc87385a5077a0e0c446890509860fe47cc90dc898742dc12190e6898316947f892f7112620fc12194f0896b1e540ee4489880210141fb905b21ba42dc2448497846e084c8664489a0b616b43c288f289030f2c86d83af00eb439c86390e500ea42da23bcd1500ba0fd420a8a1321c60e9c4b3846921bd11d6b488df8879b171c1e6446b88d60b047da446ba00a3bbc7f64031804611ac9dc803118d511ae011868f2425118e0b187a288c31a144b441ffa83a06540ff44518f261e5c0ee444f8fd24e040ca92e6889737fc275403192f218d431f858700624e0a223c97b1191111625a9672888308641404329977a0e4c5e443238fbe032c1a342e5834629da10fc45d2a024b5a109c24b1741081e3f593e482ef087c12840db8076169441e883910222244482893520a6147c48340ad8e6e10ea049cb110a4d01465259518805b2efc60c834f17f1002620f927d01b500160028008801f2d6c8fd4009805a024c0284005800a10bc0168699001e024c3a28df900123262049c42f1a661a2c021800f005a10bc21b809300fe421a049c7ed086e0d940478043004601fc4908675012652a459d87311595003e016842f0866100c00286930fda10dc011868b015a010c9508863018a248447b80ef00ae1e8c33a81cb0376084c007816705ba39a45ec8206815b00b4056805180a210aa056c31b000a100c1fc842f005a1a647e0868b02ee14b434987ed004616d4056832305ca1becab3833e85cb008c2b9859705ca08944f343238d261fb401185b5015a3f0419181af04c20cb419f43238d261fb421b80230b6a02b42968cd105ca277c6fc8c9885cb008c3de8323295105de3f686990d2600b42da83f9000a100c219842f0d163f0412f86fb0e9e0774132831b09560c143f686930e1e19dc47b814502961b641948fdb1cd23c84ada8176840f3c845a3402d8d3200b438082070632374a103c403005a0b9406182070e8a29b4a079252840f00b438086990fda1d4418c802d84e2092434c842f08660fe421280050d261fb401685b50df61d44103874e82ef36fc0bb8d74840f12ac18288f7106100b6124868b0d32030c217843307f2100c00286930012110410387310e8a00b2103c52d0046081c22281f5277a33f46a29200888b008c67482078636081c30744418d161fb43d88699001209c42178433084a0014102857b11ee1e0c1388d33018610dc04e815509560f1451390792ae50b96349802305ca1e8a02fc05f1f4501462178d330d321a2c34d84330d260014201842507f211040048155088a34cc0aa84ab07d2))) (q (ReplayFast.packedGroup 6 0x16cc00e806706a602dc39e87310d2641d205bc067003a0d4c02d85b3029d019e24685b300b605340ef8f2709861a8c3988257016e0074309807f010a1364033873d0c8e10ec200840d07ee06bc06e83670a06503c68c448d80b616cc327814e83bf077c2c381ad0411115e22b910b08d243f222bc47f2e9d0d4e02d87910f2a281c24680230b660534a9a81ad8b1a1ac4794414f8dd23f14372410d9bfe10aa00aca31003a592ca7b845709ea2c4408680151482135c35040d381a6310c0a79641160e301c1a8833b174e4fc45fa414f81a6310cb2084c881a70d4c264855109aa007460384e709e22e9c1a985011e36034c4a18b0714fa30fcacf88e924ba0c14a1381ad03462a94327814f043201ac64680e68a03135456344f186a6589a273c353160e2fd419d8c0689ab0d4c5838c2f0a3613520b6c16d2085135626a8c06889f1c246f1435389e2311c60384e7089e0d4a278cb1709cf26dc06191072af10d4e6258551185e14641a9444f8aa20074140844f187e301c273850d185d113e00e844f05010d4e2738c4b06aa0d4cabc8b07174e030c88344e7988613563f28437154a071c2ad894311c623a418292f124ba1094611942f25b60274035896f160e0d4419d8ba717ea4d349929427041a274c5da44c9960e301c1aa8c4a816b562cab084290e1202d2262d421055e4652261c1b12c01106618e81d316ad0f8e1f182411ff5105e01c847900950b2616582c921850cae0588aca8613272484b41eb8d0e170209bcbcd1a760d345b34129825204da0ecc25102ee4df209bcd0719ba0c246a74129997a29fa04bd3fd04a1021e3d8808681271a046ff83a31dad00ce2f585f0802f07d410c8250801303e400487b70e8e1d2434c87ef0876024c17287e70f6604a400b93c319f9005e00487ef0d321d1c39d812900de03e43a4843b002e025c2e4937f2be603bc2048233082a00cc47b8c26825303e400487b70e8e1d2434c87ef0876024c17280170fce1ecc1fa853d0a12522413f8e95197d040e7ef8038812f39c45ec900319b5024e1728f25036626bc1fa9303083d00ce881923329a645b200bc0090e921cec16f400981f2005c18d80090d3201fc01986e12ab2282c7388f2504fe0a0413682d704322132019c01706360b7a00bc0090d3228a49a880f900fe008c38780971476005c0498305063227ac01982a7084603e42eb93e90aa2108c08196288127008c34c8a2926a2025c51d801700125dac7748753139e1a7c37897311e4a03e403f869914520a9c0e9802326a228ec00b85510bae1c3c04989eb084614d4294810319d633d465b8cf103d633da081ca511da6132204bc69901f210ec0048a2926a201fc01180970e8616c416886ad002e556450596170f221dc40b189811ce204dc47b88430cbe08cc09492451d0e29349978d170c36169c0818dbc82532f643c28581167e0cdc5a740978d3203e4514807f03b2025c1828319028e0a9c0948f2119b6160428588f71ac21022094c3050876105420b841911ee000c2c0409783b21a6407c843b00124d4403f80231e4a04a4bb58ee90ea615ec2d7869f14d25cc420f83dd07ea0fb40d98b8d19fa025c55b8cf319ea33c45958cf7037e1f84b8941d981f21a640048a2900fe00ce9b5852700de23dc50e845f028e2662004c69901f212ac3a084d90e9a050c21d80090ce6421416f803280131d343a082df01f201fc34c8a29010a1d0426c88c909861dec3b886750a7a39a467e84d3260610ec3a684ab0bae076420c80dd001213147388a69012d076607c8a1f081a0cac0ec44c381f21a6426c807f14521d343a084ab09860aa49c380f90067400c01944c597622adc6798e6519e9130e07c874100fe035439a87412c124ab2260c6fd0bd2505203ec57b0b0e1bf429c403d809601f401e906a81b703e403f409781b6025a25ac68f1275125ea328219298912263808974890319a4333951688ef1d04b6d44738476084c36a423b847641fc11a906a889b02fc02244278abe00e21f3c1dd145a0bca1cbca730dd10e2eb8e852c866b0e2c19a42b58e7a1e5ca6f42b3856651f48bd42b384862e02145cfff221d09f60aa802321e6010c565422d8e823adc116971f0c2e17fa000c0cb1186000213dc44d26c909768138ff284b709ac42b825a84af1e4425a41ef886205da0b6c07900f605b2066c0cd050107a6a7a956a83c300743e841d7ac3a09d45aa40db860a07bc1594055824e59ca01cc1d723da036c13e902f007201548a4804100b603e413d825304be463c30681e110c60fe41d781db23b907860eb81e904fa40bc01c805501f2036c13d825f0c1a463c12991ed132a47ac8a48041211e3db493988350e21075e13e902f0072097206dc693086e09f4817803900aa452402d86990d3623d406d8043009627e4a69842f08661094b4891d72a62320c6428aad1a5a320206dc05504fa40bc02d842f254d015601c827d205e460c8a480f900aa47b42d381d723d6095c14581e10ed219dc34d8839106e24143fb8b190bca47748eb83f5082a01741fc91e91436423c4ab925101b613e478a918e851709f481780f900aa1fd212bc27d205e03e402a87f5072d078613e902f01f200e414041d78d32197a02ac9f5007345241198039077e548a01cc27d205e00e407881e9075e3a24699886323ae) (q (ReplayFast.packedGroup 6 0x2224b86441f88fe047213ec1cb26b609f21e7c3d70add0da61fc841e867b1a4c7fa42eb89022522000cc2d00022c14b208c4105d630f4286801d1546071c602836918920f3c069815b09760cf436188e717e60d3c4938bcb12aa11845ef43cf86d231240008b050cea2fcc1758c3d003a2a8cb208c41038e072c6168adb068630dcb9e8bca86d300740008b0505020da406981632d390da60008b05003a0a0413f946717e6072c9ad8c2d2c8231041758c3d0a1a1c3c25d926d116230dc18294cd0c1632ec13e83cf045e25ba175c001160a04160b385312e990006000810517e500062fa80010bd23122000c01d05020da462087eb180a1dc41758c370002034c3798c2d0962007455181bf089e53347a786bf0b510da66028c2d05d630dc00080d30962154428d8351174a113ca6688b0820b0cec6024001980a17c42f58bcb003a2a8c0df8c2d05d630dc0008c41095a146c2ab88e711862dd45ef84e9101630f421e810480030bac61b8c2d085a30542578c0506d228ec00e8aa3037e0e445ef812d0a52108c61e800118410bae60282eb06aa3122175c2eb0b4617d65e585eb869a30122d1c5e91892310461685eb0976034c18d85a28bd717a46248c05185a310428d801d154606fc9c288ef110a17ac2d185f5299a34f22fac5e9189230141a88ba5089e17c619d8bf28bd730146208c2d0a364e144778885003a2a8c0df8305063634f22f4c3551809179610c86628b8b12ac0aa426b81d6497413544118cb21f84208406d8b6201b463085c489030a8c2408a8c8bab1ca49b3815a8b972ce4a3143d9828e4a8403f817317cd0ce630e8a5a85c7136c66641f9a6fe23d20d4c3312949048e8bf81a907b23bf40a6814900ee47e416088e1024620f4916889105c607e491f83b324223b9424885871c5e107458842e380823bf41c341f98b960f64431805b2316017490881a9029a47e416080771dfa23840918835245a21040fc82e105c6079416f92d6835306a4021833924720ef41d8923f07a2484219cd17f067241920d4d17f2472172c91f83bd035256ea2e5c3d90a871a642b743d9a2fe0f648fc8077029a5c542e543d9860a150c03b83af07b25c8c91c45cb875e0b3498d454387aa150c3aa80d28b8b1d047f98e448b870e941d385872d5d170611d952683b3172413f828104be07622dbc4d108b916ae56f871f15110006274815d00010bae26681d3146504269f6880b02120baa2d4c6cd0f39168e3f386df14391676304862a8a8f4aec7bf45458a8e151455f8d9b1a861d8c6be441395022bbc57f8af915e6104c57d4597984a550457d4429885214bc40a4429951e14f4576898d1746142c2148ba525be23bc4428401172e22dc19d8191172a1dc40938cf9171e58b4740829510ba0d4a214cb9d0a7a2e8c2858643172e2bb41a6833b17222e543b88cf901a612ec1c983052c5a3f046c3825f085116462128b9a8aff2f8c579835517a515e63c9853c82ef086c3e081768a6738e45f84461862a503a19cc2cd00ed0ba621e96d284475904601418b8316072c0a9802306563d2a0c5c07b03964c2c0c5807b02a3072c70a8150833f008c4e240ab860a59042bc9527003a067c54b819f0396088c9cb809d02ca15e418a831b060a59040698c030fba5464074805111ce031c461892710ee2f4c05583bb11f9067e0e582232896142c2bc831506360c14b20801d07262a8406981cb2896142c1c99397013a59045ee81c51c9621fc49388690fbe255435f82dd05060ba40cf83468447088c2bc83052c820ce45f842238afe15e418a831b060a2f4c00e8533152d07fe00e82810fd21184ba681ff09de064c1118cd08a671bd41d796410396300c3ee948b2b26071c4738705124e1c9c35f8bfd1bce302429987e908c228b416e8c0109ca35cc286809d018e15522c0c42517f515fe18d80d28af30c6c1d796412bbd15d635b82508a9f153c546456f8a5a17fa2b6d45524ad15ae00e8d80801f37e400745638f520b04275456196da2594183830d1a21151e6ca8d7b1cee35022a2cd3f1aee39dc6c54543a8fe2b9401c42298fd208a22a0c771080647fa29fc34d06962bb229cc42f295906b62bf81ac889f113c74045378ef229ea296c3d700110af63da82bc8a4b1bf46d741a3835e068a291c68f18f114860d78a5e866b0f6419a422b8b9608aa0cac195055d144e07c966c8a2318ec63e42fb835e0bea05cc1b50171120621b8480893f1acc24f40f78f7203da281c57b1c3914060c48b6089e3008c68644e7964e0a0226acef10cdd13261198a58820b05c408244c38aa21442246d6dd14890e5e0e389ac86a7008c6a94331826620320d1c1a306610a36011828c864b1ce46fe42fb83460c9205cc1a50171055e14a82fa829f1a4c033c65f003a008c0a6861300ce053c26984d902ae10ec1fb8213182209fa0abc6370c82055a0a7c14f029a0d4c02580672006184c119864728e64f848a694d323ed0d4e32681430292053400e814f00ca191c327863d1b66008ca83827f04ca1ddc72c8e9a82af1a644ae414f80ce340a05bc6a30dc9019e0a685b300ce1cf43ca839680cf0f5407c8023066a050c0a680670b661a4c05b873100521364308843b029e055c3d881dd0b2e1bb42ea841d143e426c16b414f8c9e2c4a05bc0f9029a16cc6dc839680cf) (ReplayFast.packedGroup 6 0x150c0aa411580d20fac66640698b621d0c34c8069066a20a2034c7430d3217fc1f5811500d20f5c9e7411587ae4c2a034c699003a1d0c5079437050209fc2d893652a8a09b410d84e704660fac2fc8ff3040e063c1568f1d26ae171c1d783050bae2b9c2108069162206f408a87810a8a582c9e341158c360454b058de8822b15145444069a6164f3c6cb802300d2248408a43838e4a16647254365849217ba113c019044e359a19aca0f18c21b92187c589009509be32c826e85ff34ec691833b16cd0b2e17c82d6856b5074263426f8fb619fa135c3eb02a902ee05d843a83b316bc0ec857d04d64f2c00c86990462251a0dbc25f036d09ae2d7825f04a2100c3d141d98b921dc42d7857d1ca625642ff87a3080610c40ec40cd84de033206ac0d5063907a62e384371f8207a46684255a5760752126c2ff0df108f64e09310846b12cca45422d826a4b8a10bc3d504f907de00e8ac883d71e9c3d6867e83cb2cc4595850d165d078e24885c28343048c3cf417f85da24620b5c6b7174104e64ad84f90aa5048e13c877106b104764b8954682330c1423582c128da0b2c1da90b8819b36e40338ced0ee20b7c1a04067804603fc08080cd0502575c033827c819b040407f80cc820314ec23140ff82c61a4cb8040f9888253d2078c10f05b902e603c807b06e102460e984cd117d02160d7865c80e73b6c821859280db529c37b8dff208a4a4a019c66b081900362d68245256236f441e800d10224ffa005c825023a00fc12a807308f2002c41f80f08017002c412811d090600fc12a807303ca046407e846f083e20fc19a806d00660cd40a794f71602121c01f89dd2bea44fc88b91370766166c969406d866a03f403686af29ee5c7c05c8493010a44f47ab91c8810b13cc27a8149029a287c0bf8e970af60ad2036c335006746fc7ab91388017209408e8483007e095403981e5023203f4005846f08f2107c41f8809010a00cc8dd901f1fa646fc3a083d3189d00ce404883f007e209412a841f023a11e42378119001603f4039848303ca021435794f701e22c04249809100da11dc11684c7004600ca078c9dd227502168e19023237a1abca7b971f1602124c8d883b5227a578c47c91c9230211dc2d8874126ca1dbc2474073807e209408c80fd010a03e441f811d08de03c403980ff1602002c40480910b6e08b207fc9dd265d01ce07c80850d6200fc412811901fa01cca7b971f092613cc07f810100da11dc2d8848e8203202441f8825023a11bc01f8119001603f404280f101f201cc580809081ff202441f8825023a11bc01f8119001603f404280f101f201cc58080ff012327743d4848080e703e40788085007e209408c80fd00160474237883f101221d44008073012204044ee86f70d6240248a391531326459c23b8741032a4062080c0ff13ba168c240407385c201cc07f89dd20124474427916681ff01b42d88bb9085501ce17082ed13ba40248a3807306220ebc1e0870f189e459a07cc825023a11bc23c883f01f227748b140f981e2021401f8825023203f4006811d107e5c7c26f94f708f203e47ba84f313ba457c07f82d502a903fe80586b118ba068424e91710b4a5a6c93a888925ee0ebc19281eb0b623b7c2fd40f993ba37a2078c085007e209408c80fd0016003408e8479083e20fc40980f92e3e03fc0788de91f02040412182352462466412683ff2779040612090a481e35c7ca7b86b109e603c4091810114a61bfca7341239f024ffc839410194a642042d987990d220c82078d4f7008603c402d85132a6103c6a7b80f100863dd4b8f84df0d62078c4ee915f223e45bc2df8101289e0174b58802b13562ce4a804101890e1bfc24d94e722aa275c8b88383073503c607880430b620f4409c8f2f289e0b5451f8707093e3c9404792d10312518a07fc83f13ba021419a814f2bea00fc412811901fa03e458094f7090e002c20f80ff22ae45d42de83b308c103fe412803f023203f404280f9066a5c7c035810101fe002c43a84f5003a16dc0a4814d002a287c2a480c710c613a41878b2315022c0c0e3826a81f3021401f8825023203f4005800d023a11bc23c841f107e204c400885301f2458c8b2833522ce05ac091911d03ee094c7e0416b8d6208cc9ff907102d60924895416b8086053c8b48217063e0aac1ea85130abe34cc1b1816a8247053c8b494e3225608f49ff8aed1b8e41c207cc0f90246053c19a8f572451048e7c082330d62487474394e70342148c7ab921e810b00fc412811901fa002c006811d0906107c41f88130bd617c40a78123010a326c07cc2431f01021624185eb029e048c2fa8085256216dc07c435b89e6176a07cc483029e048c11c823315761aec01f80f90b7613d41ad90ad06ca39ba2ddc45d0922053c09184670086150c2f440859576137c22e84910d76120c0a781231dfa39ac8ae94ab22c25a6c93a88892e1a0ecc8be80850b7517d655d85eb09063e049ff8e6b20f613d402184668be320fc412811d0bd600fc2378483101227fc808916b08ba12448ae946d259117ae23c848313ba45ca2f4c45d090e169484e90b1076616f42cd839a89d353dc2438b01229a450c70184e88b5303c41b245a3a0120f048b34481807e01cc80690090b3e53dc58084870902401a274c59f090316f4230c39b112a))))) (q (q (q (ReplayFast.packedGroup 6 0x594929829d03624b120b2c16b19762e820b0c69304fd050e52a8360815f098410c8b48811f11fc4ab4035806a023c0a18065015e052600280b8828702bc0e5813306bd02be0578029011e00d45248190815f023c0e58035086602bc0a1806502664aa43284143839610dc0c39397086e01fc014808f006a0a8c15481330ada161c02d92eb04e20642057c43700fe00d43f686990cea02bc7888160815f00d42198699084a154c47b80af270e10dc3d540af886e01fc34c87ed0cea00d40b28f110331023e0e5803502ea1a4c21b8677085e00a403f80af0292023c29d8531030e10940a187ed0d3219d42a983f502ca3c4401e95f51c1a31bc6d595dd08e1059603f91ad02c326743e74143828610dc03f81cb006a10cc37482b9235a2aec5e382a70a9e161c35a85b8811f10bc0a480af086e01fc95081cb006a05845f38165011d058621281cb006a1a4c0c694230812059427f929107e6163415491ad0d4650e20a4c0af095600d42198161029238a40624149886600d401480af095603142988161029226dc0e580c3272e10dc03f842523ce116c2698821179a290cacb4161886600d401480af095605244db81cb01864e5c0a1843700fe3c4437484d3276209c42128d688293316cadb8c52818b33ccadb8cd4815f10cc01c8df1184d023e6b78198806b0314057808f016e0524b1680af0866072c01a950109ba26c20a4c433015e023c0628101a2460a0415f40efa9b65c32062c02907aa062c01440af815e02de1ea818a815f19d43f6843700fe023c07780230d3244cc42682d6806b023c349805b0eee3f041328fc5015e050c50f893902ce03143f680ef0d3204045c58035016e0822062c02300b6023c7e08265015e050c3dd807b005212ac21995270046016c0478fc104ca02bc0a187bb00f600a450f8fc5086658b40b3816109ba117c2128bc6815f072c04781530e421a64a8985d11ba602bcb16818b02f502be0e5808f02a61a64a8985d11ba6538c39086f71be202bc0c58d32815f00e421986931ee23764523408f811e02bc0e58693086e09c46998e3b279a09445918585241902be047805b004609c49e694a50af61614794829700f602bc1b8408f842e09f421b81cb1c7610cc16f82d70ab210dc614408189f23f6a014c08502f61a640628433010204cc01484f90d2615640474081810a1a6406282330d263fd47e0868b0d3609840c4855311ee02040a48a1f0db20ce417d86a305ba126c5ec40818d2608cc87980810ea9062604286931fea08cc7e082610d32031427c8189143e023a040c08f16f61b7c040408f94a60ef41594085810a023c0bd86930d320314099802909f2163c21985591c12275a042c233086e021412dd2a128c502160e5808f086e0274062843300d6021412d8199000a13e455c8ab1179a12fc028425b85de058432e40858396023c16b82df0d62096c3de946f010a35ca12dc233018a1a64002825b05be0b5c04784330d260abc0e5804300461af47f98a3f05160ef45ad814301161374a5d839510c10a2e145903b08de48a2047c233008610dc943808f086603140bd80230656001423385590313019417d82d682f7016c4318233086e0cf402d825f254231a2062c2330a9210dc02180230d264a844318921018a2d2c02b89390312151415a823302f5154eb9884251ba6134c71745498d261b52233c02308ce2b2a2a2c43700fe2642291ce2929ee0c3a1fec3bd1f750dbe163821085032e645cb94011745096e05a84f9173d033e1b7825a816b13e400e83fd019e04cc182933505022fe457c8355183202d4af543fd803a13e4067830507fa34cc2918721029e2884140452397f2033c1828af9281e57a21fec0cf2a5e007427c85ff060a495c2c787c50a460a0421d80dd29ea3aac273824b015a0ff40c992608a47074c06789b1029e0c14b2092570f8a1ed42c7952f09f217fc129887d24c20ff42af843489f712ec5d844f9819e0c1493c84f92552545427d8d71032a0b7a27dcbf9019e49e418284f92a2a57aa27cc4331c6a13e403589a7086e2a646098fcb084a302a27cc433019e04cc93c8305266a5714a87926089d3496471a44a5837e07145a6449f941a0f04ab7449d8b4223b2238d0931872423215bc16b02a906660cc804b059a0adc89a44658e7e2f22194c1fd19fd0ae671a84dd007105fe232847081530914054407782fe0ae48648527029a411c0b5867704663484b2c80770b7e178c47f883f230e326a15ccd470a4d05fe293817f057212745e680778e1e149c1828e690a164e4c03b855f065101de06986c900ee0b3464d449d8632127215cc2b923811276293817f060a39a42859393063a3c8426c832882ff09c41d687ed029605fa24dc7590936090464d449b8322479a249c2431de90ee634c94d886b7305c491849306b50dce1b983b8891f57b4a13926084d309a44e544819c864e5c044433f86b2059419f447989d6339a23bc64b2b9d11ae2ef80d288c700746dc446184a200649fe44418b4e07b205bc817016d10c69d9945925bd107e8fb903722a2288c8ed43ffa99e5c8415143d1a40647521dac4fb0b6617f21cdd20d04e23c6219ac07f0d424a840b9418fa9be1b9435584a4822b007403483eb0b6204540c781551e4a34cc531869909cd02ee05d84031475063e08a83eb00d2) (ReplayFast.packedGroup 6 0xd9600e8ae086c30074561435f803a3fa21aec02319510cf600e8a928657008cae042fb803a55ca0b7c02302dd0bbe01193aa857f007495042b580463ca2157c0231b250aae0118d9c8553008c3074275803a09d214ec023131d0a5e01183a08517008c4bb427f803a2a12133c0230cd5096e011894e84b3007421d4257803a2ada114c01d156500ae011802a842f007454e420b803a2a02104c01d152d080600e8aa883ff007455741f3803a2aaa0ecc01d1529075600e8ae8839b00745694197803a2a620cac01d15c5063600e8a88830f007454d4185803a1e020b9c01d1541058600e8abc827700745414111803a2a9a086c01d151503de00e8aea81b304540ec40d7a1d60ec41de90ee8067008c08986bb01ae00ca05fc6bd285902c62d994610cd6095a03fc01d02c1018e12f827e80c3154c086405f884a1a0202cc30d01a5003e201800e808316d4278400f8d261e8c02f8437085e003c03f805900c234cc9508043004624842b6886300ae08bc0028065086610dc03f87e90d2657348ff941d0ede03dc15c82090d4d003e02c805f0162003c2178693086e47fc15a941d0ee2535408a8425000a10cc215969100c6030405980411bf20cba020c4ab08565a443498677017e082c07087a91b7e03942b18040817f04ec0cc806508f1018e0118f051fd2080c9758f110af63ca202cc059016210bc3f48693086e010c0a380612dfe0cd2030c6930ee247fa02cc05f0d32001418e87e9084a003c217869300c215ecae691ff08661dc421b80e100c60ea402c87ca80c737e426e81450296330c27e825880c3017c00287e90d2657346e6405f8162003c217809d0fd21dfc21b80230d260ab436f896d0dc61b6c03183050d320b54212843323fe0ad4a0e8fc104920fe43b787710466030405983d91242017c3c3843500c2036442180fd2bbe54f405f832481b31b3c71a883080c310dc03083050956052c45c819702e603f4a9e80bf265e50b205fc6932bea10dc33b81e7107224143178e510a66593caf3833b030241e454b40418082084202fc0232d22017c05f820911720444a1440bfaa2237e4274845903e5018e21786e300461b7c00786931f82030405991ff283a1dbc4a78699084a10cc05f842b2d220804101801b00c60824b468df909f20ae205fc22f1a665052058c00f01863f02007c42f0d2610dc334800504e2061c00780bf0162072c71f86a11a660ad43fc40b1801e02fc01186930162248426287e90cd21ec437191ff056a50742778dad06ca0362007c1870d2604541388185060a19a42198005084a10bc21b8fe90b9606342a091ff056a50743b7836518ca4f3c987826d1c6a37fc007418d886e172c7f48f050fd20c7409980e11bf25a4450d85390eda140a0c3c1850cd210cc1388005084a10bc21b81871e0a3fa40ca96911a0a085c0c64195830e06143498115029a12ac3f48271060a19a421980050f6210bc01181950a821b8c26e91ff056a10d4248876f06ca549ca168ffd08ae0f04a9e41958d2609c40028669086e0c740ca8cd1283a08a20cac6930fd209c421b8fe90cd21ec40d78dd5283a4c9437c4187830a10cc1388005085e06540c381ff063a44c40ea4187800a02fc0c280230d2602c4490827104ca097c8ff82b5030e212406cc0d90f75061e0e687ba830b0454138866908660014212842f030a055421584ab2d22096c0ca818703320b5c23c425b830a055421584371e0a3fa40c687bd042f1dbc104d71f285106363f481dd2262281a0c2c437006a096a070cbf901c210cc60940ff8266085a070c0e10266085c0c240e1863203fcadb89430a1603842a88693003a08240c683152b9a12ac3f4857703ba1dbc2619293084a151a0c6c7e90d26131434581dd0ed612ac09981cb2dd601fc37c8d331c6a06342909292841303fc4a1850b01c21a4ca0e418581fe56dc4a1850b01c21a4ca0e84ab030a142c3f485510d2657340ee876f0412280a0c2c699283103fe070830509f203fc34c8701030a56c419740e19a9a04cc0708305042f00d499a40e18266353400e87e5039215441bd95b70286220c25588eb2dd601ac0708ad511ca109410b40e19a9a04ccadb84ab2dd630644a1850f0a16050c2a88f2f01c208bca1184251ab1050e00285511286142c13381431285099ea1190fe81c304d400e840b08761f9425584f904ce0384472806b2dd609c45bd4267803a2b6425d8ad281c30384205843b09560a5c14584f91286142c34984ab04ce0e34a0e944e852f0384205843b0956306409a829709f223944a1838f00d61464b758b5e852f04d40e288f7071a0a5c182837b11ca0e3c441806b11665bac9ef8b20852f1bfc00287ed0eae14b40aa428b81fe1a6437f8d8d1ba61a2c18289ed12861dbcabe8da30a1a2d8a133c1c509f20dec44188b327be13ec65842179aba356c5608d56841312ec6d141df838e1294b208d38831326dc5894187860a4d22041c01d02c2099c132824b003a020c00e824b04ce061c2d9898b18ce05ac011814f00b601fc0ef82e505ae263c0fe82ab06661ecc9888cfa830f05ac16f408398ce05ac011864d0c7a020c0bd85d30dee01b424c931e82f71a4c211840c8107319c01196910c9e319c119816b055a342420080e51d161ea424f808306b905960b5801d1742092c326864f02c2)) (q (ReplayFast.packedGroup 6 0x51d20a4ce871c92385c853800d2209041e03b8b1281571c14b1c83bd2c162c6a04dc425094501de0e58077063219d43f6831b00ce0bac0028b2301364c2c3a28f211c9d026e03b80051646059c0d381cb063219d418d87ed05d6041c033850b2c8205343458305156a0a1c293809a80ef041c29d8077062a590400e81cb08061974a3b93970156094434d868b0736217c06a40ab8156318a03bc107039614ec29886e90292100c5919397034e0cfc72181cb0d361a2c03b831d09fa06aa0a4c10708062c8c0a481070a760cfa0a4c1a703964e5c18e8133029e053402e9733029215d4b638254829f2c8cb20930b09ba1244083853b2c822c8c98584ab0dd2142c18280772aad031603b80c48293072c4f484a10756161c0e841079492064c0078106827f1a6c2244107820e02ac0e5944b18c5041e19f974c80db3c4c00e404593360e3493b401d8d2606b400e85af079a06b40da84d3036a00742d7869308c606b40228cc10c7a0dc40b58a0b2a020c8408a81492851011600e81ad08c6063a00ec01d04662e8200ec1ad08c606d4349801d18ce133c1b381e0803b01b40e78693020e059412c81b50c7a19341b8824f00da073c349816b053205ec09f92a90ba612a4022801c820f06b40da84d3029e2bb408381c3037e07fa083c463029e03443498ba50c46041c63f8c83190a321c3618268820f06b42318367029e034425586930c46062c6478107193e328436184012479062e5d2846b2b7105262318a3f0291053e9cd840703ae01b40a7818a83af05ac4da41cf88c6024a0c5c16b031506d63498ac70ad606d2041c69301062c4a0dac69307ee09641098c10806709d40194083849e020a019d61d0066075a0a4c16b05b2024e03f8421021501fe0858ba100fe108c349816b0fe2092c56381b50c9a19cc0a48093191101fe5d0810b036a01fc0a489a5010d06d63498ac7049653d20d0c16b2c82072c03695c2831f319c25a410b9742093c085840103260fdc326864f1d96022466c8e6882530084788410b831e15ac349816b080a0684085847318aa2e941008c570ebe314a085c10b0252412c26c80868343021c08584d9025216cc349816b20961b9c31c81ce8253021c085856502d604a40d0864d0c7a0abc0da81cf856a01920dac12902d61a4c2b581a10c9a021c08585650c7a0abc32782330802063c0da81cf03c63cc4000825719d61d7c66a41cf8ad6063c0d082330c9e05ac08580870aca04a4326863d055e06d42ca84050802380caee81e70096135453a883c836b05ac6b2904e8343042c0d0964106b10686043810b0aca10040d04129810e042c2b286930ad610040948cc1034359040d041298216193c0948089039e390a094c56b031e100408581b50c7a193c2d785d7010e12ac349816b0c46282c17e84d9099a2f342b081290d861f4c65c8722836b175c349816b1c520e520d7c2130475063e0b58198821715ac0c740f397820d141488bc8810f03cc043816b199903ce07980870d263584563814904b103ce043806f0d2605ac21680f31bea5262079c0870d2615a2043c07f00de03cc0b591ad042615ac5df816b0ad60adc036808723ae28c4687408780de05ac3aa856b056e01b403281d3287901be3498b130c9e1ba408a8693158e021c2d986930642042c5898c6700dd021e0b5971d0fde021a085c0f302d64aa42d9810b18ce18f417e8f2d1bfe06940da86e918ce1a4c0b581af022a5c7420641af8fde19ea085c0f30d2605ac3739337053a0a4a079c1ad035e0ca408582a70b0e05ac0e980f2835b1a4c0d641af8652042c15386b905461a4c0d781ad876a06b20d7c69303a62c4c563824b28ca06bca24867a81e74cf482180f2821705ac085832b02aa05acb79806c8657319c349816b1c460552194c56b02d650f40e981ac853b1a4c589829d036707f456341ad82d601b40aa418f8d260962036cba10d262b1c036824b0d2601be644825880db063c03781150c9a18f40a7816b1ce206b403f806d0ce20a720c7c16b0c9e193431e86930fe2063c1958777065201fa0c7c14f02d609f4327824b00d6063c01c8693158e587c19e8c8906fe3f2c2cb418f9c6a053c327806f0c9a04d40c7406f82d60b7c200814f02d601bc801824f0d260f3c349814f02d6100412781b30c9e08cc3aa93e1179a51d49ea8ce889ff177cadc44fba68259ca1dacc671625020e041816486cf1a4c1da429987ee0d9a0bdc16b0c7a193414e82990569052633980dd02f502f605e814902a913c60d88ac689d31f9c3d044e793b62f22161c31501fd04762988a48821b043416682c32295043685f82c1009500ce0e2810c8047008c08e401d803a00ca058c0230161018e00e80628987008c568417b803a05ea194c02306510cd600e833482db008c0b640f9803a03e211ec0230479126e00e8f0680cf00740334499803a38ea0bbc01d02ed06b601181ac88f300742d54413803a104a238c0231091119e00e934e83af00740eb40f5803a03d2056c01d01590e2600e838886fb00741be44478046111a206c01d0819070600e81c081db008c076445b80463b0a21dc0231a9510de00e8cd0886b007428b440b8046243a1f9c01d09cd037e00e80de85fb008c17e43d9804643ea1d8c01d13c50e8600e8a9e872b0074b14438f8046338a1b8c0230f91) (q (ReplayFast.packedGroup 6 0x2542008013206202c423486af205902560ca807e807700ec8188075080240d201dc03b00ea101481a403b80ea40d410981ab2066167c7f092ef1126204c01d85e7202901d68028243200a012c04a8fe100ea219204ad0050096100c047903080eb3f8401d85a5090611bc23f8417206e40b481881ab0d5e02541c38889112a49d40918487092240a4969901300ea4012091c45929ca137c396902a812b0ebc275855f09220ae432d822b0d4501d67f080750cee018c04a901480eb188c7f08fe3200a01d480a803b0b4a5b1c091862f0c5a4ae43bf8571206e06ac81984eb0bc2582c3878ff8824724244858891107e4a3c961949509d60fac81b40758076169403a8e050422045c025410b9a9213aa067d2db1cee34a4716407380e6171c2e78756819b13349f240c591ee0f2c048407d80062f32033c24507f641341e08fcc80631ba4144800f13d61dfc217843309f200c423a842a80631a4cafa867726a600a44eb80d7058e07b405388392e4e3b3200fc7af003d000e009800300622c4c0668ac680070c6c00180130ad606ec63584db1b19000e245801308c633b43b8954718d6019c03e84ab09a634040018447006232cc1828319092a0cbc091886b0189000e231801319da01f43d187e70916142caa38b13158e033c67283050296096406e800308c9033e009874d019901f623180130f46122c676976b06321254182850b1e421192009c0131476007400987e70f421dc436f8163068101be0b0825080271b5c36e801300470aec27840138dba1e4c3f381dd0516180c37f86a313da1a7c3cc806f0dae1b7c0b1877f00260734152861f2dc6592c0aa8e870b5239244f582431ba1004e29a86df0f261f9c0ee86ff0026058c596869f0a1601bc5a284ad004614bc65a4023804601ba009c6dd0f261f9c0ee86ff0d4627b434f806f0dbe058c009853f066e0d340e68b41166e0c1c03e40138f261f9c0ee86fd13da1a7c36b86dd0dbe004c150819880fb00e425685351689004e36e87930fce077414586ff0d4627b434f806f0dae1b7c0b18279054a004c106861f044a5b8c03e835716a2033c1729330819f0a9c1af84c9095a2e7c2198b5480fb2bb46268d7f03e6070462f8c7518ee0324096815d04e6033c46a8eac80df042c24586dd02761f9c03e81dd0dbe1a8c03786fd13da1a7c0df86d702c62f64285815503320df415093d282171b7c09d807d0d4601bc274407d8dbe1b7436b8267021604ec3f3962b0dae1b7415d800103622ec40df816302de06344be8b4f038a01f43f1834b0a7e073c9f88b76839f049c2ad416f8dae1b740d882bb00022ec436f81bf02c60d341ab8a370fae07dc63993f102de30aa0dfc13b0dae1b7436f81630fce2cac66a83510676316466381cd04ce042c3d0850b27e206fa0e6c69f03ba3494110828a837f33cc4fd825703620aec5d8800102df049c4a6413b8dbe04ec66a816316561dc419d8cc682771dc436f816301cf1f5c03ec337069a2cfa011c1630602008c36f8163060205bc59681c9164a2b6c5978551003a1f9c3b7852f0f41008e36f807d02c605bc59686d111c6234c19d80230eb61dbc28a8cca8047058c36f807d02de2cb409d833b0da223a492e95b7060a1afc2a8801d0fce1e840df817d01ce50bc0358cc502aa008c35141bf8676146c36888e7117a121421f852f199504ee09d833b045105be03e95b7060a1b5c36e86df02c607243f386ff02de077432982bb166657242eb84d3241105be03e86d111c6234c36f81630aa21d6c3b7816f164a079459782e92a5105be19d8ccb05d2511a03ec6dd0dbe058c3f384ab097212b4596813502de1efc3b6825b052e0d7403e8b29060a32b20b7c4ab0dba1f9c37f816f03ba131c3368ac6816302c408541bb8ad625fa0dac1c503bd004e0098226835b1dc449941ab80d209aa0d3c3d70a8506963e282bc832b1a4c21a418f96fa5c020c5c6931eb5062612494ae82f70ab40434017802e0d6202ad40700a9059e0d282ce80eb08fc03a416585e6077201bc47f006d025611c8094814f0ebc05340e9897e03a2090c5a5024105863499020828b07346b1886f1a6902ae07b872f162610bc05540f7862a590400e81cb02ca0b7407b84c5001e1fa44b49477109903de18d8315060a051407b822301a62f4c104955f181103de0a280f702c202ac2558e9106360c14b20839301a630d464b8c4482c3051405582dd0b6e286207bc0ab05ba0a0c2558e9106360c54182964101ee0e4c28588f1076103de0ca81d501ee0584685886727d905160b2814509560b7418d8315060a59040e5869b0d162c2c24d85732b221394280809d018e13bc1f2850b0aaa088a0b2c0ab05ba0c6c18a964116262b1cb1f8b2303de098c0d1969d0fe1053e0a781650d322c4c1e9872e82cb0f5c0a7c07729b22c4c39780c30add05261d78107815601dc1828107029259040698001005a2d4c30a9401038e08220a4c0770311041e03380ab060a041c255964100ee09640e58675063202ac7478c272da623dc09a83ff2dda10740dd80db02ce5c7c79041078cea5904ab893f706862fc2055c077060a590400e81cb02ea0ab4b3d83150636096408382331492030c4db850b0a620fd4a299477272e3d2c12887f118ca03d41ba841b145a1df40ee82f3003a02ac0a492251a6e) (ReplayFast.packedGroup 6 0x39449887a8805b1a64219800502fa00b47e080b3011e1714215825f0b8206440858124811f02cc04740c79282042ca9340b3805a003c059402d82fa1a643458425086609c401682bf11ee037c063818502fe35a20c2c7ed0e020cc434f8133042a374a0bfc02d018e036c3f6868b14d20662063c271084a05f447b8433060a0c64282402d811e1fb434c827108560fbc009817d00c2109400286930cee0944106802d0f52158c0638bc110b22eaa047c00302fa018434c8433060a023c6fc89410e8a23ecab8417d884a05f47178ee301c6058a0bec69909a6526c03b84d32d76004c5364163800629b2092c0e11fb10186001812500c2050e0078a6c824b018434c842508661a4c0a185c508565a446df80e10249050e001806100ee29b2047c305000610cc5fc81431825018618d808f00c21a6400181630d2645ec807914f22b60eec0be4163884a5a44215408f80c21a64349800f0636154c001947b24c101861568699084a10cc349806100d6003c18d85530052058c47b800302c249843b4883b10e6023c0bdc70f06220c4c170842506aa2054138841282c355c46228c09022230941bc8fca80c31a642128433000a1a4c0308161060a058c0018c4518120444612837906ee157478f88e304824bc45d4827104a250fc5db4161800610cc0bd957080c31a643bf817b02c205f4182815509a61a4c0308dbe82fb0c149308cbb193105ee34c816f8636058e25584332936309a0b0c693055a1a64212870f08663f6c0b081630e8a52fa0b1c693000a53ec33b891b246a5a4424e85bf2311058621986991fb61a4c21287ed0636372c01d91f5077647620aec12302ba307c1918c0282bb1f744a1943301962fea09dc0050325048e104894302e5042e00286931ebd03a6002819a806b001434983fd1009006e002813b13510016002801b085e003e03b8034800b006c2178043000a1094219800f013a119c08580d305f6494c53680e92b22198cb828597097e3c7a085c42f001e4982081cca52525011e34986770f52124c6df401b886610bc00d8077008e0c6c18280d301d31094007809d24c20bec2cb80cb01d2048c6014047801e29b400d842f00ed006e002842f0866006c215869902061a4c7e0825f008e13e40ae810b2b69057607f962c821710ac0858102808f006c0aa842b1f82097c34c81030956011c275810b8e261bda023c693008d040e00d8155001e040c34c842f084a2dec085842a8207006c34986771f821a64217842508560e1427c969104be03946df8e1f06de1ea200dc01b020610bc27c41038856552c34c8693049208cc33b80e51b7e1ea42b18f0e803709c412482330856552c0b186890d2e04549e5816102ba006c8f3835b0205058e215954b0466003c349816f0b6a058a0b7c42b2a9613ac138800f1fe6081421780e082c719dc20f8a7317c10586714815d870a00ec3498677200605740b0915128be44943c4859c82c350ac34c843882bb453c768942a82971a4c33b83c9103a268a09dc17107ea0582091c09d001e00141f287d9068d045e1f183c314a503be0e380cb1e060eec1db8fca81cf01dc0718e150701038e03b9334818f169c121929d121620fc3b440b380060d62058c4f3027d02a65638b1304be20b204acf21200602a417882ad012a4aec55d877b027e026204acf21200602a41788319252602cc801814710a205ec156824702fe0254b2080890b9a02c204ac0951c6a0d2c1a684c319164d6c66b40b381524a4c80182f10632051c0358851058a0a7c08789d1018e091c0bf8b85016259045918095030a0274007833701c600043ed8d2a81630ab407340a9a0060ab496b831d00060ab4123817f011219d45c2409996263c6c56340959a82350c9878d98810b05f44118811145500de1fb83f90daa0fd404283f72bea0fe4677803700950216add914a8017025404086932bea00ec06d803d17aa224c0058957149d00f602584171c520c3c23f8b0107a1002e025803b01b6020401e809500160ab40428a130aa61a042c382a7051246b2042c813104a0f44aee847f01324ffa02ec4250d260204204804b08661a4c0408095007e02c402e808501de223448280a92b76453a054c6932bea19dc22a929d0ae237148ef405d8076017468a8553015102c6349867712ae453c707914481530ea42e784171b6e479c2288ff2810b00fc34995f50cee57747018957010a023c6d581170151023e6d891f4810b477c1d991d08103025401d80430a2602c42198035000a003c2178403010a02cc255804b0102380c04783d08167475c93040b187f202c401d80430a2602cc12c927d158d02ce20180b1007602541ea8417003a57d4059803b098603f41d7804b25ba14ac0c0810c816702cc58940b18076010c2898095085a0fe42018405230a00ec51d80db0096148cb1c914d23be47c411b91f4812b00ec1eb80b1086602542b740b18076069c01d83d71a661ffc11780570d3209642ff83f906d239c40c48364812b100c52b409382fa012a043c2d3009501d61568d1a807701d481a8401007640dc03a9035206211f404382ad080a40140d7881c810f021c03a80932069021e03a8463206900ee0439005055a06ac8198075206a007401d903120ca0ef4213403b807611fc0254087807601d481a85b3003a021ca06843b0c22)))) (q (q (ReplayFast.packedGroup 6 0x102a01ac01b086600e401685590082552c0188047006a08cc00582b90c161c2c161813f01c21dbc1e28da08083011c0188433007200b4161801b006a0ae43858559000a538c020860b027e08ec070800b1b421dbc0684047803600d402f801b086600b402382b880b700a40054039806a006c0168433057210945a14035805a10cc01c84dd006a00b427c801b084a1a04219803900b600a4018877f055a38d400286930cee275c1848d911d99016e0338039806a109400d86810e1604fc3b7860a806b006c07f8133003600c401a815724a500d600d8031059600d4037801b00c20fd434d80312a5e00a4035813f1d02016c138803880b7016c06d802d08664f3468c857b09ee123426e936b08f501be0308067803600b421993dc80c300d400d805f0036011e385860b01620d8a01ac01b006a01ac0148039006200d400d827106620a5492940418036017a01ac42500361a040708031055a001434986770f52127c6df8e8b1f1e1e344f04021a0322f8c1a48e388037006c219802d134e01dc019830501a62fe457c8c1306f6220c47589d91819006e010802d060a10cc069804100361a640238280803701040308021000a1a4c03581470072006c01a90a902f207a200dc02100d600e401680d31f8201dc182843304c22b9c0028693084a006c204850b024605740508b0312862bda023c0050d260c940338d12808300140168061006205341828021086612aca938fc10cd21a4c6a3869b0166160c13088b906720f9a010c077010a008421980050d2614f40374021884a011c0308031000a1a4c3f495472aee062c1b58c6b0d320944138861d27fa01c407386ef0032008402088b902ce0e9c22f809a810b1a4c023800500621a6c34582710d3216d4128842500c20c142198085011e1414002869308121a6c3458031005a0184053861d018e14240d182dc818f114c06a40a787361bbc38c8371117213cc987408f8ef6088438c96e2810b1a2c34d801b07ea26a490c89bf0e0e4b62023c0050d2600c4219802d00c201dc019827104a227ac16a80690d7e0c1415684250d361a2c0928a2d081202143c984510de2023c3018537014e12ac0a68165008e0bfc7a78bf8814f0014349803105aa00b403b8425024a1024345843304a209c404284510de214bc285803313d61afc1198305055a034ca9e81232bbe052c7a78c03175a2fec2ea87dd0cc203ba047c061006201a434995cf060a10cc38c8504810b01a47f9885f0a7a5b94118920d0dde006415f88b9075237e49304061862a00c201bc2c1059245fa005c06b000a1a4c2128409001600da01cc02d0866034c5cc8a8f174612fc3ee8fcb0b2100c621280610d32023c0168433000a1a4c0708031014e3fd41598fc104c2021401c870b018e00a40a6830514a6410429f8b58818f023c03080e10062029c00286930d320acc7e08ff504c200e4385802d0866137408b40398d2600147fa813f0672495c45c8ae7022d00c604780e100c21a6421980050d2609441388031060a00e406387090e160bc41d280df259e275c16680d681bf22bca5e8094818f04cc09f83030d721874193824c807300b42198bcd177a50045e44031886600b40478061010a00cc13880e12a0200c45e68bbd0fbe2eac5e28bc103e22f22018c061085610cc04780612a0200b471a936904e20014349868b0d361a6415f80db01be1f3c5358a1f259600c401c40a7805a10cc0c88100810b003c0634061811e00b421280a700c20be409f86e9000a1dc40948d1e80c3021409d84250866023c070802d179a4aa45de87df00c200cc5788bc117920d045e2835114da07c45c881ad17550216016813b179a029c2129691011e03842198005060a0bd409f8085177a0afc00794011a3e4a12042c6990d2657d4002924102161ea474581ed107a021470f413b884a5a4404780e10d3247f404784252d22029c09d819905ea04fc0168433000a0afc007805b029a347c76c953107e104ee05384252d22023c0708699005a0bb417c82f7027e212c2b180050d260afc06d929914c1029e04780a71e420bb480140a78d261a6409d85b507ea1094b48808f0286029c0b781610352097c22d416f977a00b45e6808f01c210cc182940100ee2992053cbbd0d26023c070802d0866063c1b58c6b014e4f5c18295b71689050e21296910d161a6c04782f902c2036c0a185770f9d058604780e10d321a4c33b810b0f5236fc50489e082771a4c3d1813a824b00143498124827704ec536412584e24d1412840c7800a3d2c071408f884a00b418e8433000a1a4c04787e900ca1b54069812501ce0a04128868b085601ac0634125805a034c21982710501039e3f480050d2644bc1018fc10ee21182063c0db00ba29a49a2408f805a0c740474097801e039a047ca6d00c3001400789b4805b1a64016800302de00b418d80610d32023c138868b084a1fb4219842b2d2205541f786a3197649841e2849f0a7a1dec9294061811e09c4016868b0fda001434982bf00c2529434f8b75012d018634c802d0636154c47b8693171657d4219842500d60584007808f04e208cc15680610cee130473882ab1062180c0bd862d120a21c2047c08f001e000c40a408f805a0c6c04740b38866031a047c6991f82094c01682ad00c21094002800308563264b4894e31d16) (q (ReplayFast.packedGroup 6 0xf1406980a311ee0e341048001018b22ec45e88ad11ce3784b398bfb0846300a051cbfd01a6134c10480010146031464a939f17f6189c1168b97004e01ac39796d919a50316b69843d0446300c57b8a31161a0322051c0d32da6134c2eb80dd1806028c06281d30d5e1e2c56b40dd81a623dc1c68209000259cc47188ad1bc22fec1168bf90782009e0698073172e037401340c9863600c2013cbf90412034c0018c0900021f842a88bff096608d4b3c84fb11ce238c5fd819d0192230c4698bad004e0e346ff8e7111f903761048003181200040e38551003a23dcb69838d087a4e541cb8bfb18022ff428c89cd12060fb45d6809d081214c427a84f315ee0d24a328be480bf037447b80d2804f49f402f83dd004e300206ec0eb17f208242a8870f097e021c7d296731cca238c5d688d301ba49f402f83dd00c230040748bfd0a1a48bc9e88a1f17ca3b5422b86af2a0503a6074905081d72fe4104855100d623dc0698fa5007212fc7328bad00be0184600849f01d314345fe40e798f659ca04bca210021021e3878096806f00dc8a7808723f1039600384d90dd1038e16b81990061038616d91ad0061037e16e803081ab091c64d40d18ce603741b440cd8006031c70993fb05de33f408640c7a0060b7c01840c18de612c44e340ad82e2509a03ec2191d6100c601896410062001c53640658a1636d2028d311022a5daa018cbc300e62e440568bab179203045e684bb00622ef403e801d12860c140328345197609f403583d500a2156404e8a20818300c400186751c9d00c60188af080fb006c5e4850d015a00c403e8b1d165e3c6c1a0407d936e04744624031806205d4536403180fa0d145e480010a3602f425d8ce100621774363966a817b176432b8eb280632f240e180010a364c14066899709761c3c474891324ba238c46988ad00e60354b35803101a203043188901112a49d405e81c30822378496d942f0e5a4a34063851481af0f744a240c181820002068cbc900021f8432a80d10cf9035628d86c10e364e7c7598655257903463038411017903365e484bb177a27c45e440c78c0a1d743b092bc8183108407940bd88422f0205dc4bf09fd024e009899e811b000c5a9404d8e2e013440140078a6a02349f8842d2c8257b4046864f12a6024c12880c10fd60334649820707d6159c9f8842d046659043bf801104a6343c19a8dbf01ca1ea45088901121649cc41f800723fa1102049cbd104921022029c2190021012602982c507aa01240ac80928093014c1d7804881271d5416f8bcc80a702f404983af017602042b583d7212a4c64449883f0096014c8fa4093809602041d780bb2632224c41f839c810301ac049808120d5024e05d804b0ad6453c04e80930daa00fc1d785a5023502f6035808081770f5420b40b3800607d2050c0c3003501ce119801a802b28ec2018015063605acb2080170021005626c81550fde13640e980db014201cc00a8c1905ca2f9c00491d713ae035c1638bce802b30640e98a3b09b21fbc1c882ad025e0284039815502a60b940988be703f200241c5875513ae0c2415480150c0601b49e08e87186102c6257963c814313643c58135014102b6129801081434ea4265409b97ae2f042278be8810b000c05e842d078a021460480bd161210b404d800102220d445d489b90fc200cc2ad9253024e05b411e9465176d026e0018c44810b02f4216803300021f543bf80a112d62c0c1058af7013602143138aed24a61e340b6823d039e5194577408580021dfc46b9253010a2802050c0bd085a00cc000870f01420d5410480a7015310845fd40a7a8ba23a4489925d0a3a1f5432c80cb27e6325478192db2906027c9cc40a1885a57ba04dc35524f502666018c3528f205ca04bc46b0001023e06d8d1a800b00140544085800a026203bc0050365018e002806280e3001405d406f800a03e2000c0050001019e00280f480c30014056405f800a0e2202ec00505a1016e00283f2808f00143824041800a192201cc00510b500d60028d3c806300149f0402d800a283a014c005166500860028258803700145894019800a09ea008c005158d003e12d862125f5001621780048017034c1d08216800b1a6401a801b005a002c002806b0052003cb168010801f0014007806b0016142c01a843304e200cc00c802d0866577cb0f833d0aae1094474925d01d64b6c5d7401980360014014806b0016004600d83f500b900160058035003600b4219801104e2055426e8a41026a038c214800525fa10aa002c271006a006c01680050d2610dc7b88fbb02be1bdc71984f8802300c400d8fc1001600d401680e900221a6c2158205225e09747b540119f8200d4005850b01d20834219802d2bbe006c0089557197600ccaf3802d01a6056c1c988e3175a4bc475385808023006c0168cbb0042039c215400b8022002c01a802d086613e435e961f012e406428d80190dee127a00cc01b085500460058035005a10cc035800f002209c401986bd2bbe587c80c833d0a36155c06988e9084a1f7492e8fcb175e03aa008c01b0052002c01a802d2c59002e00d805b0036002c0aa84ab002200142a440118866549a005c01b086600b415c8035046609c4005868b0d36109400d80050d26102421592ab040a080c09e912f0af6161400880190272) (ReplayFast.packedGroup 6 0xd54095403d926e00f4832405180ba2cf4003800905be1afc518804f004e034c006809f004a0b9c4a58196809f074c16f87ef09b20e4437082e5025e0144b8e804f0a4a152a01ec4170abe00f202ec01b0042017406d82ad002201bc053800d20c9017600e804480130f5c004405786360b8a004c6d31f4a069c02b80090041015e4318057045e0da43db87bf00ba0b7a053ce71009d028e0088a210035027e008800d0169026ea329252809b094c0264091800e009c0b9820b030e32b41a6833b067a00c422781d880cb07242a8801d0dea0c2c7a780650725021e1a7802680ff0074003807e80fb034c01380592b6e50b4364809880ab446c6ee401f973200360698087001a5904013801f000201f4105881b00a901f6006801f0002021c0138355000e044440d84231849007e000800d00fa0c1400f8027161e12f4b208007004901f60358027010e003449f801f00fa39dc58784b70846307203ec00d0022006c0139641000e0c2c929802700b200c42f2857e80ab108c57d401fac82001c17d400d804e006c008800d0066034c043800100aa007c186803100fa1ebc38a95c9012101f601380870066000400f830d006201f4048d7050bca579a03ec4bf2145007e00f838280ab009c00680d300fa0244018805900a9024603e8001004e006c008800d01a602449298f1b19fa026c1aa878901762c0a04dc027188a2f8ca00409180fa006c008800d0bca494a03ec6bf0002009c00d8011001a00cc069801d00fa0c2c38e87a318d6142c049938522ee238c3d6865911a6024404f8af28123007400d8027061a31ac049830b00220cec04d809f01f6024405683dd12522f6a04fc01d18d60c143d181b724ad024e013830d00620c14b8295612bcd01f61d78e4b2bbe01f202ac0010062139c30a86c504ea2c22027c055018d00360698087075e3e9400d804f02ea00740e5814923ea030c9cb909300964534785800d23ca0ab495d91a880fb000444080d2809f006c182827d004e01640188093060a59040d0807d009e017a049c02700b200c418280b700f9024610c8a8680fb0c140398a3d197658b2030c0d913c9017e0e58cbb04fa036c24c8d0300ab5914071404f8ab2011669980968073006cb548010801328ec2018008804f009c601842d0071009e013850b003601545248af6804f006c0228af7136e30240228af70002082496f88e311a6239c461801b0072009c0278c01018602e45fe8e9101822ffa027c045020a2bda022c0010412154400e81c70072009c3ed8175008a494c1a0804f18021dbc210852f17f650743d180cb0cb210c478186db07ba0e34ab28506809f01145f2800104124b7c47188d327a254a41a488e91226006c1198039004e1f6c4d080bd08422ff45fd96990886520c1ef840e808b000410480270036011405e8e1318024b7c47489130466268402787ad0eba1d843b281eb081e5d6a027c0010412009c02280bd1c2630044d092df11d2244c92e81c700720ebc3ed84ed101e10845fd80cb0cb23c0c137942f25b60f841ef804f0bba027c1cc94b680ab146c5fe4045841a006c0138209000208645d6953301cd00e6013870f041200045fc8039008a30240038c03097e59ac02a8031004e1b245fe40558002009c387803917f201146048007180612fc1048073172e071c02a86152cd60c1435f827d1a0632ea02acaf700aa2ffc00080270e1e00e45fc80451812001c60184bf041239945d68073172e546447188d3003a3e94010805f074610545fe85110a3611c423b87a325f614bcad58c0117ca54a4236966a80ab0004013870f00722fe40228c09000e300c25f82091cca2eb4a8c88e7124e230c0e3801d090e2afc2c583050d7e1e8c0308c6b071a37fc92b88fc808b00045fc80270e1e00e402a807d0c4601145ff964115ee2ff43ed86c30a3e527c492892b123a244ca40878e80fb01540228bff000202443138b97004e1c3c01c8bf90fb6590457b8bfd0d86147ca4f892d1256231c43d891301820d24b2a8c0117ca2eb4294807c808b000402a820917f2009c2118bfb008a13340e98135094e461435387030a522b5a048c00117f2009c38780391f4a1f6c2118bfb0cb219e44888917118622cc1078bff0122133491a4091804e2fe425e8bfc80ab300c00080270e1e00e45fc84bf0412406cb35402781a6024c5fc80031812028c0488bff096601cc5cb802700d6029c57b8bfd194e3004ad689a10412000478d80551759029e0a48cba8127028c0488bff01a6082400084db010a0c1418c831b17a600c40498af70cea2f94142886d11d659cc2568bfc812702a40488bff01a6136c042831917a604b41b680a30aa200740008209038e1f8406580a718121f9c0498c0117fa12b493f40a3980610b40488bff01a6300c1c88bd3000e088c2118bf9041200045fd80b10049024606988f709a65b4c0518c0303a60e445d9831b00624b5c2168bf90f16024477c842327d25c7c73140a381a623dc1c684d3026a082400085510fc2071c051839f17f6032c32c93951e0601acb7580030789028e0518bf909722ff2051c0d311ee0e341048001018a034cb69843d09a6028c1118c0315ee001c0e98c0917660c6c0188b0d17f9028e06988f7071a134c09a820900021544b3988e3115a37845fd822d004e000c0358c092dd6))) (q (ReplayFast.packedGroup 6 0x9c00482ad0e7256dc0464015800e003404380148067007c00282ad060a00e4019800319d100ce00d802700660004156803d261612ac0a280472b4a04da01ec2ad002233a4a13811e8073001400f82ad000e33a2015c009008e45ba00fc02b003e0f5400d80c3051d00ae0048005055a007c1ea806b060a006c0138011028e067c03d802b013a119c01c8e951c92000420183f9085a32441ec84791286180201cc027051a0c02015c01b002200141288219062d007e01580a1003d00ae0048005055a007c015803d103e113401c8efd03960ebc1e3803f0b6e326c240403f80120154657403d936e006a01cc01109c209940fd80ec8057007c0a8828f003f007c25584d109ae136c03e800480530ab4044401f803e00141568029279e4c2c01080b28053009c00f8005055a0c1418e8419279e4c2c0198035110623ac0108337069a040c0148ccf168a09fc2228b408043006c008821906661efc01c401f800a0ab400f84e105da285c00f8005055a1384176801104be009c79086e926ee0c0200fc01f06321bdc1ed401f81460fa400282ad075a009c985832d0601001600f814d00620c6c002810700620c6c002801f060a008435f84ab004e034cb2084d100790086018831b01560016002801f00620c1418a800d01a60084008801b095600ac04e824929ea057428583c500ca57343b884968057094410c8064800b007c018830500220c5418d800d000a12ac01f80d304a6009c25584d109ae00cc01a806510fe56dc18f88c310d230d40848bdc803f00240188305003e0c6c00d8073002200340a3814100a245c4aec802b020e00fe7ed800724c100ae00490bd04a601ec03c8177005603f4b06803f0242458c8b683f50a9a457c1308e2680a300c400f831b001a00440138001003601ac1828051008a041c0cb81c5116e220c40c92db181601bcaf640518062007c0a08147063600440138001003601ac182807b00f205dc0158051013a09240b480c324a6324404840518062007c0a081470022006c0bb807b00f200ac18d8251051e087410c826115ce15340789253000e1b8c1c781b8809b0134008401f80361cbc018831b26160044006848f003e0924018801126164f3c18a805107b61bdc20195cd04d90146124801107b61bdc13687bf0135007e01880110636034c18a802704a2086400f80652bce12ec0524009801205ac036403dab6e0262004c01b00120ebc02e403789b60212004c00901c6014401b823304920c14000831b062a00340138011032e22dc4418819007a09dc068403780a2030c0b1803680a30144036c00901c5014612880510022086408395ec80bb08ccadd4051801a0c6c006825100220864131821d0062000c1238017170630ca01ec001004e065c60581b5019d003e36d8477001d007e00392528013007c00481150079007e0398009022a004400f83150636053c013801b001a351c02882191a5e2282028d4cf0a4e029200fc009022a0b7a005c01d255a0d4c929400980e6006c00f800b00120144397805d02c60c7202ec051003e002c18c803d00121cbc008930b0dd2509c1a04051803e00c40058051063a4b5c27080030e8a0354083802480a3002c255801f00620c1418c800d007a03947ed84d100f9007e00d801f0022009c00582d5060a0024000831506361cbc00680510a4e30340c38afd07b60e3497a8e2d18360cec0378bea803f002c0b595f5055a079c41a8841003d01460898c651e36533a00fc2d500120c6c07b800d003e008600384d724c1007e00880270636003400f82d5001212ac0b5830504a63f6c2db80511cd2100c04b401f800212ac1828c0d030e135c4378c2a8017006c00f800902aa002c25582df0022009c004934d1976008402e848f09ae134426d80d300ca0a6ca328f1b284e15e4291830b0afd019601380fb24a60194af3405d8956303426b84db017d00860048cbb0022290404186b1075e003400184d3009e1b8492981b1043200841288d0f06d1002e14a84ab05be1ac41568011004e002400080831f024d3465d8625107621cc02e806d2bda16dc26884db01a6494c4c3847700e20c3ca0e928901264ab40058af52ce607f412f833b11c6003c5f68bef11a6035a038c98708a20fd4288835280db0b841d7800d0ab21c3c269831108950176052802680a343246908717208d002600483af00e656ea01ec24700610026004801a803f00c416083be80130024018806b003e0274160803d001a065c0008c91004d00f66998249002253d4038401f803e002403f82510022041c10c8340803f002400f823300620b0401e401f803e00de119800d2b75007e0a680090062136400f8043049234cc0458489018e038c00197031a36531c08786750199007e0d3801f001201fc022401f846627ac004807f2bea491c41e889109b205340188559003e0efc269800900265c0c76d823313d601fcafa9247106e1fdc387814d00620ac4163808f006e328c868403d882e255a01bc5f32351007e004803101c20b0401b821f23ce414a004c2ad003e002418d8107004e034c000830500d6003457c8197094a4074441881925b6302c6488423030658ca004c009055a007e1d79064801301cc0048051003d002602e81d32c8201440038009055a1c3c26c8015147601b4039812f080657d4576803d13d6) (q (ReplayFast.packedGroup 5 0x2c65d8003001e134c006805324a5003e005800502a9003601e802b022a0042005c00700020024026800501b601147388012800f00040059641000e00345b48008801700047d28009000a003c255800a80270154063400f801a00047d28009000a09f401c8027001e0d340204011823200ca005c015008e003a004c0050002031c00580130012014c0318e710062494a004c005018e038c358800b002e008c004801d0002094400880db008a010c01d40118022002c2698001007a001406380270026045465d802b1a990046002800b001200740008f2502aa0b9406d80450042029a005c001001a001406381150012009c024800f0096304c02384ab128609f40c080408013001400080072c82009c0638115009e00340088c19001e0d54020400582d600140008fa5022a0ee4001814f001200ba000c00b07ae0004005826b018d000600583d70016053c0058069003206ec3a680010013002401440198002002c1e991ab026633249e7930b00d23c8442880192356008401f81b880030004028800a8003002c6a3800b00d200240168c67004e0c1400f93cf2616037c0008037037a074c01a888311d60094010847b06c236a43d1850b25bd00960308024806f05e40108d728017002c6338005006d002e633800a80ab01d40cc403180be00c2027c04f0061014602b8030809b0ab403f4049813e00c201fc2ad020500661568018801300241b94011802202d4018403d9a1e004201dca2f002100e6156927880670024a2f402f8da600c2015c0090f51007e18a8030802f1b84018400f80124532005c0090022001400783d5002e00540188a41004e32ec9a680e3018e16dc0199427130e002c02d81a508a24cbc052400b801e0f54002934d0022005c65d80150066509c01884d7095607bc510806701a6002c032400f800a09f400b8011002a00c4792801f009200bc12480330bda002400f8777002e0054018800504fa0044019802f0492038c024807907960fe4a98800f08ba01dc0154033802a00c40139253281e40641aa8be2805f002400a803101c607bc510821b0986138c089802b9c921af200fc00502a9005e004801104a600140408233075e453c00b824929c244940ed83f92289005e0048005229a0044040803b075e28848359119005e013200ac059004d00160048005055a007c00a814d0056003400889d7029208bc00180168057007c0838033000600cc00380150022006c00f8147029a00141568305063a00ac04a804500721ac40578b791c6900e60d6811e8067007c5b48004802b00540a4801f000a009c00d834f136e306200ac01f000a0c140198015001a) (ReplayFast.packedGroup 0 0x1b001600240038005000232ec00192608013001c00480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37746 : (runProg 6 (evenMask 217) (s37746,get4 s37746 0) p37746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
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
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h34 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s37746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z6749 u82 82),(R u1 Z3 1)⟩,⟨Z963,Z4404,Z7787,Z963⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z5263 u20 20) u84 84) u96 96),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2699 u84 84),(R Z6031 u74 74),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z194,Z3617,Z6937,Z194⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R Z4751 u20 20) u84 84),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2155,Z5376,Z2155,Z2155⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6160 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z3810,(R Z7162 u74 74),(R u1 Z411 1)⟩,⟨Z1392,(R (R Z5068 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2342,Z5580,Z2342,Z2342⟩,⟨(R u127 Z3051 127),Z6302,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4168,Z7328,(R u30 Z690 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5181,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z5824,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3185,Z6622,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z6813,(R u65 Z28 65)⟩,⟨Z1058,Z4482,Z7835,Z1058⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5289 u20 20) u84 84),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2750,Z6071,Z2750,Z2750⟩⟩,⟨⟨Z261,Z3661,Z7024,Z261⟩,⟨Z1280,(R (R Z4780 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2236,Z5414,Z2236,Z2236⟩,⟨(R u49 Z2921 49),(R Z6200 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z484,Z3854,(R Z7186 u82 82),Z484⟩,⟨(R u30 Z1452 30),Z5092,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R Z2369 u38 38),Z5668,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3091,Z6430,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4209 u20 20) u84 84) u96 96),Z7486,(R u15 Z741 15)⟩,⟨Z1799,(R (R Z5203 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2545 49),Z5855,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3227 u94 94),Z6671,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3498,Z6855,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u30 Z1093 30),Z4568,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2086,(R (R Z5307 u20 20) u84 84),Z2086,Z2086⟩,⟨Z2792,Z6099,Z2792,Z2792⟩⟩,⟨⟨(R u102 Z292 102),Z3718,(R (R Z7050 u74 74) u82 82),(R u102 Z292 102)⟩,⟨(R u30 Z1299 30),(R Z4838 u96 96),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2263,(R Z5521 u96 96),Z2263,Z2263⟩,⟨Z2968,(R Z6227 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z599 76),Z3883,(R Z7226 u82 82),(R u76 Z599 76)⟩,⟨(R u30 Z1506 30),Z5132,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5734 u96 96) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3111,Z6475,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z761 15),Z4264,Z7622,(R u15 Z761 15)⟩,⟨(R u34 Z1834 34),(R (R Z5227 u20 20) u84 84),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2610 49),Z5947,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3255 127),Z6696,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R Z6898 u74 74),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R Z4668 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,(R Z5352 u96 96),Z2135,Z2135⟩,⟨(R u63 Z2826 63),(R Z6135 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3756,(R Z7113 u74 74),Z353⟩,⟨Z1341,(R Z4888 u106 106),Z1341,Z1341⟩,⟨Z2300,(R Z5544 u106 106),Z2300,Z2300⟩,⟨Z3006,Z6270,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z645 79),(R Z4024 u106 106),(R Z7271 u82 82),(R u79 Z645 79)⟩,⟨(R u30 Z1522 30),Z5151,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u104 Z2494 104),(R Z5769 u106 106),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3136 63),Z6587,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4324,Z7673,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R (R Z5245 u20 20) u84 84),Z1886,Z1886⟩,⟨Z2668,Z5996,Z2668,Z2668⟩,⟨(R u63 Z3272 63),Z6719,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R Z6758 u82 82),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),Z4422,Z7791,(R Z967 u84 84)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R (R Z5267 u20 20) u84 84) u96 96),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u49 Z2707 49),(R Z6036 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3632,Z6968,(R u1 Z213 1)⟩,⟨Z1248,(R Z4761 u106 106),Z1248,Z1248⟩,⟨Z2191,Z5396,Z2191,Z2191⟩,⟨(R u88 Z2892 88),(R Z6166 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3816,(R Z7166 u74 74),(R u1 Z426 1)⟩,⟨Z1398,(R (R Z5072 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2347,(R Z5607 u96 96),Z2347,Z2347⟩,⟨(R u127 Z3062 127),Z6330,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z712,Z4184,Z7390,Z712⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5189,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2532 113),(R Z5839 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u30 Z3195 30),Z6628,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z6820,(R u65 Z32 65)⟩,⟨Z1070,Z4492,Z7840,Z1070⟩,⟨(R u104 Z2063 104),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2774 u38 38),Z6082,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3668,Z7029,(R Z272 u38 38)⟩,⟨Z1286,Z4785,Z1286,Z1286⟩,⟨Z2241,(R Z5443 u96 96),Z2241,Z2241⟩,⟨(R u49 Z2932 49),(R Z6211 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z525 15),Z3861,(R Z7194 u82 82),(R u15 Z525 15)⟩,⟨Z1492,Z5105,Z1492,Z1492⟩,⟨(R u102 Z2376 102),(R Z5689 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3095,Z6438,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4224 u20 20) u84 84),Z7575,(R u79 Z745 79)⟩,⟨Z1814,(R (R Z5207 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5869,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3233 63),Z6676,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z6874,(R u1 Z89 1)⟩,⟨(R u88 Z1105 88),Z4584,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2105 u33 33),(R (R Z5311 u20 20) u84 84),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u102 Z2796 102),(R (R Z6104 u74 74) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3724,(R Z7062 u74 74),(R u15 Z308 15)⟩,⟨Z1303,(R (R Z4852 u96 96) u106 106),Z1303,Z1303⟩,⟨(R Z2268 u12 12),Z5526,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2981,(R Z6232 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z3906 u20 20) u84 84),(R Z7233 u82 82),(R u76 Z609 76)⟩,⟨(R u30 Z1510 30),Z5136,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5747 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3115,Z6483,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z768 15),Z4274,Z7627,(R u15 Z768 15)⟩,⟨(R u104 Z1850 104),(R (R Z5231 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2624 113),(R Z5959 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3259 127),Z6703,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R Z6904 u82 82),Z139⟩,⟨Z1168,Z4684,Z1168,Z1168⟩,⟨(R u34 Z2141 34),Z5358,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z2841 127),(R Z6140 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3761,(R Z7117 u74 74),(R (R Z377 u24 24) u40 40)⟩,⟨Z1364,Z4899,Z1364,Z1364⟩,⟨Z2317,Z5550,Z2317,Z2317⟩,⟨(R Z3014 u106 106),Z6276,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z656 79),Z4048,(R Z7281 u82 82),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5156,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2503,Z5774,Z2503,Z2503⟩,⟨(R u63 Z3140 63),Z6595,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z887 u20 20),Z4348,Z7678,(R Z887 u20 20)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z5250 u20 20) u84 84),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2678,Z6008,Z2678,Z2678⟩,⟨(R u127 Z3292 127),Z6728,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R Z6763 u82 82),(R u65 Z19 65)⟩,⟨Z1044,(R Z4444 u106 106),Z7796,Z1044⟩,⟨(R Z2001 u40 40),(R (R Z5272 u20 20) u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2727 113),Z6043,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,Z6978,(R u65 Z227 65)⟩,⟨Z1259,(R (R Z4770 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2217,(R Z5401 u106 106),Z2217,Z2217⟩,⟨(R u88 Z2900 88),(R Z6174 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3828,(R Z7171 u74 74),(R u65 Z450 65)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5078,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2352,Z5652,Z2352,Z2352⟩,⟨Z3073,Z6342,Z3073,Z3073⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4192 u20 20) u84 84),Z7432,(R Z721 u94 94)⟩,⟨Z1782,(R (R Z5194 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u113 Z2536 113),(R Z5845 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3208,Z6659,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z6825,(R u1 Z37 1)⟩,⟨Z1075,Z4500,Z7844,Z1075⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2778 u38 38),Z6087,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3684,Z7035,(R u102 Z282 102)⟩,⟨Z1290,Z4813,Z1290,Z1290⟩,⟨Z2245,Z5471,Z2245,Z2245⟩,⟨(R u113 Z2947 113),(R Z6216 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3866,(R Z7199 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1496 u94 94),Z5111,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u102 Z2383 102),Z5706,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3100,Z6446,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4240 u20 20) u84 84),Z7601,(R u79 Z749 79)⟩,⟨(R u34 Z1820 34),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2569 113),Z5879,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3247 63),Z6686,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,Z6878,(R u1 Z101 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4632,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2121,Z5328,Z2121,Z2121⟩,⟨Z2801,(R Z6110 u74 74),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z331 79),Z3732,(R Z7098 u74 74),(R u79 Z331 79)⟩,⟨(R u30 Z1307 30),(R Z4858 u96 96),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u76 Z2277 76),Z5531,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z2989,Z6244,Z2989,Z2989⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z3958,(R Z7237 u82 82),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u30 Z1514 30),(R Z5142 u96 96),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2454,(R Z5751 u96 96),Z2454,Z2454⟩,⟨Z3119,Z6491,Z3119,Z3119⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4290,Z7652,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1854,(R (R Z5235 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u113 Z2635 113),(R Z5964 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3264,Z6707,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3583,(R Z6911 u82 82),(R Z164 u20 20)⟩,⟨(R u88 Z1212 88),Z4700,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2146,(R Z5365 u96 96),Z2146,Z2146⟩,⟨(R u127 Z2850 127),(R Z6150 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3765,(R Z7144 u74 74),(R u88 Z391 88)⟩,⟨Z1371,(R (R Z5059 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2326,(R Z5567 u106 106),Z2326,Z2326⟩,⟨Z3018,Z6282,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z660 79),Z4128,(R Z7285 u82 82),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5168,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),Z5782,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3154 127),Z6600,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z934,Z4368,Z7682,Z934⟩,⟨(R u102 Z1906 102),(R (R Z5254 u20 20) u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2685,Z6018,Z2685,Z2685⟩,⟨(R Z3316 u96 96),(R Z6736 u74 74),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,Z6790,(R u65 Z24 65)⟩,⟨Z1051,Z4460,Z7816,Z1051⟩,⟨(R u104 Z2007 104),(R (R Z5276 u20 20) u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2739 113),Z6055,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3645,Z7006,(R u65 Z239 65)⟩,⟨Z1265,(R (R Z4774 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2224,Z5406,Z2224,Z2224⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6186 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z480 u12 12),Z3832,(R Z7176 u82 82),(R Z480 u12 12)⟩,⟨(R u76 Z1430 76),Z5086,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2360,(R Z5659 u96 96),Z2360,Z2360⟩,⟨Z3085,Z6414,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4200 u20 20) u84 84),Z7479,(R u15 Z728 15)⟩,⟨(R Z1788 u33 33),(R (R Z5198 u20 20) u84 84),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2541,(R Z5849 u106 106),Z2541,Z2541⟩,⟨Z3220,Z6664,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z6851,(R u1 Z41 1)⟩,⟨Z1083,(R Z4536 u96 96),Z7848,Z1083⟩,⟨(R u104 Z2076 104),(R (R Z5301 u20 20) u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u102 Z2787 102),Z6092,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3703,(R (R Z7044 u74 74) u82 82),(R u102 Z288 102)⟩,⟨(R u30 Z1295 30),Z4820,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2253,Z5515,Z2253,Z2253⟩,⟨(R u113 Z2956 113),(R Z6222 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3875,(R Z7221 u82 82),(R u79 Z551 79)⟩,⟨(R u30 Z1502 30),(R Z5116 u96 96),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2390,(R Z5713 u96 96),Z2390,Z2390⟩,⟨Z3107,Z6462,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4249 u20 20) u84 84),Z7611,(R u79 Z753 79)⟩,⟨Z1827,(R (R Z5222 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u49 Z2595 49),Z5890,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3251 127),Z6691,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3542,(R (R Z6884 u74 74) u82 82),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),(R Z4652 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5333 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z2814 63),(R Z6120 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3742,(R Z7106 u74 74),(R u79 Z343 79)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4866,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u76 Z2287 76),(R Z5537 u96 96),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z2995,Z6260,Z2995,Z2995⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4000,(R Z7262 u82 82),(R u76 (R Z617 u74 74) 76)⟩,⟨(R u30 Z1518 30),(R Z5146 u96 96),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2477,Z5763,Z2477,Z2477⟩,⟨Z3123,Z6579,Z3123,Z3123⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4298,Z7658,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1864,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1864,Z1864⟩,⟨Z2652,Z5978,Z2652,Z2652⟩,⟨(R u63 Z3268 63),Z6712,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3602,(R Z6915 u82 82),(R u76 Z176 76)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z4720,(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R u34 Z2151 34),(R Z5369 u96 96),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z2880 u40 40),(R Z6155 u74 74),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3793,(R Z7158 u74 74),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1382,(R (R Z5063 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2338,Z5573,Z2338,Z2338⟩,⟨(R u63 Z3037 63),Z6290,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u30 Z683 30),Z4152,(R Z7289 u82 82),(R u30 Z683 30)⟩,⟨(R u30 Z1619 30),(R Z5175 u106 106),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5818 u106 106),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3165 127),Z6615,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z941 u20 20),Z4392,Z7687,(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z5258 u20 20) u84 84) u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2695 u84 84),Z6026,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3323,(R Z6744 u74 74),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z6751 u82 82),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),Z4408,Z7788,(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5264 u20 20) u84 84) u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2700,(R Z6032 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3618,Z6941,(R u1 Z200 1)⟩,⟨Z1235,Z4754,Z1235,Z1235⟩,⟨(R u34 Z2156 34),Z5378,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2886,(R Z6162 u74 74),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z414 1),Z3811,(R Z7163 u74 74),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5069 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2343,Z5583,Z2343,Z2343⟩,⟨(R u127 Z3056 127),Z6316,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u30 Z691 30),Z4172,Z7338,(R u30 Z691 30)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5183,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u113 Z2529 113),Z5826,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u30 Z3186 30),Z6623,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,Z6814,(R u65 Z29 65)⟩,⟨Z1063,Z4484,Z7836,Z1063⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5290 u20 20) u84 84),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2753,Z6078,Z2753,Z2753⟩⟩,⟨⟨(R Z269 u38 38),Z3663,Z7026,(R Z269 u38 38)⟩,⟨Z1282,(R (R Z4781 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2237,Z5418,Z2237,Z2237⟩,⟨(R u49 Z2926 49),(R Z6202 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3858,(R Z7189 u82 82),(R Z485 u12 12)⟩,⟨(R u30 Z1454 30),Z5102,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R Z2370 u38 38),Z5670,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3092,Z6431,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4210 u20 20) u84 84) u96 96),Z7570,(R u79 Z742 79)⟩,⟨Z1808,(R (R Z5204 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u49 Z2546 49),Z5856,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3228 u94 94),Z6672,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z6870,(R u65 Z62 65)⟩,⟨(R u30 Z1094 30),Z4572,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨Z2089,(R (R Z5308 u20 20) u84 84),Z2089,Z2089⟩,⟨(R u102 Z2793 102),Z6100,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3719,(R (R Z7051 u74 74) u82 82),(R u102 Z293 102)⟩,⟨(R u30 Z1300 30),(R Z4842 u106 106),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2264 u12 12),Z5522,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2977,(R Z6228 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z600 76),Z3885,(R Z7229 u82 82),(R u76 Z600 76)⟩,⟨(R u30 Z1507 30),Z5133,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5736 u96 96) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3112,Z6478,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z762 15),Z4266,Z7623,(R u15 Z762 15)⟩,⟨Z1838,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2621 113),Z5955,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3256 127),Z6699,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R Z6900 u74 74),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),(R Z4672 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u34 Z2138 34),Z5353,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u127 Z2834 127),(R Z6136 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3758,(R Z7114 u74 74),(R Z374 u24 24)⟩,⟨Z1343,Z4890,Z1343,Z1343⟩,⟨Z2303,Z5545,Z2303,Z2303⟩,⟨Z3009,Z6272,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z646 79),Z4028,(R Z7278 u82 82),(R u79 Z646 79)⟩,⟨(R u30 Z1525 30),Z5152,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u104 Z2495 104),(R Z5770 u106 106),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3137 63),Z6588,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4332,Z7674,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z5246 u20 20) u84 84),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2669 u20 20),Z5998,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨(R u63 Z3273 63),Z6722,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3372,(R Z6759 u82 82),(R u1 Z9 1)⟩,⟨Z969,Z4424,Z7793,Z969⟩,⟨Z1977,(R (R Z5269 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u49 Z2712 49),Z6038,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,Z6970,(R u65 Z221 65)⟩,⟨Z1254,Z4764,Z1254,Z1254⟩,⟨Z2210,(R Z5397 u106 106),Z2210,Z2210⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6168 u74 74),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3817,(R Z7167 u74 74),(R u65 Z446 65)⟩,⟨Z1401,Z5074,Z1401,Z1401⟩,⟨Z2348,Z5639,Z2348,Z2348⟩,⟨(R u127 Z3063 127),Z6334,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4188,Z7397,(R (R Z718 u74 74) u94 94)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5191,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u113 Z2533 113),(R Z5840 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u30 Z3196 30),Z6654,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z6821,(R u65 Z34 65)⟩,⟨Z1071,Z4494,Z7841,Z1071⟩,⟨(R u104 Z2064 104),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2775,Z6083,Z2775,Z2775⟩⟩,⟨⟨(R Z273 u38 38),Z3670,Z7031,(R Z273 u38 38)⟩,⟨Z1287,(R Z4788 u96 96),Z1287,Z1287⟩,⟨Z2242,Z5452,Z2242,Z2242⟩,⟨(R u113 Z2940 113),(R Z6212 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3862,(R Z7196 u82 82),(R u15 Z530 15)⟩,⟨Z1493,(R Z5108 u106 106),Z1493,Z1493⟩,⟨Z2377,(R Z5691 u106 106),Z2377,Z2377⟩,⟨Z3096,Z6439,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7576,(R u79 Z746 79)⟩,⟨Z1815,(R (R Z5208 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2550 49),Z5870,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3234 63),Z6679,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,Z6875,(R u1 Z90 1)⟩,⟨(R u88 Z1106 88),Z4588,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2107 u33 33),(R (R Z5312 u20 20) u84 84),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2797,(R Z6106 u74 74),Z2797,Z2797⟩⟩,⟨⟨(R u15 Z309 15),Z3725,(R Z7067 u74 74),(R u15 Z309 15)⟩,⟨Z1304,(R Z4853 u96 96),Z1304,Z1304⟩,⟨Z2274,Z5527,Z2274,Z2274⟩,⟨Z2984,Z6234,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z610 76),Z3926,(R Z7234 u82 82),(R u76 Z610 76)⟩,⟨(R u30 Z1511 30),Z5137,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5748 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3116,Z6486,Z3116,Z3116⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4276,Z7629,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z1851 104),(R (R Z5232 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2632 113),(R Z5960 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3260 127),Z6704,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z141,Z3577,(R Z6905 u82 82),Z141⟩,⟨Z1174,Z4688,Z1174,Z1174⟩,⟨Z2143,Z5359,Z2143,Z2143⟩,⟨(R u127 Z2846 127),(R Z6146 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3762,(R Z7140 u74 74),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,Z4900,Z1366,Z1366⟩,⟨Z2318,(R Z5559 u106 106),Z2318,Z2318⟩,⟨(R Z3015 u106 106),Z6278,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4121 u20 20) u84 84),(R Z7282 u82 82),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5165 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z5775,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3151 127),Z6596,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z888 u20 20),Z4352,Z7679,(R Z888 u20 20)⟩,⟨(R Z1897 u33 33),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2679,Z6011,Z2679,Z2679⟩,⟨(R u127 Z3293 127),Z6729,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z6767,(R u65 Z20 65)⟩,⟨Z1045,Z4448,Z7804,Z1045⟩,⟨(R Z2002 u40 40),(R (R Z5273 u20 20) u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2731 113),Z6050,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z6979,(R u65 Z232 65)⟩,⟨Z1260,(R (R Z4771 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2218,(R Z5402 u106 106),Z2218,Z2218⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6175 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3829,(R Z7172 u74 74),(R u65 Z452 65)⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5081 u106 106),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2354,(R Z5653 u96 96),Z2354,Z2354⟩,⟨Z3080,Z6344,Z3080,Z3080⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z4194 u20 20) u84 84),Z7458,(R (R Z722 u74 74) u94 94)⟩,⟨Z1783,(R (R Z5195 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2537 113),(R Z5846 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3209,Z6660,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z6826,(R u1 Z38 1)⟩,⟨Z1076,Z4504,Z7845,Z1076⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5298 u20 20) u84 84),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2779 u38 38),Z6088,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3686,Z7036,(R u102 Z283 102)⟩,⟨Z1292,Z4814,Z1292,Z1292⟩,⟨Z2247,Z5509,Z2247,Z2247⟩,⟨(R u113 Z2952 113),(R Z6218 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3868,(R Z7200 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1497 u94 94),Z5112,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2384,Z5707,Z2384,Z2384⟩,⟨Z3101,Z6448,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4242 u20 20) u84 84),Z7602,(R u79 Z750 79)⟩,⟨(R u34 Z1821 34),(R (R Z5218 u20 20) u84 84),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2572 113),(R Z5882 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),Z6687,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,Z6880,(R u1 Z103 1)⟩,⟨Z1129,Z4636,Z1129,Z1129⟩,⟨Z2122,(R Z5329 u96 96),Z2122,Z2122⟩,⟨Z2806,(R Z6112 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3733,(R Z7101 u74 74),(R u79 Z334 79)⟩,⟨Z1308,(R Z4861 u106 106),Z1308,Z1308⟩,⟨(R u76 Z2278 76),(R Z5532 u96 96),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z2990,Z6246,Z2990,Z2990⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z3980,(R Z7259 u82 82),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u30 Z1515 30),(R Z5143 u96 96),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2470,(R Z5752 u96 96),Z2470,Z2470⟩,⟨Z3120,Z6492,Z3120,Z3120⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4292,Z7655,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z1861 104),(R (R (R Z5236 u20 20) u84 84) u96 96),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2636 113),Z5966,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3265 63),Z6708,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3585,(R Z6912 u82 82),(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1218 88),Z4708,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u34 Z2147 34),(R (R Z5366 u96 96) u106 106),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z2852 127),(R Z6151 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3769,(R Z7147 u74 74),(R u104 Z392 104)⟩,⟨Z1375,(R (R Z5060 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2327,(R Z5568 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3024 63),Z6283,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z669,Z4136,(R Z7286 u82 82),Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5172 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z5784,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3162 127),Z6607,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z935,Z4372,Z7684,Z935⟩,⟨Z1923,(R (R Z5255 u20 20) u84 84),Z1923,Z1923⟩,⟨Z2687,Z6019,Z2687,Z2687⟩,⟨Z3317,(R Z6739 u74 74),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,Z6791,(R u65 Z25 65)⟩,⟨Z1052,Z4468,Z7817,Z1052⟩,⟨(R u104 Z2009 104),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2743 113),Z6067,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3647,Z7007,Z244⟩,⟨Z1267,(R (R (R Z4777 u20 20) u84 84) u106 106),Z1267,Z1267⟩,⟨Z2229,Z5408,Z2229,Z2229⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6188 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z481 u12 12),Z3845,(R Z7179 u82 82),(R Z481 u12 12)⟩,⟨(R u76 Z1436 76),Z5087,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2361,(R Z5660 u96 96),Z2361,Z2361⟩,⟨Z3086,Z6416,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4204 u20 20) u84 84),Z7481,(R u15 Z731 15)⟩,⟨(R Z1789 u33 33),(R (R Z5200 u20 20) u84 84),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2542 49),(R Z5850 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3224,Z6666,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3493,Z6852,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u30 Z1084 30),(R Z4540 u96 96),Z7849,(R u30 Z1084 30)⟩,⟨(R u104 Z2081 104),(R (R Z5303 u20 20) u84 84),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2788,Z6094,Z2788,Z2788⟩⟩,⟨⟨(R u102 Z289 102),Z3707,(R (R Z7047 u74 74) u82 82),(R u102 Z289 102)⟩,⟨Z1296,(R Z4827 u96 96),Z1296,Z1296⟩,⟨Z2254,Z5517,Z2254,Z2254⟩,⟨(R u113 Z2958 113),(R Z6223 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3880,(R Z7222 u82 82),(R u79 Z555 79)⟩,⟨(R u30 Z1503 30),(R Z5127 u96 96),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u102 Z2394 102),(R Z5715 u96 96),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3108,Z6463,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4250 u20 20) u84 84),Z7618,(R u79 Z757 79)⟩,⟨Z1828,(R (R Z5223 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u49 Z2596 49),Z5891,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3252 127),Z6692,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3543,(R Z6889 u74 74),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R Z4656 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z5336,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z2815 63),(R Z6122 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3745,(R Z7109 u74 74),(R u79 Z344 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z4883 u106 106),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u76 Z2288 76),(R Z5538 u96 96),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z2998,Z6262,Z2998,Z2998⟩⟩,⟨⟨Z618,Z4004,(R Z7263 u82 82),Z618⟩,⟨(R u30 Z1519 30),(R Z5147 u96 96),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2478 u40 40),Z5764,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4300,Z7659,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1868 u98 98),(R (R Z5242 u20 20) u84 84),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2655,Z5983,Z2655,Z2655⟩,⟨(R u63 Z3269 63),(R Z6713 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3613,(R Z6916 u82 82),(R u76 Z182 76)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4724,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2152,(R Z5371 u96 96),Z2152,Z2152⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6156 u74 74),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3794,(R Z7159 u74 74),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1388,(R (R Z5065 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2339,Z5574,Z2339,Z2339⟩,⟨(R u127 Z3045 127),Z6291,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z686,Z4160,(R Z7290 u82 82),Z686⟩,⟨(R Z1631 u24 24),(R Z5176 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),(R Z5819 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3166 127),Z6618,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z960,(R Z4393 u106 106),Z7782,Z960⟩,⟨(R u102 Z1958 102),(R (R (R Z5260 u20 20) u84 84) u96 96),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2696 u84 84),Z6027,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3324,(R Z6745 u74 74),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z6752 u82 82),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),Z4412,Z7789,(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z5265 u20 20) u84 84) u96 96),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2705 49),(R Z6034 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3619,Z6944,(R u1 Z201 1)⟩,⟨Z1236,Z4756,Z1236,Z1236⟩,⟨Z2159,Z5380,Z2159,Z2159⟩,⟨(R u88 Z2889 88),(R Z6163 u74 74),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3813,(R Z7164 u74 74),(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5070 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2344,(R Z5604 u96 96),Z2344,Z2344⟩,⟨(R u127 Z3057 127),Z6318,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z693,Z4176,Z7367,Z693⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z5186,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u113 Z2530 113),Z5828,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u30 Z3192 30),Z6626,(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,Z6815,(R u65 Z30 65)⟩,⟨Z1064,(R Z4488 u106 106),Z7837,Z1064⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5291 u20 20) u84 84),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2757,Z6079,Z2757,Z2757⟩⟩,⟨⟨(R Z270 u38 38),Z3665,Z7027,(R Z270 u38 38)⟩,⟨Z1283,(R (R Z4782 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2238,(R Z5420 u96 96),Z2238,Z2238⟩,⟨(R u49 Z2927 49),(R Z6203 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z512,Z3859,(R Z7190 u82 82),Z512⟩,⟨Z1490,Z5103,Z1490,Z1490⟩,⟨(R Z2372 u38 38),Z5671,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3093,Z6432,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4212 u20 20) u84 84) u96 96),Z7573,(R u79 Z743 79)⟩,⟨Z1812,(R (R Z5205 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5863,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R Z3229 u94 94),Z6674,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3501,Z6871,(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1095,Z4576,Z1095,Z1095⟩,⟨Z2102,(R (R Z5309 u20 20) u84 84),Z2102,Z2102⟩,⟨Z2794,(R (R Z6102 u74 74) u82 82),Z2794,Z2794⟩⟩,⟨⟨Z294,Z3721,(R (R Z7052 u74 74) u82 82),Z294⟩,⟨(R u30 Z1301 30),Z4844,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R Z2265 u12 12),Z5524,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2978,(R Z6230 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z601 76),Z3886,(R Z7230 u82 82),(R u76 Z601 76)⟩,⟨(R u30 Z1508 30),Z5134,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5737 u96 96) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3113,Z6479,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z766 15),Z4268,Z7624,(R u15 Z766 15)⟩,⟨(R Z1843 u40 40),(R (R Z5229 u20 20) u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2622 113),Z5956,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3257 127),Z6700,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3560,(R Z6901 u82 82),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),Z4676,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2139,Z5355,Z2139,Z2139⟩,⟨(R u127 Z2837 127),(R Z6138 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3759,(R Z7115 u74 74),(R Z375 u40 40)⟩,⟨Z1355,Z4894,Z1355,Z1355⟩,⟨Z2312,Z5546,Z2312,Z2312⟩,⟨(R Z3012 u106 106),Z6274,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z647 79),Z4032,(R Z7279 u82 82),(R u79 Z647 79)⟩,⟨(R u30 Z1526 30),Z5153,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u104 Z2497 104),(R Z5772 u106 106),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3138 63),Z6590,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z885 u20 20),Z4340,Z7675,(R Z885 u20 20)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R (R Z5247 u20 20) u84 84) u96 96),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2670 u20 20),Z5999,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨(R u63 Z3274 63),Z6726,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R Z6761 u82 82),(R u1 Z12 1)⟩,⟨Z1023,Z4432,Z7794,Z1023⟩,⟨Z1989,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1989,Z1989⟩,⟨(R u49 Z2717 49),Z6040,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3635,Z6973,(R u65 Z225 65)⟩,⟨Z1256,Z4767,Z1256,Z1256⟩,⟨Z2212,(R Z5398 u106 106),Z2212,Z2212⟩,⟨(R u104 Z2897 104),(R Z6170 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7169 u74 74),(R u65 Z447 65)⟩,⟨Z1407,Z5076,Z1407,Z1407⟩,⟨Z2349,Z5648,Z2349,Z2349⟩,⟨Z3068,Z6335,Z3068,Z3068⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4189 u20 20) u84 84),Z7418,(R Z719 u74 74)⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z5842 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u30 Z3197 30),Z6655,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z6823,Z35⟩,⟨Z1072,Z4496,Z7842,Z1072⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2776 u38 38),Z6084,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z275,Z3680,Z7033,Z275⟩,⟨Z1288,Z4789,Z1288,Z1288⟩,⟨Z2243,Z5453,Z2243,Z2243⟩,⟨(R u113 Z2943 113),(R Z6214 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3863,(R Z7197 u82 82),(R u15 Z531 15)⟩,⟨(R Z1494 u94 94),Z5109,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2378,(R Z5692 u106 106),Z2378,Z2378⟩,⟨Z3097,Z6440,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4232 u20 20) u84 84),Z7577,(R u79 Z747 79)⟩,⟨Z1817,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1817,Z1817⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5871,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u63 Z3238 63),Z6682,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z6876,(R u1 Z91 1)⟩,⟨Z1112,(R Z4624 u106 106),Z1112,Z1112⟩,⟨(R Z2108 u33 33),(R Z5316 u96 96),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u102 Z2798 102),(R Z6107 u74 74),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3726,(R Z7070 u74 74),(R u15 Z320 15)⟩,⟨(R u30 Z1305 30),(R Z4855 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2275 76),Z5528,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2986,Z6236,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z611 76),(R Z3946 u106 106),(R Z7235 u82 82),(R u76 Z611 76)⟩,⟨(R u30 Z1512 30),(R Z5138 u96 96),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5749 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3117,Z6487,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z786 79),Z4282,Z7631,(R u79 Z786 79)⟩,⟨Z1852,(R (R Z5233 u20 20) u84 84),Z1852,Z1852⟩,⟨(R u113 Z2633 113),(R Z5962 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3261 127),Z6705,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3578,(R Z6908 u82 82),(R (R Z162 u12 12) u20 20)⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨(R u34 Z2144 34),Z5362,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z2847 127),(R Z6147 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3763,(R Z7141 u74 74),(R (R Z379 u24 24) u40 40)⟩,⟨Z1369,(R (R Z5057 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2319,Z5560,Z2319,Z2319⟩,⟨(R Z3016 u106 106),Z6279,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4122 u20 20) u84 84),(R Z7283 u82 82),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5166,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z5779,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3152 127),Z6598,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z889,Z4356,Z7680,Z889⟩,⟨(R u102 Z1899 102),(R (R Z5252 u20 20) u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2681,Z6015,Z2681,Z2681⟩,⟨(R u127 Z3295 127),(R (R Z6731 u74 74) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,Z6781,(R u65 Z21 65)⟩,⟨Z1046,Z4452,Z7812,Z1046⟩,⟨(R u104 Z2004 104),(R (R Z5274 u20 20) u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2733 113),Z6052,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,Z6980,(R u65 Z237 65)⟩,⟨Z1262,(R (R Z4772 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2219,Z5403,Z2219,Z2219⟩,⟨(R u104 Z2902 104),(R Z6182 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z455 u74 74),Z3830,(R Z7173 u82 82),(R Z455 u74 74)⟩,⟨(R u76 Z1423 76),Z5083,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2355,(R (R Z5656 u96 96) u106 106),Z2355,Z2355⟩,⟨Z3081,Z6346,Z3081,Z3081⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4196 u20 20) u84 84),Z7459,(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1786 u33 33),(R (R Z5196 u20 20) u84 84),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2538 113),(R Z5847 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3214,Z6662,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3488,Z6827,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u30 Z1081 30),Z4512,Z7846,(R u30 Z1081 30)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5299 u20 20) u84 84),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2781,Z6090,Z2781,Z2781⟩⟩,⟨⟨Z284,Z3697,(R (R Z7040 u74 74) u82 82),Z284⟩,⟨(R u30 Z1293 30),(R Z4815 u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2248,(R Z5510 u96 96),Z2248,Z2248⟩,⟨(R u113 Z2953 113),(R Z6219 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3873,(R Z7215 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1499,Z5114,Z1499,Z1499⟩,⟨(R u102 Z2388 102),(R (R Z5710 u96 96) u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3105,Z6459,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4244 u20 20) u84 84),Z7604,(R u79 Z751 79)⟩,⟨(R u34 Z1822 34),(R (R Z5220 u20 20) u84 84),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z5883 u74 74),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R u127 Z3249 127),Z6688,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,Z6881,(R u1 Z104 1)⟩,⟨Z1141,Z4640,Z1141,Z1141⟩,⟨Z2125,Z5330,Z2125,Z2125⟩,⟨(R u63 Z2808 63),(R Z6118 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3735,(R Z7102 u74 74),(R u79 Z340 79)⟩,⟨Z1318,Z4862,Z1318,Z1318⟩,⟨Z2285,(R (R Z5535 u96 96) u106 106),Z2285,Z2285⟩,⟨Z2991,Z6248,Z2991,Z2991⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z3992,(R Z7260 u82 82),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u30 Z1516 30),(R Z5144 u96 96),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2475 u40 40),(R Z5761 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3121,Z6571,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z793 79),Z4294,Z7656,(R u79 Z793 79)⟩,⟨(R u104 Z1862 104),(R (R Z5237 u20 20) u84 84),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2645,Z5968,Z2645,Z2645⟩,⟨(R u63 Z3266 63),Z6710,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3587,(R Z6913 u82 82),(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 Z1224 88),Z4712,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2149,(R Z5367 u96 96),Z2149,Z2149⟩,⟨Z2855,(R Z6152 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3773,(R Z7149 u74 74),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1376,(R (R Z5061 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2328,(R Z5569 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3025 63),Z6286,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,Z4140,(R Z7287 u82 82),Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5173 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z5788,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3163 127),Z6610,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z937,Z4376,Z7685,Z937⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5256 u20 20) u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2690,Z6022,Z2690,Z2690⟩,⟨Z3318,(R Z6742 u74 74),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,Z6809,(R u65 Z26 65)⟩,⟨Z1053,Z4474,Z7833,Z1053⟩,⟨(R u104 Z2010 104),(R (R Z5286 u20 20) u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2744 113),Z6068,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3651,Z7008,Z247⟩,⟨Z1268,(R (R Z4778 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2230,Z5412,Z2230,Z2230⟩,⟨Z2912,(R Z6198 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R Z482 u12 12),Z3847,(R Z7182 u82 82),(R Z482 u12 12)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5088,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2364,(R Z5661 u96 96),Z2364,Z2364⟩,⟨Z3087,Z6426,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4206 u20 20) u84 84),Z7484,(R u15 Z732 15)⟩,⟨(R Z1791 u33 33),(R (R (R Z5201 u20 20) u84 84) u106 106),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2543 49),(R Z5852 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3225 u94 94),Z6667,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z6853,(R u1 Z43 1)⟩,⟨(R u30 Z1085 30),Z4560,Z7850,(R u30 Z1085 30)⟩,⟨Z2083,(R (R Z5304 u20 20) u84 84),Z2083,Z2083⟩,⟨(R u102 Z2789 102),Z6095,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z290,Z3710,(R (R Z7048 u74 74) u82 82),Z290⟩,⟨Z1297,Z4834,Z1297,Z1297⟩,⟨Z2256,Z5518,Z2256,Z2256⟩,⟨Z2961,(R Z6224 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z556 79),Z3881,(R Z7223 u82 82),(R u79 Z556 79)⟩,⟨(R u30 Z1504 30),Z5128,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2397 u106 106),(R Z5716 u96 96),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3109,Z6470,Z3109,Z3109⟩⟩,⟨⟨Z758,(R (R Z4252 u20 20) u84 84),Z7619,Z758⟩,⟨(R u34 Z1832 34),(R (R (R Z5224 u20 20) u84 84) u96 96),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2597 49),Z5918,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3253 127),Z6694,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R Z6895 u74 74),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R Z4660 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z5339,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z2820 63),(R Z6123 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3746,(R Z7110 u74 74),(R u79 Z346 79)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z4884 u106 106),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R Z2289 u106 106),(R Z5539 u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3002,Z6263,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z622 15),Z4012,(R Z7264 u82 82),(R u15 Z622 15)⟩,⟨(R u30 Z1520 30),Z5149,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2479 u40 40),Z5766,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3127 63),Z6583,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4312,Z7662,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R (R Z5243 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2658,Z5994,Z2658,Z2658⟩,⟨(R u63 Z3270 63),(R Z6714 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3614,Z6917,(R u76 Z185 76)⟩,⟨(R (R u88 Z1232 88) u96 96),Z4728,(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨(R u34 Z2153 34),(R Z5372 u96 96),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6158 u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3799,(R Z7160 u74 74),Z406⟩,⟨Z1389,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1389,Z1389⟩,⟨Z2340,Z5576,Z2340,Z2340⟩,⟨(R u127 Z3049 127),Z6292,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4161 u106 106),(R Z7291 u82 82),(R u30 Z688 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z5821 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3175,Z6619,Z3175,Z3175⟩⟩,⟨⟨Z961,(R Z4396 u106 106),Z7783,Z961⟩,⟨(R u102 Z1959 102),(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2697 u84 84),Z6028,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3325,(R Z6746 u74 74),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R Z6755 u82 82),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),Z4420,Z7790,(R Z966 u84 84)⟩,⟨(R u102 Z1970 102),(R (R (R Z5266 u20 20) u84 84) u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2706 49),(R Z6035 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3620,Z6966,(R u1 Z211 1)⟩,⟨Z1239,(R Z4757 u96 96),Z1239,Z1239⟩,⟨Z2189,Z5381,Z2189,Z2189⟩,⟨(R u104 Z2891 104),(R Z6164 u74 74),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z423 1),Z3814,(R Z7165 u74 74),(R u1 Z423 1)⟩,⟨Z1395,(R (R Z5071 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2345,(R Z5605 u96 96),Z2345,Z2345⟩,⟨(R u127 Z3061 127),Z6326,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z706,Z4180,Z7387,Z706⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5187,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u113 Z2531 113),(R Z5838 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3194,Z6627,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z6817,(R u65 Z31 65)⟩,⟨Z1069,Z4490,Z7839,Z1069⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2768,Z6080,Z2768,Z2768⟩⟩,⟨⟨(R Z271 u38 38),Z3666,Z7028,(R Z271 u38 38)⟩,⟨Z1285,(R (R Z4783 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2240,Z5431,Z2240,Z2240⟩,⟨(R u49 Z2930 49),(R Z6210 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3860,(R Z7193 u82 82),(R u15 Z524 15)⟩,⟨Z1491,(R Z5104 u96 96),Z1491,Z1491⟩,⟨(R Z2373 u38 38),(R Z5687 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3094,Z6434,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4216 u20 20) u84 84),Z7574,(R u79 Z744 79)⟩,⟨Z1813,(R (R Z5206 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u49 Z2548 49),Z5865,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3232 63),Z6675,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z6873,Z88⟩,⟨(R u30 Z1096 30),Z4580,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R Z2104 u33 33),(R (R Z5310 u20 20) u84 84),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u102 Z2795 102),(R (R Z6103 u74 74) u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z300,Z3722,(R Z7056 u74 74),Z300⟩,⟨Z1302,Z4848,Z1302,Z1302⟩,⟨(R Z2266 u12 12),(R Z5525 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2979,(R Z6231 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z608 76),Z3902,(R Z7232 u82 82),(R u76 Z608 76)⟩,⟨(R u30 Z1509 30),Z5135,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5741 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3114,Z6482,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z767 15),(R Z4272 u96 96),Z7626,(R u15 Z767 15)⟩,⟨(R u104 Z1849 104),(R (R Z5230 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2623 113),(R Z5958 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3258 127),Z6702,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R Z6902 u82 82),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z4680,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2140,(R Z5356 u106 106),Z2140,Z2140⟩,⟨(R u127 Z2840 127),(R Z6139 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3760,(R Z7116 u74 74),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,Z4897,Z1356,Z1356⟩,⟨Z2313,Z5547,Z2313,Z2313⟩,⟨Z3013,Z6275,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z648 79),Z4036,(R Z7280 u82 82),(R u79 Z648 79)⟩,⟨Z1553,Z5155,Z1553,Z1553⟩,⟨(R u104 Z2498 104),(R Z5773 u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3139 63),Z6591,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4344 u106 106),Z7677,(R Z886 u20 20)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z5248 u20 20) u84 84),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2671 u20 20),Z6006,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨(R u127 Z3291 127),Z6727,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3376,(R Z6762 u82 82),(R (R u1 Z18 1) u33 33)⟩,⟨Z1025,Z4440,Z7795,Z1025⟩,⟨Z1990,(R (R Z5271 u20 20) u84 84),Z1990,Z1990⟩,⟨(R u49 Z2719 49),Z6042,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,Z6977,(R u65 Z226 65)⟩,⟨Z1257,(R (R Z4768 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2214,(R Z5399 u106 106),Z2214,Z2214⟩,⟨(R u88 Z2898 88),(R Z6172 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3826,(R Z7170 u74 74),(R u65 Z449 65)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z5077 u96 96),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2351,Z5650,Z2351,Z2351⟩,⟨Z3071,Z6338,Z3071,Z3071⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4190 u20 20) u84 84),Z7429,(R (R Z720 u74 74) u94 94)⟩,⟨Z1770,(R (R Z5193 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2535 113),(R Z5843 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3198,Z6656,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,Z6824,(R u1 Z36 1)⟩,⟨Z1074,Z4498,Z7843,Z1074⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z2777 u38 38),Z6086,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z281,Z3683,Z7034,Z281⟩,⟨(R u30 Z1289 30),Z4795,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2244,(R Z5463 u96 96),Z2244,Z2244⟩,⟨(R u113 Z2946 113),(R Z6215 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3864,(R Z7198 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1495 u94 94),Z5110,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2382 102),Z5704,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3099,Z6442,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4236 u20 20) u84 84),Z7600,(R u79 Z748 79)⟩,⟨Z1818,(R (R Z5214 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2568 113),Z5872,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3241 63),Z6683,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3522,Z6877,(R u1 Z92 1)⟩,⟨(R u88 Z1118 88),Z4628,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2109 u33 33),Z5327,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u102 Z2799 102),(R Z6108 u74 74),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3729,(R Z7081 u74 74),(R u79 Z328 79)⟩,⟨(R u30 Z1306 30),(R Z4857 u96 96),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2276,Z5529,Z2276,Z2276⟩,⟨Z2988,Z6242,Z2988,Z2988⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z3954,(R Z7236 u82 82),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u30 Z1513 30),(R (R Z5141 u96 96) u106 106),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5750 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3118,Z6490,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z788 79),(R Z4288 u106 106),Z7632,(R u79 Z788 79)⟩,⟨Z1853,(R (R Z5234 u20 20) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2634 113),(R Z5963 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3263 127),Z6706,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3582,(R Z6909 u82 82),(R Z163 u12 12)⟩,⟨(R u88 Z1211 88),Z4696,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u34 Z2145 34),(R Z5363 u96 96),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z2849 127),(R Z6148 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3764,(R Z7142 u74 74),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1370,(R (R Z5058 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2321,(R Z5566 u106 106),Z2321,Z2321⟩,⟨(R Z3017 u106 106),Z6280,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4124 u20 20) u84 84),(R Z7284 u82 82),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5167,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z5781,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3153 127),Z6599,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z917,Z4360,Z7681,Z917⟩,⟨(R u102 Z1905 102),(R (R Z5253 u20 20) u84 84),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2684,Z6016,Z2684,Z2684⟩,⟨(R u127 Z3296 127),(R Z6735 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,Z6784,(R u65 Z23 65)⟩,⟨Z1048,Z4456,Z7814,Z1048⟩,⟨(R u104 Z2006 104),(R (R Z5275 u20 20) u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2738 113),Z6054,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3644,Z7004,(R u65 Z238 65)⟩,⟨Z1264,(R (R (R Z4773 u20 20) u84 84) u96 96),Z1264,Z1264⟩,⟨Z2223,Z5404,Z2223,Z2223⟩,⟨(R u88 Z2903 88),(R Z6184 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z478,Z3831,(R Z7175 u82 82),Z478⟩,⟨Z1424,Z5084,Z1424,Z1424⟩,⟨Z2358,(R Z5658 u96 96),Z2358,Z2358⟩,⟨Z3082,Z6402,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4197 u20 20) u84 84),Z7475,(R u15 Z727 15)⟩,⟨(R Z1787 u33 33),(R (R (R Z5197 u20 20) u84 84) u96 96),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2540 113),(R Z5848 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3215,Z6663,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,Z6828,(R u1 Z40 1)⟩,⟨Z1082,(R (R Z4525 u96 96) u106 106),Z7847,Z1082⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5300 u20 20) u84 84),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2783,Z6091,Z2783,Z2783⟩⟩,⟨⟨Z287,Z3701,(R (R Z7041 u74 74) u82 82),Z287⟩,⟨(R u30 Z1294 30),(R Z4819 u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2250,(R Z5514 u106 106),Z2250,Z2250⟩,⟨(R u113 Z2955 113),(R Z6220 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3874,(R Z7218 u82 82),(R u79 Z550 79)⟩,⟨(R u30 Z1501 30),Z5115,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u102 Z2389 102),(R Z5711 u96 96),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3106,Z6460,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4248 u20 20) u84 84),Z7607,(R u79 Z752 79)⟩,⟨Z1826,(R (R Z5221 u20 20) u84 84),Z1826,Z1826⟩,⟨Z2594,(R Z5887 u82 82),Z2594,Z2594⟩,⟨(R u127 Z3250 127),Z6690,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3540,Z6882,(R u65 Z115 65)⟩,⟨Z1142,Z4648,Z1142,Z1142⟩,⟨Z2128,Z5332,Z2128,Z2128⟩,⟨(R u63 Z2811 63),(R Z6119 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3739,(R Z7104 u74 74),(R u79 Z341 79)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),Z4864,(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u76 Z2286 76),(R Z5536 u96 96),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z2992,Z6258,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z616 76),Z3996,(R Z7261 u82 82),(R u76 Z616 76)⟩,⟨(R u30 Z1517 30),(R Z5145 u96 96),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2476 u40 40),Z5762,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3122,Z6572,Z3122,Z3122⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4296,Z7657,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1863 104),(R (R Z5239 u20 20) u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2647,Z5970,Z2647,Z2647⟩,⟨(R u63 Z3267 63),Z6711,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3601,(R Z6914 u82 82),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z4716,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R u34 Z2150 34),(R Z5368 u96 96),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2859,(R Z6154 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z396 88),Z3774,(R Z7151 u74 74),(R u88 Z396 88)⟩,⟨Z1381,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1381,Z1381⟩,⟨Z2331,(R Z5571 u106 106),Z2331,Z2331⟩,⟨(R u63 Z3031 63),Z6287,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u30 Z677 30),Z4144,(R Z7288 u82 82),(R u30 Z677 30)⟩,⟨(R u30 Z1618 30),(R Z5174 u106 106),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u49 Z2520 49),(R Z5817 u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3164 127),Z6611,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z940 u20 20),Z4384,Z7686,(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5257 u20 20) u84 84),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2694,Z6023,Z2694,Z2694⟩,⟨Z3320,(R Z6743 u74 74),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,Z6812,(R u65 Z27 65)⟩,⟨Z1057,Z4476,Z7834,Z1057⟩,⟨Z2029,(R (R Z5288 u20 20) u84 84),Z2029,Z2029⟩,⟨(R u113 Z2745 113),Z6070,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3654,Z7023,Z258⟩,⟨Z1273,(R (R Z4779 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2231,Z5413,Z2231,Z2231⟩,⟨(R u49 Z2920 49),(R Z6199 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3848,(R Z7183 u82 82),(R Z483 u12 12)⟩,⟨Z1447,(R Z5091 u96 96),Z1447,Z1447⟩,⟨Z2367,(R Z5662 u96 96),Z2367,Z2367⟩,⟨Z3088,Z6428,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4208 u20 20) u84 84),Z7485,(R u15 Z735 15)⟩,⟨Z1796,(R (R Z5202 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u49 (R u34 Z2544 34) 49),Z5853,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R Z3226 u94 94),Z6670,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3496,Z6854,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1086,(R Z4564 u106 106),Z7852,Z1086⟩,⟨Z2084,(R (R Z5305 u20 20) u84 84),Z2084,Z2084⟩,⟨Z2790,Z6098,Z2790,Z2790⟩⟩,⟨⟨(R u102 Z291 102),Z3716,(R (R Z7049 u74 74) u82 82),(R u102 Z291 102)⟩,⟨Z1298,Z4836,Z1298,Z1298⟩,⟨Z2259,Z5520,Z2259,Z2259⟩,⟨Z2965,(R Z6226 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z557 79),Z3882,(R Z7224 u82 82),(R u79 Z557 79)⟩,⟨(R u30 Z1505 30),(R Z5131 u106 106),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2401,(R (R Z5732 u96 96) u106 106),Z2401,Z2401⟩,⟨Z3110,Z6471,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z760 15),Z4260,Z7620,(R u15 Z760 15)⟩,⟨(R u34 Z1833 34),(R (R Z5225 u20 20) u84 84),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2598 49),Z5939,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3254 127),Z6695,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R Z6896 u74 74),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),(R Z4664 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),(R Z5341 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z2823 63),(R Z6124 u74 74),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z349,Z3749,(R Z7112 u74 74),Z349⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z4885 u106 106),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2295,(R Z5541 u96 96),Z2295,Z2295⟩,⟨Z3004,Z6264,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z634 15),Z4020,(R Z7267 u82 82),(R u15 Z634 15)⟩,⟨(R u30 Z1521 30),(R Z5150 u106 106),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u104 Z2491 104),(R Z5768 u106 106),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3128 63),Z6584,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4320,Z7664,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,(R (R Z5244 u20 20) u84 84),Z1885,Z1885⟩,⟨Z2664,Z5995,Z2664,Z2664⟩,⟨(R u63 Z3271 63),Z6716,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3616,Z6934,(R Z190 u84 84)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4732,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u34 Z2154 34),(R Z5375 u106 106),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6159 u74 74),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z408 1),Z3800,(R Z7161 u74 74),(R u1 Z408 1)⟩,⟨Z1390,(R (R Z5067 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2341,Z5577,Z2341,Z2341⟩,⟨(R u127 Z3050 127),Z6298,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z689,(R Z4164 u106 106),(R Z7292 u82 82),Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5179,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z5822 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3177,Z6620,Z3177,Z3177⟩⟩,⟨⟨Z962,Z4400,Z7784,Z962⟩,⟨(R u102 Z1960 102),(R (R (R Z5262 u20 20) u84 84) u96 96),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2698 u84 84),(R Z6030 u74 74),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3326,(R Z6747 u74 74),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37746 ok37746)
