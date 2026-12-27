import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s37559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 7231889370199221420052) (lf 57349)) (node (lf 7046766601) (lf 837761893560287256) (lf 7046766601) (lf 7046766601)) (node (lf 7315431437) (lf 8855446063959214129210) (lf 7315431437) (lf 7315431437)) (node (lf 13577380161132323242088) (lf 122609640030256) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11342520453) (lf 10939760664) (lf 93465468076074) (lf 11342520453)) (node (lf 3288670225) (lf 1117010363385823256) (lf 3288670225) (lf 3288670225)) (node (lf 6241820693) (lf 1080981566635507798) (lf 6241820693) (lf 6241820693)) (node (lf 8658034793) (lf 891820491177246788) (lf 8658034793) (lf 8658034793))) (node (node (lf 10182981044251920580612) (lf 954870336271843392) (lf 120953259130928) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 8043744278822639026216) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 860290892316508172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 129755190755432) (lf 8657838145) (lf 8657838145))) (node (node (lf 516111) (lf 8043537100045640073232) (lf 9002902928456405270596) (lf 516111)) (node (lf 96718788228421268288241696) (lf 864793387331960884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134156258156740) (lf 1004400584578973734) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375425) (lf 6567806579146423091212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3375485) (lf 6936777493816350752788) (lf 1597579)) (node (lf 1053937981793255562) (lf 981880382318559256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 8855401031261475225664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 882803389875388466) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957195) (lf 107214061076526) (lf 8707746001783609655338) (lf 1140957195)) (node (lf 133603213598867) (lf 8264925063722461151272) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 666607518017028104) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 1062972120760156228) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 981901280086278228) (lf 7748515314347014651954) (lf 14429905047)) (node (lf 105565532897448) (lf 837765192095268910) (lf 105565532897448) (lf 105565532897448)) (node (lf 794719) (lf 122604942589964) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 8117233999950018412552) (lf 3178761) (lf 3178761))) (node (node (lf 1826959) (lf 864770297587728400) (lf 990902975675990090) (lf 1826959)) (node (lf 1630403) (lf 963883575726948404) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044840) (lf 91266445205542) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293511) (lf 945832893065068556) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 878294295977984016) (lf 8117450179329202356244) (lf 10000343173)) (node (lf 7315365937) (lf 963870381587218456) (lf 7315365937) (lf 7315365937)) (node (lf 102158438020456222141603906) (lf 8043744299713359953998) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329169461) (lf 860290895269298232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 116561319460916) (lf 846777889042399280) (lf 11745222791)) (node (lf 7852236853) (lf 7822239234749645635624) (lf 7852236853) (lf 7852236853)) (node (lf 1108007568553951430) (lf 882780300131205128) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056879) (lf 1062958370959122502) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 1080987066810892384) (lf 9002857885863061717048) (lf 14698111115)) (node (lf 138001394393259) (lf 7600923345159537033262) (lf 138001394393259) (lf 138001394393259)) (node (lf 843843) (lf 801722103908155412) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 8707664918298619166728) (lf 3490079) (lf 3490079))) (node (node (lf 434217) (lf 7822284257551779889168) (lf 434217) (lf 434217)) (node (lf 15503909063) (lf 1117012562409111604) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 891806191083634730) (lf 1941613) (lf 1941613)) (node (lf 3277139) (lf 7748461250260765179916) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 10939170840) (lf 91266444820518) (lf 13355835527)) (node (lf 131403384938639) (lf 1080969471201902616) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 8855419056655101018196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 891817742196850748) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 954870335600754742) (lf 107759119401008) (lf 1204243)) (node (lf 135801968418983) (lf 8043645199630836695080) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054145634328) (lf 1062954524547579912) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2023647) (lf 990907373118521426) (lf 2023647) (lf 2023647))) (node (node (lf 14832607381) (lf 864770297587499024) (lf 882808888037507132) (lf 14832607381)) (node (lf 68723839311925) (lf 8265105211006091182126) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990819) (lf 1004418175557320724) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 1062924286098735112) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707362447522) (lf 8043744265628499492880) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 8855392018564662329398) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 105015306240048) (lf 7584210991) (lf 7584210991)) (node (lf 3440993) (lf 7453376395475658784780) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 9518817189505810874372) (lf 3506545) (lf 9002776801278559600660) (lf 9518817189505810874372)) (node (lf 101716168335497) (lf 963862685005709336) (lf 101716168335497) (lf 101716168335497)) (node (lf 1495254456089477132) (lf 7896134310629814681664) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 13577380161132323209264) (lf 6980100144) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5033271307) (lf 819747502097350696) (lf 8707664936990316838954) (lf 5033271307)) (node (lf 7583703057) (lf 1117012562409111576) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045637) (lf 1008926171620704346) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283577) (lf 909834883244310596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981059645284720644) (lf 1008913531800387648) (lf 134148204068912) (lf 10182981059645284720644)) (node (lf 66524816023605) (lf 963862687556223016) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869909) (lf 1004410478438940684) (lf 6241869909) (lf 6241869909)) (node (lf 17248952545) (lf 134155384815720) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 756683910557270032) (lf 8117513256112264724548) (lf 1319063)) (node (lf 141300197728441) (lf 1080966172666970164) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 1004406082137194534) (lf 7449927751) (lf 7449927751)) (node (lf 3506497) (lf 7453250294686092181516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3473789) (lf 801722104512135188) (lf 1089541)) (node (lf 4094042155) (lf 95665833492504) (lf 4094042155) (lf 4094042155)) (node (lf 16175079631) (lf 8855419045659984740416) (lf 16175079631) (lf 16175079631)) (node (lf 16846315699) (lf 909824987639660594) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 878307492130979886) (lf 8707809052178392956970) (lf 9731940485)) (node (lf 1089973376418857106) (lf 819747494782468136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364884) (lf 860280996443275272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1130536563082215610) (lf 909835982755938374) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1677893641) (lf 116561319788628) (lf 7748542335944778924082) (lf 1677893641)) (node (lf 1116998273120780456) (lf 1008901980485484590) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843423) (lf 1098983321835044876) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 8707610875103090622472) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 1080943082922737680) (lf 9003074072938827055186) (lf 6509830169)) (node (lf 6778691653) (lf 113258019799092) (lf 6778691653) (lf 6778691653)) (node (lf 7315742763) (lf 1098983323579875366) (lf 7315742763) (lf 7315742763)) (node (lf 3375437) (lf 1098955282677366796) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 837759150552727568) (lf 9002902902068126203924) (lf 13221666949)) (node (lf 892941) (lf 100063880069144) (lf 892941) (lf 892941)) (node (lf 102158438020456222074355730) (lf 8855419053356566134862) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187076642734132) (lf 909832140437930040) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1187857) (lf 123156241842228) (lf 101162049536048) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 9150404808059149271080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 1004411577682149384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 945866985240674378) (lf 909407) (lf 909407))) (node (node (lf 14832328853) (lf 123156242071648) (lf 8117450199120411656248) (lf 14832328853)) (node (lf 7010609527555859234970) (lf 8855301942174068244526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 860290892853379092) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 7231970428395444469768) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 8855301925681393827856) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630405) (lf 123153624596532) (lf 1630405) (lf 1630405)) (node (lf 925805) (lf 1004413778987139114) (lf 925805) (lf 925805)) (node (lf 3178841) (lf 7231970430594467725324) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7305658333200028598407) (lf 107215269134360) (lf 7453286337776762372134) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 1008919572671741976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 1008922873085821012) (lf 6241820755) (lf 6241820755)) (node (lf 16712130743) (lf 945860937725395004) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1080963977066709046) (lf 945864778902454320) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 864783495753891880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978075) (lf 1099000913752653832) (lf 67626206978075) (lf 67626206978075)) (node (lf 1827007) (lf 122609640210514) (lf 1827007) (lf 1827007))) (node (node (lf 990895282853200020) (lf 981863889643962384) (lf 8707755018878469062716) (lf 990895282853200020)) (node (lf 12886450362) (lf 8855446057362144362542) (lf 12886450362) (lf 12886450362)) (node (lf 7315726437) (lf 105013293416468) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 7231790286609372577804) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 8265123208911926280208) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 1008906380411404342) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 103360468844592) (lf 16175194343) (lf 16175194343)) (node (lf 3539297) (lf 8707773006888699510796) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 882786895388868628) (lf 1335429)) (node (lf 12349415560) (lf 1116985074618007576) (lf 12349415560) (lf 12349415560)) (node (lf 12322848423038629232654) (lf 7896161332227578953792) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140753663541484) (lf 134153237332016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476770955) (lf 1008898686447255592) (lf 9002839863767970807850) (lf 11476770955)) (node (lf 62126769446929) (lf 123153624596504) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785989) (lf 9150666047623862812768) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905708437688) (lf 1004418178778546244) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 107215269625920) (lf 8707691962986127622194) (lf 1237015)) (node (lf 35737953443865) (lf 981877086065737768) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389402717) (lf 909832137485139980) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 630578717843881992) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 7084333429808762830864) (lf 8707854102468317904964) (lf 1269911)) (node (lf 1153027620231151776) (lf 954868679756480564) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781959) (lf 1004411579695415334) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 8707628891700623392780) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 8707691946493453205524) (lf 4630585349)) (node (lf 892971) (lf 117653515960344) (lf 892971) (lf 892971)) (node (lf 1974417) (lf 9150593972437638709312) (lf 1974417) (lf 1974417)) (node (lf 66528306159669) (lf 105015306682418) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5301739535) (lf 1008913530592428078) (lf 9003074050948594499626) (lf 5301739535)) (node (lf 4094074931) (lf 954855485616848936) (lf 4094074931) (lf 4094074931)) (node (lf 1761367) (lf 122604673695752) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 1004418178912763974) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 1080981571400237142) (lf 9003001997752602951730) (lf 1269787)) (node (lf 32439015923739) (lf 7822239238048180518958) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1004393986301149204) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 828737101985349640) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 7822239221555506102288) (lf 1319057) (lf 1319057)) (node (lf 1026937276495052932) (lf 1080980466318344244) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 860285396771553322) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 7453286323483111211020) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 1008913528579162128) (lf 8707809040083765051412) (lf 4764803079)) (node (lf 26941189349415) (lf 1008908577555300376) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605361361107) (lf 9150593980134220103758) (lf 133605361361107) (lf 133605361361107)) (node (lf 136355885498596) (lf 105015709335608) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10035244966473436872716) (lf 136350381572148) (lf 990895278289027120) (lf 10035244966473436872716)) (node (lf 93696104730988573316399126) (lf 7896044225443127574568) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967255) (lf 945830694914506760) (lf 8120967255) (lf 8120967255)) (node (lf 2105583) (lf 111057654505546) (lf 2105583) (lf 2105583))) (node (node (lf 10805747853) (lf 131954482577520) (lf 8117477220718175928376) (lf 10805747853)) (node (lf 9224227823600260169882) (lf 8265069182209072152622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1004410478975811604) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 8117450172732132589576) (lf 3211559) (lf 3211559))) (node (node (lf 100617059377319) (lf 8265069165716397735952) (lf 100617059377319) (lf 100617059377319)) (node (lf 13289160840) (lf 9150422830154240180278) (lf 13289160840) (lf 13289160840)) (node (lf 131957302051044) (lf 93465468461098) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342681) (lf 846753702739410956) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79790579942186610048679940) (lf 117660831105048) (lf 7748515307749944885286) (lf 79790579942186610048679940)) (node (lf 3288719377) (lf 963886874261880856) (lf 3288719377) (lf 3288719377)) (node (lf 51132995625029) (lf 8265123247394833252438) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 1004423675799896124) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 878307492936286266) (lf 990902974870536240) (lf 12013723795)) (node (lf 1515577) (lf 9150512894450206359592) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 1004393985764278284) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 1099000918718709842) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 79173158895632) (lf 8707809062073997606972) (lf 270363)) (node (lf 516143) (lf 1080959576402952238) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 1062930883168428052) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 8707529812508821061644) (lf 3506487) (lf 3506487))) (node (node (lf 7046766631) (lf 9150593946049359642640) (lf 7046766631) (lf 7046766631)) (node (lf 6241738821) (lf 9150449853951027707962) (lf 6241738821) (lf 6241738821)) (node (lf 16040943791) (lf 122608700391472) (lf 16040943791) (lf 16040943791)) (node (lf 3309923) (lf 1062926485121990668) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 990873288056373268) (lf 1335431)) (node (lf 102816082649227) (lf 837765192095219736) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714443) (lf 9150539929242110165056) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 860290894866645042) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 1080971124227833896) (lf 846770195413827626) (lf 11476885643)) (node (lf 11289920813158069854226) (lf 783718697629237288) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 117112149942421) (lf 860264503768612872) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 107759119622212) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 1080977173353726030) (lf 8117414167024857743410) (lf 12282159251)) (node (lf 106115288719529) (lf 9150666016837537234984) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305051) (lf 990868890211549196) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 8117197971152999383048) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 8855220860888101011472) (lf 9003074065242245660740) (lf 1237135)) (node (lf 581699) (lf 1080969471201902644) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 1004418176765280294) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 846753699786522636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 172037) (lf 3539327) (lf 9002857866071852417044) (lf 172037)) (node (lf 499761) (lf 136347495333912) (lf 499761) (lf 499761)) (node (lf 50033618231379) (lf 1116998269026631744) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 1062947375842844722) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 95668451377198) (lf 990889780730806320) (lf 11745239183)) (node (lf 4094107701) (lf 1080956277062271016) (lf 4094107701) (lf 4094107701)) (node (lf 135804116164807) (lf 860288693024784392) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 108864469794886) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1532059) (lf 1008926176385433690) (lf 7453331383668640809016) (lf 1532059)) (node (lf 103916399648939) (lf 7822257252446690033710) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 105013292957716) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195157) (lf 990866690986606600) (lf 3195157) (lf 3195157))) (node (node (lf 15101075617) (lf 7822257235954015617040) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 1117010363385823284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 882810541734133802) (lf 16846250187) (lf 16846250187)) (node (lf 3490127) (lf 6936804511016068513804) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10134560903) (lf 92369915805720) (lf 9003074038853966594068) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 954868679756480536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953375891) (lf 8855401042256591503444) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885383892) (lf 1099000916973879352) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 88520417976457) (lf 837769597188259894) (lf 891820483057057840) (lf 88520417976457)) (node (lf 101717107859607) (lf 837761897989619752) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510256153) (lf 1004423672310235144) (lf 6510256153) (lf 6510256153)) (node (lf 2056431) (lf 1062972121162809418) (lf 2056431) (lf 2056431))) (node (node (lf 14832377997) (lf 783705503086870544) (lf 9003074058645175894072) (lf 14832377997)) (node (lf 4094124085) (lf 8855392014166615818286) (lf 4094124085) (lf 4094124085)) (node (lf 1990891) (lf 909808494965243924) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 8707773004689676255240) (lf 3391789) (lf 3391789))) (node (node (lf 127005875314855) (lf 8265096187314162008080) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302214667) (lf 9150449851752004452406) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 1062972119015325738) (lf 1957999) (lf 1957999)) (node (lf 3178845) (lf 7453367388276404027404) (lf 3178845) (lf 3178845)))) (node (node (node (lf 92918464454791) (lf 131952334995480) (lf 828755793683021866) (lf 92918464454791)) (node (lf 35737416622097) (lf 116556554731544) (lf 35737416622097) (lf 35737416622097)) (node (lf 46734814781461) (lf 8855446079352376918102) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295481) (lf 1062954528037240892) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161436819) (lf 1116994973108994106) (lf 990907372917112880) (lf 14161436819)) (node (lf 35737953558569) (lf 8265096200508301541416) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675210) (lf 122604942131212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034785) (lf 1062970465587028060) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 6862945479326081286160) (lf 1098981670956892220) (lf 221207)) (node (lf 1564847) (lf 1008906378532012084) (lf 1564847) (lf 1564847)) (node (lf 827461) (lf 1004396186532397094) (lf 827461) (lf 827461)) (node (lf 3440955) (lf 6936723446222775697420) (lf 3440955) (lf 3440955))) (node (node (lf 3288670217) (lf 1116971880747565072) (lf 3288670217) (lf 3288670217)) (node (lf 6241738765) (lf 8265096210403906191418) (lf 6241738765) (lf 6241738765)) (node (lf 8855513644349823500462) (lf 111057050353712) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260777) (lf 7748380189865518874644) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 155653) (lf 3408241) (lf 7453250299084138692628) (lf 155653)) (node (lf 57728186064937) (lf 864783491727163416) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315628045) (lf 9150593969139103825978) (lf 7315628045) (lf 7315628045)) (node (lf 111225898279995991999184944) (lf 120952655151152) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 11342585993) (lf 13087244312) (lf 1062942977795948586) (lf 11342585993)) (node (lf 7583703081) (lf 117656066375704) (lf 7583703081) (lf 7583703081)) (node (lf 7852433477) (lf 1117010363654537302) (lf 7852433477) (lf 7852433477)) (node (lf 8121032761) (lf 891820484734795844) (lf 8121032761) (lf 8121032761))) (node (node (lf 10182981059645284720658) (lf 963877535526600768) (lf 1062970465587003440) (lf 10182981059645284720658)) (node (lf 66524279136281) (lf 8265105207707556298792) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1004406080392364044) (lf 1810525) (lf 1810525)) (node (lf 17249018097) (lf 129749620686943) (lf 17249018097) (lf 17249018097))) (node (node (lf 778255) (lf 8264898028930557345808) (lf 7748542345840383574084) (lf 778255)) (node (lf 96718788228421268288176160) (lf 954865381221548084) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 860288695038050342) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 6789167508031340363788) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3391869) (lf 7231925398996240449556) (lf 1335443)) (node (lf 1053944578863022218) (lf 1008901980485435416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1843407) (lf 9150548936441364922432) (lf 1843407) (lf 1843407)) (node (lf 16577880275) (lf 1004410480989077554) (lf 16577880275) (lf 16577880275))) (node (node (lf 139277) (lf 819750800632234030) (lf 9002893906963499352106) (lf 139277)) (node (lf 837769598262853778) (lf 8855220874082240544808) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 1004384089891045384) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250203) (lf 1098986074036666436) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 1008922877850550356) (lf 9002893911361545863218) (lf 963870385950048390)) (node (lf 1116998273120780456) (lf 864786790262145070) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778331) (lf 1062954524816015372) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 9002677715489687502856) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627507527822) (lf 954842291477315600) (lf 8707854105766852788298) (lf 8191210140627507527822)) (node (lf 1663171) (lf 981897974504865844) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860028456) (lf 122606687420454) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342663) (lf 990868890009862156) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221568645) (lf 89619861766160) (lf 8707745989688981749780) (lf 13221568645)) (node (lf 7315267597) (lf 1008906378532012056) (lf 7315267597) (lf 7315267597)) (node (lf 102157552558725185994768402) (lf 8265105228598277226574) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 1004410481391730744) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706439) (lf 117660831105076) (lf 882806686598234160) (lf 13892706439)) (node (lf 7852171285) (lf 7896026211044618059816) (lf 7852171285) (lf 7852171285)) (node (lf 999917328870719638) (lf 1004410478170505224) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056863) (lf 1062972120894373958) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 1080987068958376032) (lf 7305793459875714990136) (lf 14698373275)) (node (lf 138001394393243) (lf 7822284274044454305838) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 1004400583371014164) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 9002812823478508863496) (lf 3522847) (lf 3522847))) (node (node (lf 434181) (lf 7896071233846752313360) (lf 434181) (lf 434181)) (node (lf 14430036103) (lf 119855089664052) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930667) (lf 1004411579963850794) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293523) (lf 8117396131735627300876) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208417415) (lf 13086654488) (lf 1062940778772693030) (lf 11208417415)) (node (lf 855780147877691534) (lf 1116998268757737496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 981901275321548884) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130803) (lf 891816086688284732) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 963877534855512118) (lf 1062957271447273520) (lf 3422724115)) (node (lf 135801968418967) (lf 8265006128515753967656) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549304248285167640) (lf 1062924286098661384) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2023615) (lf 1004423677276291154) (lf 2023615) (lf 2023615))) (node (node (lf 14832607373) (lf 927820693310210064) (lf 8707746011679214305340) (lf 14832607373)) (node (lf 8389140541) (lf 9150548926545760272430) (lf 8389140541) (lf 8389140541)) (node (lf 1597603) (lf 990896931314827284) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 6272559594774731063308) (lf 3162419) (lf 3162419))) (node (node (lf 8486285992611741450374) (lf 8265105194513416765456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410416439435) (lf 8265123229802647207990) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960527) (lf 105015708942384) (lf 7449960527) (lf 7449960527)) (node (lf 3473761) (lf 8707754992490189996044) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 801722100888240148) (lf 1106053)) (node (lf 12349415590) (lf 981877083783626776) (lf 12349415590) (lf 12349415590)) (node (lf 1695823) (lf 8265069192104676802624) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991536) (lf 14966128688) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 5033517067) (lf 878307491728326696) (lf 9002812842170206535722) (lf 5033517067)) (node (lf 35737416572945) (lf 119855089664024) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995510293) (lf 9150666044325327929434) (lf 51132995510293) (lf 51132995510293)) (node (lf 140754200477940) (lf 1004413780731969604) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14295408787) (lf 1080971125838446656) (lf 1099008059235991600) (lf 14295408787)) (node (lf 31339638497305) (lf 8265123222106065813544) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369947) (lf 891817738975625228) (lf 8389369947) (lf 8389369947)) (node (lf 17248952513) (lf 1099008064269221996) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319055) (lf 783705503489703952) (lf 8707809066472044118084) (lf 1319055)) (node (lf 869299194305118368) (lf 1116994970222805044) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6912794663) (lf 882810541465698342) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 7748398199865981878284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3506557) (lf 8707664924895688933396) (lf 872488965)) (node (lf 7315267627) (lf 100059182432280) (lf 7315267627) (lf 7315267627)) (node (lf 15101190289) (lf 9150566950839874437184) (lf 15101190289) (lf 15101190289)) (node (lf 16309182643) (lf 945860937054306354) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174300680324) (lf 963865988708352046) (lf 8707854088174666743850) (lf 79174300680324)) (node (lf 8929061901273685835922) (lf 837761893560385576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098995421161226388) (lf 1004396184519131144) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366109) (lf 1004413780866187334) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3825410069) (lf 981902379597906006) (lf 9002920932959310135346) (lf 3825410069)) (node (lf 136352328261800) (lf 1080959575597154350) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827035) (lf 1099000914021089292) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 6936741458422261956616) (lf 3375377) (lf 3375377))) (node (node (lf 4362346513) (lf 1116971880478572560) (lf 9003074078436385194076) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 963886874261880884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 6789203536828359393292) (lf 3391821) (lf 3391821)))) (node (node (node (lf 882786900221427845) (lf 878307490117713936) (lf 7748542319452104507412) (lf 882786900221427845)) (node (lf 7315365901) (lf 864793387331960856) (lf 7315365901) (lf 7315365901)) (node (lf 120410953392339) (lf 9150566958536455831630) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 945860937456959544) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175837705) (lf 123158389325876) (lf 1062950674377408560) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 819747499480105000) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510272597) (lf 909832137216704520) (lf 6510272597) (lf 6510272597)) (node (lf 115457138689183988937637950) (lf 1004418179181199434) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12684845197) (lf 123158389555296) (lf 8707746009480191049784) (lf 12684845197)) (node (lf 9224227824150620029098) (lf 9150449847353957941294) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 1004406080929234964) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 846751503716155400) (lf 3309861) (lf 3309861))) (node (node (lf 56628540203047) (lf 9150449830861283524624) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277897) (lf 1117024657037197364) (lf 13356277897) (lf 13356277897)) (node (lf 1024109) (lf 945860936517435434) (lf 1024109) (lf 1024109)) (node (lf 3211609) (lf 7305757406889440149516) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1122313) (lf 113262784528408) (lf 8707691956389057855526) (lf 1122313)) (node (lf 8781505959233624260750) (lf 1080977167783411736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 9150666041026793046100) (lf 5704933445) (lf 5704933445)) (node (lf 16577880279) (lf 945859282216828988) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 1116999922186387510) (lf 990900775847247920) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 7822347321140702724136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 860268902083624972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 1062964968028889170) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990895282853200012) (lf 1008885487810838544) (lf 7748542341442337062972) (lf 990895282853200012)) (node (lf 532543) (lf 9150593962542034059310) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 81370840555540) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 7305577262904345001996) (lf 3359031) (lf 3359031))) (node (node (lf 3288670247) (lf 9150566924451595370512) (lf 3288670247) (lf 3288670247)) (node (lf 1053955576127045770) (lf 9150666024534118629430) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 122608163455024) (lf 16175194319) (lf 16175194319)) (node (lf 3162467) (lf 8707809035685718540300) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3342709) (lf 891794094777827348) (lf 1597573)) (node (lf 1400875) (lf 92367298560024) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 8043735284817523802176) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 134148203995184) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 1008898681950724136) (lf 7231970447087142141994) (lf 13624254603)) (node (lf 91882494649641645491159056) (lf 1117024657037197336) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 134705007206611) (lf 1080987064193646688) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754200477880) (lf 990899676537126980) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3691192343) (lf 954876383787122766) (lf 9002839868166017318962) (lf 3691192343)) (node (lf 66524816023593) (lf 8855446054063609479208) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369941) (lf 1004413776973873164) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 6936606350433440595976) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 7600842263873569800208) (lf 9003002007648207601732) (lf 1269903)) (node (lf 1153027620231119008) (lf 963875879145439284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781927) (lf 909832139229970470) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 9002776796880513089548) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 9002839851673342902292) (lf 1409392645)) (node (lf 4093992973) (lf 119852807651352) (lf 4093992973) (lf 4093992973)) (node (lf 16175079569) (lf 1008911877969543232) (lf 16175079569) (lf 16175079569)) (node (lf 68727329415253) (lf 97863514972210) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5301985295) (lf 1080959579020197934) (lf 846774590507466800) (lf 5301985295)) (node (lf 3557187605) (lf 963862685005807656) (lf 3557187605) (lf 3557187605)) (node (lf 5839151175) (lf 860285394489851912) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672658419804) (lf 990900782491205702) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 1117010366271782998) (lf 1098976173398753330) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 8264961095818015064110) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321697) (lf 860280997248581652) (lf 6510321697) (lf 6510321697)) (node (lf 3490065) (lf 846751500763267080) (lf 3490065) (lf 3490065))) (node (node (lf 1581217) (lf 8264961079325340647440) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 116556554731572) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1004400584847409194) (lf 15906726059) (lf 15906726059)) (node (lf 3408207) (lf 7748434228663000907788) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764852231) (lf 1116982327450206224) (lf 9002956945263654748180) (lf 4764852231)) (node (lf 26941189316623) (lf 1080966172666970136) (lf 26941189316623) (lf 26941189316623)) (node (lf 120410819158163) (lf 1117005965608026190) (lf 120410819158163) (lf 120410819158163)) (node (lf 136355885498580) (lf 101162049855544) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10035244966473436872712) (lf 136352529055796) (lf 103361072824368) (lf 10035244966473436872712)) (node (lf 101717107957927) (lf 8264979106917989695528) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272537) (lf 1004418174752014344) (lf 6510272537) (lf 6510272537)) (node (lf 2105567) (lf 122609103339594) (lf 2105567) (lf 2105567))) (node (node (lf 12684894357) (lf 136350381604984) (lf 8707773031077955321912) (lf 12684894357)) (node (lf 1548349) (lf 9150512897748741242926) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 891817739512496148) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 882780300735184904) (lf 3227943) (lf 3227943))) (node (node (lf 96218610196615) (lf 9150512881256066826256) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 16108069098) (lf 122606955855914) (lf 16108069098) (lf 16108069098)) (node (lf 3359067) (lf 8707709956493916209164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061023700435124228) (lf 119859854393368) (lf 9002893904764476096550) (lf 9740061023700435124228)) (node (lf 7583703087) (lf 1008922871206674456) (lf 7583703087) (lf 7583703087)) (node (lf 64327672045651) (lf 8855419057754612645974) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 105015977771068) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 963877535123947578) (lf 111057654333488) (lf 14161207443)) (node (lf 35737953558581) (lf 927833890537193512) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 860280996711710732) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 120959097700444) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 6420223621556246741008) (lf 8707854098070271393852) (lf 270359)) (node (lf 1581247) (lf 1116988373421981742) (lf 1581247) (lf 1581247)) (node (lf 893029) (lf 1062972117538930708) (lf 893029) (lf 893029)) (node (lf 3522871) (lf 9002677717688710758412) (lf 3522871) (lf 3522871))) (node (node (lf 57727649128487) (lf 1008885489690476560) (lf 57727649128487) (lf 57727649128487)) (node (lf 7315480645) (lf 864793391358541882) (lf 7315480645) (lf 7315480645)) (node (lf 16040911055) (lf 108864469516336) (lf 16040911055) (lf 16040911055)) (node (lf 3342691) (lf 9003074034455920082956) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 81370840170516) (lf 1597575)) (node (lf 129204361715851) (lf 864786790262095896) (lf 129204361715851) (lf 129204361715851)) (node (lf 13893197967) (lf 954868682440998976) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 846774592856358962) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 1116999921246863400) (lf 8707709972986590625834) (lf 13624369291)) (node (lf 11289920815357093109778) (lf 6862972514117985091624) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 134704470319253) (lf 630578720997998600) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 122608700686404) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 8707709977384637136946) (lf 14429642899)) (node (lf 136902151184567) (lf 1080956277868068904) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 1004423672578670604) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 8707493781512778776584) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 9150368766067990708240) (lf 8707773038774536716358) (lf 1564823)) (node (lf 614467) (lf 1116998268757737524) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 990896932522786854) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211591) (lf 882782497342357516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 89619861536784) (lf 7305793440084505690132) (lf 4630683653)) (node (lf 401421) (lf 8321925144) (lf 401421) (lf 401421)) (node (lf 63228026216531) (lf 8265096221399022469198) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867061) (lf 1062972119552196658) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 102265520603188) (lf 97863514603568) (lf 13892722831)) (node (lf 3825639445) (lf 1116985074618105896) (lf 3825639445) (lf 3825639445)) (node (lf 118211661586583) (lf 860290892048072712) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 108858631249990) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1794203) (lf 1080983770423492698) (lf 8117414170323392626744) (lf 1794203)) (node (lf 103916399648923) (lf 8264979110216524578862) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 81370236190740) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 74773770403848) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 8264979093723850162192) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 117656066375732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 882798991828877354) (lf 16846250155) (lf 16846250155)) (node (lf 3539279) (lf 7231952416195958210572) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208302727) (lf 107213658325016) (lf 6936741474914936373286) (lf 11208302727)) (node (lf 96218744414351) (lf 963875879145439256) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 9150548947436481200212) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 882810542942093372) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 878304194132918326) (lf 909834881834975280) (lf 9731940489)) (node (lf 135802102669479) (lf 7600923341861002149928) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120868889) (lf 105012488110088) (lf 8120868889) (lf 8120868889)) (node (lf 2056415) (lf 1098989372571549770) (lf 2056415) (lf 2056415))) (node (node (lf 14832607393) (lf 79168327057424) (lf 7305793462074738245692) (lf 14832607393)) (node (lf 68723570860085) (lf 9150539919346505515054) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925315) (lf 1004413777510744084) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 990866691792273416) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 8855391997673941401616) (lf 100617059360903) (lf 100617059360903)) (node (lf 7181393995) (lf 864791192335286326) (lf 7181393995) (lf 7181393995)) (node (lf 7584211051) (lf 1098983323848310826) (lf 7584211051) (lf 7584211051)) (node (lf 3318163) (lf 7748515293456293724172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907719) (lf 131954482479128) (lf 846770192460939306) (lf 9731907719)) (node (lf 62126769446959) (lf 981902372551442456) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135158293) (lf 9150593984532266614870) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131113) (lf 1062972120223285308) (lf 8121131113) (lf 8121131113))) (node (node (lf 7748434236364146507923) (lf 1116999922454822970) (lf 115455700910128) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 8855392010868080934952) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191345281055680184474) (lf 860285394758287372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 1062972122370768988) (lf 8658034753) (lf 8658034753))) (node (node (lf 221199) (lf 7084306408210998558736) (lf 9003074060844199149628) (lf 221199)) (node (lf 1581121) (lf 1080963973643681844) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 105014500917286) (lf 16443613413) (lf 16443613413)) (node (lf 3506491) (lf 747674510937079820) (lf 3506491) (lf 3506491))) (node (node (lf 7046832169) (lf 783718697226534936) (lf 7046832169) (lf 7046832169)) (node (lf 7315480589) (lf 8855392020763685584954) (lf 7315480589) (lf 7315480589)) (node (lf 1974385) (lf 122609103093808) (lf 1974385) (lf 1974385)) (node (lf 3309929) (lf 9002758786880050085908) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 8117333085738890510356) (lf 155655)) (node (lf 57727649128457) (lf 927833887449874456) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495254456089526340) (lf 9150666026733141884986) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 13577312605488510992432) (lf 122610311200816) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 756683911430455428) (lf 783718705078321192) (lf 1098971775351783466) (lf 756683911430455428)) (node (lf 4362477585) (lf 1008926169741606936) (lf 4362477585) (lf 4362477585)) (node (lf 5704818709) (lf 8855446081551400173658) (lf 5704818709) (lf 5704818709)) (node (lf 113643749955258445950943288) (lf 1004411581708681284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980840614172431630340) (lf 981891934036115520) (lf 1098999263142838320) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 8855401018067335692328) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321755) (lf 882810539720867852) (lf 6510321755) (lf 6510321755)) (node (lf 17249018081) (lf 129757338239080) (lf 17249018081) (lf 17249018081))) (node (node (lf 86441664369572614215221262) (lf 8855193839290336739344) (lf 8117477227315245695044) (lf 86441664369572614215221262)) (node (lf 96718788228421268019740704) (lf 963872580610506804) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274567) (lf 1004403883113906214) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 6936741460621285212172) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7305712375291212873748) (lf 1597587)) (node (lf 8633913991695749628042) (lf 1080959575597105176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1974479) (lf 963875881695756352) (lf 1974479) (lf 1974479)) (node (lf 16577880243) (lf 891817741525762098) (lf 16577880243) (lf 16577880243))) (node (node (lf 106501) (lf 837765199141748782) (lf 8707755008982864412714) (lf 106501)) (node (lf 1089973376620322978) (lf 9150368779262130241576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269653364932) (lf 860278797419986952) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846250171) (lf 1099000917779185732) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214797333) (lf 1080980471888609364) (lf 7453376416366379712562) (lf 2214797333)) (node (lf 136352328261814) (lf 954858784151732270) (lf 136352328261814) (lf 136352328261814)) (node (lf 778327) (lf 1062926485121916940) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 747672308155727880) (lf 3260681) (lf 3260681))) (node (node (lf 2214797329) (lf 963849490866274320) (lf 9003074068540780544074) (lf 2214797329)) (node (lf 1728707) (lf 1080977167783411764) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1062954526560845862) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 76972793659404) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 107212047810576) (lf 9002893894868871446548) (lf 10000375941)) (node (lf 499725) (lf 1080963973643681816) (lf 499725) (lf 499725)) (node (lf 102158438002440724053245970) (lf 9150548944137946316878) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434528969722038816768052) (lf 891817741928415288) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 119857706909748) (lf 909828284765110320) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 8264961092519480180776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 891817738707189768) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 1098987173548294214) (lf 1007727) (lf 1007727))) (node (node (lf 10403094669) (lf 1117015863829921888) (lf 7453367412465659838520) (lf 10403094669)) (node (lf 102816351084699) (lf 8043645202929371578414) (lf 102816351084699) (lf 102816351084699)) (node (lf 13060808272824844976194) (lf 860288693830090772) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3178789) (lf 828737105206640648) (lf 3178789) (lf 3178789))) (node (node (lf 1315106070263562244) (lf 8043645186436697161744) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 127008023109831) (lf 1080987063388209204) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 909832139498405930) (lf 8389533805) (lf 8389533805)) (node (lf 3342675) (lf 8707691942095406694412) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355901063) (lf 107214597963800) (lf 1098969576328527910) (lf 13355901063)) (node (lf 1071961176664260774) (lf 105561438289944) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 8855446078252865290324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 1004411581171810364) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 981891933365026870) (lf 1098986069003108400) (lf 5570207763)) (node (lf 135801968320663) (lf 8855301938875533361192) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1062972116733624328) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 115461539561554) (lf 1958111) (lf 1958111))) (node (node (lf 846764701211852940) (lf 954842291477086224) (lf 9002893916859104002108) (lf 846764701211852940)) (node (lf 8389107765) (lf 8265123225404600696878) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 990873288258060308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 666609713886167052) (lf 3309875) (lf 3309875))) (node (node (lf 8486322021408760414342) (lf 9150548910053085855760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314768011) (lf 8855446061760190873654) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 122607894986800) (lf 7449731119) (lf 7449731119)) (node (lf 3490145) (lf 7748542315054057996300) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 828743699055116308) (lf 1138821)) (node (lf 11342758024) (lf 1008898681950502936) (lf 11342758024) (lf 11342758024)) (node (lf 61028197556295) (lf 9150512907644345892928) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194349) (lf 129755190755376) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 963862690173468712) (lf 6936804527508742930474) (lf 9597722763)) (node (lf 62126769446953) (lf 1080987063388209176) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045589) (lf 1080983765658763354) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315284664) (lf 945863686705791044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295408773) (lf 1116999922857476160) (lf 6936804531906789441586) (lf 14295408773)) (node (lf 66524279119913) (lf 8855419032465845207080) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321749) (lf 891789698409218060) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 1099008066416705644) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564833) (lf 6715398548333900709904) (lf 9002956971651933814852) (lf 1564833)) (node (lf 1153027620231151800) (lf 102262903357492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 1004410480183771174) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 8117333081340843999244) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 9002812830075578630164) (lf 1409359877)) (node (lf 499755) (lf 105557411659800) (lf 499755) (lf 499755)) (node (lf 1974497) (lf 981890280205271104) (lf 1974497) (lf 1974497)) (node (lf 9224480056519836713138) (lf 1004418177570586674) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 963877534318641198) (lf 9003001993354556440618) (lf 1171471)) (node (lf 3825639475) (lf 864783491727261736) (lf 3825639475) (lf 3825639475)) (node (lf 9003002017000365523092) (lf 105012487651336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366077) (lf 945864786217418822) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825475609) (lf 1008923975214694486) (lf 9002956961756329164850) (lf 3825475609)) (node (lf 1531963) (lf 1116988373152989230) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 860278798225293332) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 8707628889501600137224) (lf 3408145) (lf 3408145))) (node (node (lf 6509830161) (lf 79173159125008) (lf 1099008059235991656) (lf 6509830161)) (node (lf 15369674949) (lf 981901273039798324) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 105014769352746) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 6936777489418304241676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1105927) (lf 963877532305375248) (lf 8707773011286746021908) (lf 1105927)) (node (lf 11068532865974057385996) (lf 954865381221548056) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 133605092925651) (lf 981897976786665550) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641205973) (lf 1004418177973239864) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035172900632860393480) (lf 131952334995508) (lf 1098979471933243440) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 7084387486198430908456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120885333) (lf 1004413776705437704) (lf 8120885333) (lf 8120885333)) (node (lf 2105595) (lf 990902975072010314) (lf 2105595) (lf 2105595))) (node (node (lf 14832328845) (lf 1117024659922944112) (lf 7453376419664914595896) (lf 14832328845)) (node (lf 9224227824150620029082) (lf 864786794288775214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 882810540257738772) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 8707709954294892953608) (lf 3326245) (lf 3326245))) (node (node (lf 10847144907794660253702) (lf 864770301614358544) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1630345) (lf 131949717749812) (lf 1630345) (lf 1630345)) (node (lf 131957302051044) (lf 1004418177033715754) (lf 131957302051044) (lf 131957302051044)) (node (lf 3277145) (lf 7453331359479384997900) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13745036271621) (lf 116561319460888) (lf 7231970444888118886438) (lf 13745036271621)) (node (lf 3288719401) (lf 1117005965339246616) (lf 3288719401) (lf 3288719401)) (node (lf 7852433491) (lf 1080980467123880020) (lf 7852433491) (lf 7852433491)) (node (lf 16577880247) (lf 1004418178241675324) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 100066497888310) (lf 108858631045168) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 8265069178910537269288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 1004384090159480844) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105473) (lf 1062972121699680338) (lf 2105473) (lf 2105473))) (node (node (lf 990895282450497676) (lf 1080943082922508304) (lf 8707773033276978577468) (lf 990895282450497676)) (node (lf 516155) (lf 1008901982364893230) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 122605479460884) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 7453151215494289850380) (lf 3408183) (lf 3408183))) (node (node (lf 3825541159) (lf 981863891926204432) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173196812426) (lf 1116992771468492854) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 107764957872176) (lf 16175194287) (lf 16175194287)) (node (lf 3195235) (lf 990868890815528972) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 909808493555744788) (lf 1138823)) (node (lf 3959808043) (lf 95661001654296) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879339913230) (lf 8265096213702441074752) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 134155384815664) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 1008913530189774888) (lf 7305757423382114566186) (lf 11476787339)) (node (lf 1466419) (lf 131949717749784) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 1117015861212676192) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200461496) (lf 1004423676336767044) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3691175955) (lf 963883583041880142) (lf 7231970451485188653106) (lf 3691175955)) (node (lf 66524816023577) (lf 9150593959243499175976) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861204) (lf 945860934504169484) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3219847) (lf 7231754255613330292744) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 7822203192758487072784) (lf 1062957271447568452) (lf 1564827)) (node (lf 1597507) (lf 981890277923356724) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1004413778718703654) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 801717702841729036) (lf 3293509) (lf 3293509)))) (node (node (node (lf 106501) (lf 3473791) (lf 7231970434992514236436) (lf 106501)) (node (lf 7315365931) (lf 123151745187864) (lf 7315365931) (lf 7315365931)) (node (lf 131956429406352) (lf 9150666030031676768320) (lf 131956429406352) (lf 131956429406352)) (node (lf 68727329415221) (lf 122607492726834) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956875) (lf 1116988376039227438) (lf 882803388063301680) (lf 9731956875)) (node (lf 7852171315) (lf 981877083783725096) (lf 7852171315) (lf 7852171315)) (node (lf 7986667591) (lf 801715506838388744) (lf 7986667591) (lf 7986667591)) (node (lf 114852675792889672658419772) (lf 990900776048754758) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269907) (lf 1117010368419266646) (lf 9003074055346641010738) (lf 1269907)) (node (lf 94905178124558541550665754) (lf 8855256906177794457646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 765693306889125908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 882780298319101960) (lf 3522833) (lf 3522833))) (node (node (lf 1843361) (lf 8855256889685120040976) (lf 1843361) (lf 1843361)) (node (lf 12027736550504854511682) (lf 981902372551442484) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 860288695306485802) (lf 16040943819) (lf 16040943819)) (node (lf 3440975) (lf 8707664920497642422284) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 1116999919636250640) (lf 8707854076080038838292) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 1116994970222805016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 133604958691475) (lf 8043744303011894837332) (lf 133604958691475) (lf 133604958691475)) (node (lf 1117027414004498644) (lf 1062954527768805432) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035244966473436856328) (lf 10939760692) (lf 1062952873400696880) (lf 10035244966473436856328)) (node (lf 101717107957911) (lf 8855274917277769089064) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885273) (lf 990896930509520904) (lf 8120885273) (lf 8120885273)) (node (lf 2105535) (lf 1062960575552520266) (lf 2105535) (lf 2105535))) (node (node (lf 14832378005) (lf 136352529088632) (lf 8707854095871248138296) (lf 14832378005)) (node (lf 4362575931) (lf 927837189072076846) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 891794096455729172) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 8707745983091911983112) (lf 3309863) (lf 3309863))) (node (node (lf 127005338443943) (lf 7896161305839299887120) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 8265006136212335362102) (lf 6107553867) (lf 6107553867)) (node (lf 15906717924) (lf 1062954526829281322) (lf 15906717924) (lf 15906717924)) (node (lf 3391835) (lf 9002857861673805905932) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740061028098481635332) (lf 123156241842200) (lf 9002956955159259398182) (lf 9740061028098481635332)) (node (lf 35737416622121) (lf 1080980466318344216) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995624981) (lf 9150566962934502342742) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 103361073111100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 1008913531397734458) (lf 1062960569982206000) (lf 12013756563)) (node (lf 31339772813337) (lf 7896161319033439420456) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 105012756086796) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067521) (lf 120953259155548) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 756683905725431824) (lf 9003002003250161090620) (lf 270351)) (node (lf 1564859) (lf 864791188308672564) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1098983322371915796) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 747674507178983436) (lf 3359035) (lf 3359035))) (node (node (lf 57727112241161) (lf 9150666003643397701648) (lf 57727112241161) (lf 57727112241161)) (node (lf 5033730061) (lf 8265069188806141919290) (lf 5033730061) (lf 5033730061)) (node (lf 16040911023) (lf 108858027065392) (lf 16040911023) (lf 16040911023)) (node (lf 3178857) (lf 747678905225494548) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1062930883168043028) (lf 1204363)) (node (lf 837765199679471754) (lf 954858784151683096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714439) (lf 8043744292016778559552) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 1004406082942500914) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 92369916493864) (lf 9002857878166480322602) (lf 13624500363)) (node (lf 102816619585683) (lf 7084333443002902364200) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206597) (lf 1004379691844468744) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255135803) (lf 1062957277017636932) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 113262784905294) (lf 9002857882564526833714) (lf 12282159239)) (node (lf 136901614297257) (lf 1116985074887098408) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101305045) (lf 105012756545548) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 666607514862911496) (lf 3326211) (lf 3326211))) (node (node (lf 1826967) (lf 783705508321542160) (lf 945866979402203210) (lf 1826967)) (node (lf 680003) (lf 105561438289972) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 1004423674323501094) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227975) (lf 891789696731316236) (lf 3227975) (lf 3227975)))) (node (node (node (lf 565253) (lf 107212047581200) (lf 7453367392674450538516) (lf 565253)) (node (lf 892977) (lf 864791188308672536) (lf 892977) (lf 892977)) (node (lf 50033618214931) (lf 8855392031758801862734) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305913909) (lf 1098983324385181746) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 107215269134388) (lf 1062947375842476080) (lf 11745222795)) (node (lf 7852204085) (lf 92367298658344) (lf 7852204085) (lf 7852204085)) (node (lf 135804116164759) (lf 1004406080123928584) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792886373586534460) (lf 122608834904134) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 1117012567442522202) (lf 846777891995222072) (lf 12550627475)) (node (lf 138001394393267) (lf 8855274920576303972398) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 122605479002132) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 1062924286098276360) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 8855274904083629555728) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 1008926169741606964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 1004410480452206634) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 7305739392490930634764) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 95668450738200) (lf 846767993437683750) (lf 13355786375)) (node (lf 131403384971431) (lf 981890277923356696) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 963886876812034132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 882808887433527356) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 878307492667850806) (lf 945863679390810160) (lf 10805715085)) (node (lf 135802102669463) (lf 7822284270745919422504) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967193) (lf 74773770788872) (lf 8120967193) (lf 8120967193)) (node (lf 2056383) (lf 1099000918181838922) (lf 2056383) (lf 2056383))) (node (node (lf 12684796045) (lf 819734300642705424) (lf 7453367414664683094076) (lf 12684796045)) (node (lf 8389107771) (lf 954858786836348974) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 945860935041040404) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 8707854069482969071624) (lf 3457327) (lf 3457327))) (node (node (lf 127005875364007) (lf 9150539902853831098384) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 8265069186607118663734) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211047) (lf 1098971775352168490) (lf 7584211047) (lf 7584211047)) (node (lf 3375457) (lf 8117450174931155845132) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342520455) (lf 136350381572120) (lf 882798990016774186) (lf 11342520455)) (node (lf 62125695688721) (lf 1008923970718318616) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820741) (lf 1008923972597448790) (lf 6241820741) (lf 6241820741)) (node (lf 66528306077753) (lf 1098983325056270396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 102265521143866) (lf 1062964968028782640) (lf 1220629)) (node (lf 66524816023607) (lf 9150539916047970631720) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675162) (lf 1004400582834143244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969249) (lf 1098999268176199772) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 7822176171160722800656) (lf 7453376426261984362564) (lf 778267)) (node (lf 96716463925156082222497824) (lf 1116992771199516724) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906676933) (lf 122606686961702) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 8707610877302113878028) (lf 3522875) (lf 3522875))) (node (node (lf 3825541129) (lf 92362466721816) (lf 3825541129) (lf 3825541129)) (node (lf 7315628101) (lf 8265105217603160948794) (lf 7315628101) (lf 7315628101)) (node (lf 62129856946281) (lf 115461539381296) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342697) (lf 765693303735009300) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 8707628896098669903892) (lf 155659)) (node (lf 57728185999369) (lf 954855485616750616) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495254456089526284) (lf 7822347334334842257472) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 13577380161132323242032) (lf 12818645040) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 2885787659) (lf 107213658423336) (lf 6936777505910978658346) (lf 2885787659)) (node (lf 7583834161) (lf 1080983764853276696) (lf 7583834161) (lf 7583834161)) (node (lf 7852433429) (lf 9150593986731289870426) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554745) (lf 909834889686761540) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981059645083369476) (lf 1008911880586788928) (lf 129749620686896) (lf 10182981059645083369476)) (node (lf 35737953542169) (lf 9150548923247225389096) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057755) (lf 882782499154460684) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018049) (lf 134153237332072) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319067) (lf 9150341744470226436112) (lf 8707773037675025088580) (lf 1319067)) (node (lf 106115557171361) (lf 1008908577555300404) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274535) (lf 860290894061338662) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 7231889365801174908940) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7748434233061047418900) (lf 7158066364012550996100)) (node (lf 401451) (lf 1116988373152940056) (lf 401451) (lf 401451)) (node (lf 1695889) (lf 8265123235300205346880) (lf 1695889) (lf 1695889)) (node (lf 16846315731) (lf 1004411580500721714) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940491) (lf 864786796906020910) (lf 8707773023381373927466) (lf 9731940491)) (node (lf 1089971177395601554) (lf 783718702461075496) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990909030104334484) (lf 1004393985495842824) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846119099) (lf 909835989198389318) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 1117009268907638868) (lf 9002902918560800620594) (lf 31337759285257)) (node (lf 136351858475176) (lf 963865983540690990) (lf 136351858475176) (lf 136351858475176)) (node (lf 778319) (lf 1062972117002059788) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 747672311913824264) (lf 3293449) (lf 3293449))) (node (node (lf 4362346521) (lf 1008885487811067920) (lf 9003002015344788996178) (lf 4362346521)) (node (lf 1613893) (lf 1117005965339246644) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 1062972118746890278) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 1062926485121531916) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 878301992559493136) (lf 7453376399873705295892) (lf 13221601413)) (node (lf 892989) (lf 1116992771199516696) (lf 892989) (lf 892989)) (node (lf 102158438020455122562727954) (lf 8265123242996786741326) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676543674628493180980) (lf 1004411580903374904) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7600842263877932630150) (lf 119859854393396) (lf 990893079265738800) (lf 7600842263877932630150)) (node (lf 1499191) (lf 8855256902879259574312) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 891787499385962504) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007711) (lf 1099000917913403462) (lf 1007711) (lf 1007711))) (node (node (lf 12684845205) (lf 1117015865977405536) (lf 7748515317645549535288) (lf 12684845205)) (node (lf 138001260109995) (lf 8265006131814288850990) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 828743701672427540) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 8707691939896383438856) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1117015860944044084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 909820589593149482) (lf 8389533805) (lf 8389533805)) (node (lf 3539287) (lf 9002839847275296391180) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13356032135) (lf 107214866432024) (lf 7231925408891845099558) (lf 13356032135)) (node (lf 1071961176664260750) (lf 963883575726948376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 9150593983432754987092) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 909830485197799484) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 1008913531129298998) (lf 909835981346619440) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 9150449844055423057960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 1098983321566609416) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 115455701016658) (lf 1958079) (lf 1958079))) (node (node (lf 990879889287708812) (lf 963849490866044944) (lf 7453376421863937851452) (lf 990879889287708812)) (node (lf 12953559227) (lf 9150566940944269787182) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 1004423673115541524) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 6567707499954620760076) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707295297670) (lf 963849493416689680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 9150593966940080570422) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 105015977410608) (lf 16175194347) (lf 16175194347)) (node (lf 3514795) (lf 8117477196528920117260) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 846758097833033748) (lf 1204357)) (node (lf 101166412513416) (lf 1080956277062172696) (lf 101166412513416) (lf 101166412513416)) (node (lf 12322920488879339946054) (lf 927847084676726848) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248952557) (lf 129757338239024) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403029131) (lf 963877533915988008) (lf 8707691958588081111082) (lf 10403029131)) (node (lf 62125695639569) (lf 1117015860944044056) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135043605) (lf 1117012562677792858) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 945863680263340100) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558232961156) (lf 105564056027200) (lf 7231952437086679138354) (lf 116558232961156)) (node (lf 66524279119897) (lf 9150566937645734903848) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057749) (lf 1004411577950584844) (lf 68725987057749) (lf 68725987057749)) (node (lf 1157561459784024256) (lf 5460866824533992112136) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1826977) (lf 6862972500923845558288) (lf 990899677141106756) (lf 1826977)) (node (lf 9445602264933595545760) (lf 927847081589604404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 891817740720455718) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 765688909446594572) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73733) (lf 3359103) (lf 6936804515414115024916) (lf 73733)) (node (lf 352269) (lf 116553870114840) (lf 352269) (lf 352269)) (node (lf 1843345) (lf 8855446067257749012544) (lf 1843345) (lf 1843345)) (node (lf 2007157) (lf 1004423675128807474) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 1008901984982138926) (lf 1062942977796407338) (lf 3154255887)) (node (lf 31339638579221) (lf 927833887449972776) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 74773166424072) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329235005) (lf 945864779774967878) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825410057) (lf 1008923977362178134) (lf 8707854092572713254962) (lf 3825410057)) (node (lf 33539064487979) (lf 95665833541678) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 747678908379611156) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 801715503818473480) (lf 3440913) (lf 3440913))) (node (node (lf 6510092321) (lf 7084369458605781860368) (lf 6510092321) (lf 6510092321)) (node (lf 14295801989) (lf 1008922871206674484) (lf 14295801989) (lf 14295801989)) (node (lf 16846266603) (lf 122606955397162) (lf 16846266603) (lf 16846266603)) (node (lf 3490125) (lf 7305712370893166362636) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617319431) (lf 981891930814890000) (lf 8117513229723985657876) (lf 2617319431)) (node (lf 1433647) (lf 963872580610506776) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 8855446074954330406990) (lf 118211795902611) (lf 118211795902611)) (node (lf 1117027414004498644) (lf 990896933730746424) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035244958226898321416) (lf 131954482479156) (lf 882808885621522480) (lf 10035244958226898321416)) (node (lf 93696104730989123407757334) (lf 7822257249148155150376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167513) (lf 945860934235734024) (lf 5839167513) (lf 5839167513)) (node (lf 2105591) (lf 1004423676739420234) (lf 2105591) (lf 2105591))) (node (node (lf 14832607387) (lf 1117024662070427760) (lf 7748542339243313807416) (lf 14832607387)) (node (lf 9224227824150619963546) (lf 7822347324439237607470) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 882786897200971796) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 7453367386077380771848) (lf 3162407) (lf 3162407))) (node (node (lf 10847144912192706764806) (lf 7822347307946563190800) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1613961) (lf 136347764326452) (lf 1613961) (lf 1613961)) (node (lf 131957302051044) (lf 1004423674591936554) (lf 131957302051044) (lf 131957302051044)) (node (lf 3293529) (lf 7748479264659274694668) (lf 3293529) (lf 3293529)))) (node (node (node (lf 22541666230281) (lf 117658683621400) (lf 8707709970787567370278) (lf 22541666230281)) (node (lf 4362477615) (lf 113258019799064) (lf 4362477615) (lf 4362477615)) (node (lf 5704933397) (lf 1117009264142909524) (lf 5704933397) (lf 5704933397)) (node (lf 16577781975) (lf 990895278490615868) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 864793393975787578) (lf 1062958370958917680) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8855364989270316662824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 860278797688422412) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 1098993770618060882) (lf 8658067577) (lf 8658067577))) (node (node (lf 990895282853150860) (lf 1116971880478343184) (lf 9002920938456868274236) (lf 990895282853150860)) (node (lf 516151) (lf 9150666020136072118318) (lf 516151) (lf 516151)) (node (lf 860261) (lf 1062954525352886292) (lf 860261) (lf 860261)) (node (lf 3424567) (lf 7748299120674179547148) (lf 3424567) (lf 3424567))) (node (node (lf 2751782921) (lf 8855446040869469945872) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478159274122) (lf 7600923351756606799930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 107758515421232) (lf 16040943823) (lf 16040943823)) (node (lf 3260771) (lf 8707854071681992327180) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 945837291111579668) (lf 1204359)) (node (lf 32438747488267) (lf 819750793317302296) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893198023) (lf 8855392024062220468288) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 860288695843356722) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 1080956280485314600) (lf 7748479281151949111338) (lf 13624270987)) (node (lf 32439284441139) (lf 136347764326424) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319301) (lf 1117024657305698416) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056315) (lf 107764958167108) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 1008919579315667022) (lf 7453331380370105925682) (lf 5838921751)) (node (lf 66524279021593) (lf 1008898683830009896) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890978005) (lf 1004418175020449804) (lf 123709890978005) (lf 123709890978005)) (node (lf 3285391) (lf 7453115184498247565320) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 8264925050528321617936) (lf 1098986069003403332) (lf 1826971)) (node (lf 565315) (lf 1008911876090232884) (lf 565315) (lf 565315)) (node (lf 1108016365720617126) (lf 945860936248999974) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342661) (lf 828739301008605196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 8707709960891962720276) (lf 4630618117)) (node (lf 7315218445) (lf 131948911951896) (lf 7315218445) (lf 7315218445)) (node (lf 1728595) (lf 1080969472007602240) (lf 1728595) (lf 1728595)) (node (lf 64329148440629) (lf 1062954527366152242) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9731956871) (lf 1116999921649516590) (lf 909824986230177840) (lf 9731956871)) (node (lf 64324987412501) (lf 1008898681950601256) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038389123694614) (lf 1004400582565707784) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672658288700) (lf 1004423676470984774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269899) (lf 117660831416406) (lf 7231970454783723536440) (lf 1269899)) (node (lf 94905178124558541550600218) (lf 9150404811357684154414) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 1004396185324437524) (lf 15101304993) (lf 15101304993)) (node (lf 3178773) (lf 909801896485978120) (lf 3178773) (lf 3178773))) (node (node (lf 12953329809) (lf 9150404794865009737744) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 1008923970718318644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 860290894329774122) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 9002812825677532119052) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 107212048400400) (lf 1098959680724336660) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 927847081589604376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361377491) (lf 8265105231896812109908) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706416615636) (lf 1098983324787834936) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 9731956877) (lf 13087244340) (lf 1098981670956531760) (lf 9731956877)) (node (lf 135802102669491) (lf 9150422822457658785832) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967253) (lf 990866691188293640) (lf 8120967253) (lf 8120967253)) (node (lf 2056439) (lf 1062960569982378058) (lf 2056439) (lf 2056439))) (node (node (lf 12684894349) (lf 756683904919994384) (lf 1062950674377801784) (lf 12684894349)) (node (lf 68723839311931) (lf 8265096203806836424750) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892515) (lf 1004411578487455764) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 8117477194329896861704) (lf 3326247) (lf 3326247))) (node (node (lf 100616656707719) (lf 8043735258429244735504) (lf 100616656707719) (lf 100616656707719)) (node (lf 7181295691) (lf 8855301946572114755638) (lf 7181295691) (lf 7181295691)) (node (lf 16108069092) (lf 1062942977796333610) (lf 16108069092) (lf 16108069092)) (node (lf 3490139) (lf 7305793435686459179020) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740061028098951421956) (lf 123158389325848) (lf 1062940778773151782) (lf 9740061028098951421956)) (node (lf 26941189333009) (lf 1117009263874179096) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135158341) (lf 981902374833176662) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 122608163815484) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1080966176089964602) (lf 1098989367538040880) (lf 14161240211)) (node (lf 66524279136309) (lf 8043735271623384268840) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 76972189679628) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 122610311299164) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 6715371526736136437776) (lf 1062952873401057340) (lf 778273)) (node (lf 1564855) (lf 963870381587218484) (lf 1564855) (lf 1564855)) (node (lf 958565) (lf 1099000914557960212) (lf 958565) (lf 958565)) (node (lf 3391803) (lf 6567788564747913576460) (lf 3391803) (lf 3391803))) (node (node (lf 3825606697) (lf 1080943083728535568) (lf 3825606697) (lf 3825606697)) (node (lf 7315628107) (lf 927843786141843514) (lf 7315628107) (lf 7315628107)) (node (lf 16040714415) (lf 122608834625584) (lf 16040714415) (lf 16040714415)) (node (lf 3211625) (lf 7231871355800711905300) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1098959680723877908) (lf 1335435)) (node (lf 1053944579064422562) (lf 963865983540641816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893165199) (lf 8265105220901695832128) (lf 13893165199) (lf 13893165199)) (node (lf 16443662547) (lf 882810542271004722) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 95668450787374) (lf 8117450191423830261802) (lf 1155085)) (node (lf 133603213631667) (lf 7822203205952626606120) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330671253) (lf 860268901815189512) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 1062957271447494724) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 963886881576763476) (lf 7305793456577180106802) (lf 14429642887)) (node (lf 136902151184553) (lf 819750793317351470) (lf 136902151184553) (lf 136902151184553)) (node (lf 123160135155924) (lf 76972794044428) (lf 123160135155924) (lf 123160135155924)) (node (lf 3350935) (lf 6567707497755597504520) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 819734300642934800) (lf 8707809069770579001418) (lf 1564815)) (node (lf 1614019) (lf 954876376337989684) (lf 1614019) (lf 1614019)) (node (lf 13282196222757368004648) (lf 105014501376038) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260743) (lf 909804095509233676) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 756694357259911184) (lf 7748515297854340235284) (lf 9463472261)) (node (lf 4094042125) (lf 954863182198259736) (lf 4094042125) (lf 4094042125)) (node (lf 63227757748243) (lf 954876379022393422) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727329300533) (lf 1099000916571226162) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892706443) (lf 113262784528436) (lf 1098976173398310960) (lf 13892706443)) (node (lf 4094074901) (lf 7084369471799921393704) (lf 4094074901) (lf 4094074901)) (node (lf 135804116066455) (lf 882810539452432392) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056887) (lf 1062958376529264710) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 119859854671962) (lf 8707709980683172020280) (lf 12550627467)) (node (lf 103916399583387) (lf 9150422825756193669166) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 860285395295158292) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 8117369107938839773192) (lf 3326229) (lf 3326229))) (node (node (lf 1466531) (lf 9150422809263519252496) (lf 1466531) (lf 1466531)) (node (lf 14430101703) (lf 1080983764853276724) (lf 14430101703) (lf 14430101703)) (node (lf 9224444023324234301610) (lf 891817740988891178) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195219) (lf 7453313345080875483148) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208351879) (lf 107214061027352) (lf 882796790993518630) (lf 11208351879)) (node (lf 131403384971407) (lf 1008911876090232856) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 8265123246295321624660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 1004410481660166204) (lf 8121147447) (lf 8121147447))) (node (node (lf 720655664502898824) (lf 927848737836482614) (lf 990899676335603760) (lf 720655664502898824)) (node (lf 100617327796375) (lf 7896071247040891846696) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248956272724) (lf 122604674154504) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023663) (lf 990907379560972370) (lf 2023663) (lf 2023663))) (node (node (lf 14832279693) (lf 837748699420622864) (lf 7748515319844572790844) (lf 14832279693)) (node (lf 4362575925) (lf 8043744282121173909550) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 945837291984273428) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 9003001974662858768392) (lf 3506479) (lf 3506479))) (node (node (lf 6715398561535624495238) (lf 954842294161932304) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 8265096208204882935862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 1099000916034355242) (lf 7584211023) (lf 7584211023)) (node (lf 3408225) (lf 8707745985290935238668) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9731907717) (lf 136352529055768) (lf 990885382684278826) (lf 9731907717)) (node (lf 4362477609) (lf 1080981565829988376) (lf 4362477609) (lf 4362477609)) (node (lf 7852499029) (lf 9150666042126304673878) (lf 7852499029) (lf 7852499029)) (node (lf 8121131065) (lf 1099000917242314812) (lf 8121131065) (lf 8121131065))) (node (node (lf 46732801155093) (lf 927848738507571264) (lf 1098993765584617520) (lf 46732801155093)) (node (lf 31339772715033) (lf 954855488301465640) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 1004403881369075724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 1099000919389798492) (lf 8657969217) (lf 8657969217))) (node (node (lf 778263) (lf 7895963147455695224848) (lf 8707755023276515573828) (lf 778263)) (node (lf 96718788228421268288241712) (lf 100063880069172) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 860285396503117862) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 765688905688498188) (lf 3350935) (lf 3350935))) (node (node (lf 7046897705) (lf 819747494782369816) (lf 7046897705) (lf 7046897705)) (node (lf 6241689613) (lf 9150548933142830039098) (lf 6241689613) (lf 6241689613)) (node (lf 62129722695729) (lf 115455096930352) (lf 62129722695729) (lf 62129722695729)) (node (lf 3285391) (lf 6936741465019331723284) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p37559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x131e29684c6898b14b426242e786ee0b9a175c37705d5473e1ba91ce855706fc15542a5837e0a92154c1bf055108960de8224878f0e841e343eb87460faa1f6c3a307d9118e1d28462898314b426044c38a5a130a1c6c37307190e3e1b9838e87170dcc1c545398a5214e2280c52b0a0113f629584fc89f714ac27d44ff8a5613fa952c3a1256911761d2845ca50b06f494245638ac64a92906c52d241948a60df9228a4270ddc90951e38092478a964c05f03c5099e0ef81e50b1e099a963c263018202e40424ff7a5223fda962c03b07554b0e93983aa8edf206c3b751eda3da0a62960c5ed0c213fee322881187561e544084ff79fee3fea95fc1b307214af639e8810a57715f41d852b980b6019c1e852b78dd609840d152b580ce16541e352b3818202f401343ab872e0eaa838c281050627227fcc46d090e120c81f4461874a11827fbcff71ff2123c8384ff788f611dc7fb52b186f202e49024141828202d40d152af89b6135c2668a7c947b17a42f3856486030c0451e8a0305fa27fa51ec31506062afa180c31706020c4c51e52ad80b6010404252ab8ec61e3a950d04508de463283ac3970076041493983aa88c318ac2304bd997b24a82839c3a5073e12aa7fdcffb20ea11e483952a9a1ca407c23c90fe88c303e423052a7874616f42b252a58aaa006c0f2434d86ea0d32951c05b01092f665ec831105f62b225eccae705fe2f62950ca4714220be4531529f81de118a94ec0130036021294dd295252d4a6600b8084827f0aac0138219027e0d3a94bc05b03c91176295852d08b94a562c9858f0dd54a4e1d280ef08c14a461d28460a51f1614028928d8b3e01d4945c7fb0e4f1f6c3935289815e09621a7c375069d4a1e09c816aa50b16f404e822284d30de4134528386e606cc1c55281a5023e447c2822b1fa53e468d882291f214a067bf8f99046a3e9a93ec56d0b3d3f762fa85f10ac9138e25984e2883b0f4420e83c687271c341c94fd99fb249f47ee83f31fdd49f67ec927d07e23f7a93fc56d075549f61fb8fd99fd23f9c1fe8fd8a4f740340948f3094574724515927b16ea0c545be527b85f60c0c5cd4a2ba39228e451582fd145949e636b86cd0d2549de1fc83f523211e563ed87948e7b1f6c39e52758af61942939c7970e7f1dfc39f527187fa0ffc78d526f8aa2154c354526d8a92152c35451d18b2a4742935c3730e1a06e41c752698e1a06e41c852678bc20dc413e80af04ad499637886990b8a142c35c860724c7208c412880287071bcc1b581af06c60e0a930c5e10b8e181a92fc6f50701497629086fd0a69496e0db8390a4b30e84297852d078d495e094848702091d8e40e8762a4ab03e423242cd86de0b32929c6950f2148de1b59236a4a30e8403080c5078d493e16991d0a49b132c2698a78a497024c1f45249827604dc1f452478a5a175c0138135034549163c0875b90621d6a3d2c6fd0a42177c20a86090f4a1ec20f1c1bb03c5490e04983eaa3a306ec8e8524186e61c1c18d8392a47f0dcc1c9523d81260fb291dc69f08a213f291cc521035e48dc29a87890fcb1f9c3f25237835e0e1291ac04501d6009a919c69d02660cd2918c3750d4a179c375522f8a52147429c522d8a560dd435386eaa45706e41c952298c5603e41535227817205be0db80de82db05b40c3816ea44b0adc24780e3020d488e2b781c4a443162c02a83baa43f01cc391c7470d2b207c39146918d2a1b3c348521d819202aa90dc7130f1d48660a281510345485e19f81a2a42b052c0d152138ce6048417552118c521a9c154520f88f60394083520d8ce60484262520b820e48263a4873b8ffe1cea903c18b031209a436f82eca40b17b41345203847a08ec78d5201874616f404e83ea81d703ac07481a2a3ff12fc33a51ed8ec62074406474fa3da1d3a8fec37904cd47ee29785f7084146fe0df91bea3f31fd42cf51f78bae068a3abd0df07ee436a38fc71f0ead1e863ed87a08f4b20c44004799903a1e92389c7130f3147d633d859ea3e700048f8c587039947be3cc91ed903a1fd23d6c8070f59478e1cf91e28e371e842cf871b0ff51f061fb90de8e2f1c5c3e051eb8b0a0ee23fbc59f0e2b1c543fb51e98b3e14fc321479b8e2a1e6a8f3c3c91f39479633d8fa88ea3207c3a851e38afe128c1d8426386f2098a8f0c81d0e9d477e2c3859ea3bb03548edc7e30e63201c39845d78236047c01345d38bae15242e951d9823a0464013439186e60e428ebc0af04f2034a8eac5cb23a7028c20351d180ce07928e7c36703660e420c0c18102f61a6c19b86b9239b1dd44188820a3970dac1c1465981da0a9a329c6590a96194a8e4d1c923960c3c17b8a3ca39747245ec82f514c5472618482f3060e291a8e3d1c51efe092484151c5847a08ec1138f90a387092411e8fa8a383136426b84cb150146fe0768621054d45460c4819102d545168a2914907ea45428a2c3f907fe45128a9d1bf22a610048a251bf87f60fd48a5515d880245728ddc2d3064946de8dd91bf236d3eb67d682b51fa946fe15e82ad223946ee15c91baa3730ae48dc51bd8daa1b3409c834ca36f46dc8ddc2c10562444a8dcc2c1219946de88682b5228146d602f8063034546ce02383b0a09f11ac23e904e9e1f00bc01c80351e1d46c61258241046a3dfa8d7c1af0701) (ReplayFast.packedGroup 6 0x4d06350834d0c4b189437552a1836649fe3858390a48b179412b4235978e26ac4058bcb046a491421a85f7018a47f49a08091015600a493f8511179d49fe2e486fd256a49fc3ef87e30f56201420486070c0a08042bc85dd038a4a8493e5341979617242e98fa6a50f06cc94352f98b3e4a8638a874694730bc40e381d116fa28e408982ce90172e2c0d581ad173649a45e3423593562cb40578bcb1716202c9348b9b0dfe08d4922c0a3135520ce41983ff07f2436a419d0df07ea43c2405cbcb135602bc5e386fd10662e6c405823581a24d0498d872b0eb608d4933480b90662e6c37e85e1248a181c400880b0eb61e2c933823325f14916125823725f2491493348338dfa2f3c419809f0b8a4d02419cbcf03664a8495a87e3100a20ca950cb8b0a06141c950816aa68302bc2f09260a5c74b8c068533f815e09e406852d38b66087a5c5cb8b08624b4a99ec1a926194c4637a933aa5a74c44969533ba3961ae499cc80f0f054cce0d5828526654c462168b8aa5a726ac5e392d326224cde1428b9aa66b0744176819924094cce0519318a5a70d4c0d6931117361c045c580a3084a4b4c98c5311835a0d4c1b39311179d4c0e1438b9a97174c0c4d5842f17154cc628c8538a6072f2c1448b8b17960d4c5e786f10b8a4cc49818b9aa6632f2c5e785c5171606d438685d301463e9c0b1853897172f3c5e38bcb0a224cc41a9836717154cc65cd81af06a60a1c97a52d98dfa4b6495a532f87a6104a996c26304d217c4111532b8e9a1e5a994c289015e08540689267264f1d6c39553258d3a0f542755323a3b20bb2990c6a70a014c7e0e88a2aa63b177c979531b84f202bc98cd1cb25fa0342150c6a1027a0a841a85317a5de181a98ac13309d54c4e14e82e697172e2c34d930126194c465c5930f8d364c3637985110b964c2e96c8534a61304ec27f53078bbe104a982c69909d54c0e0d591cb0f0e201430385df08462e9a974c69b1066178410a88010eb61dd4974825683031a6c35c818110421d6c12b460b82861a9c27f46058c161b043025301835228e297fc6ff23954bf63998788a5f702e48fe52f98e02472a97bc0b925c14bd638092cf23954bce0588412a5e3201430452ef8f16202a976c1b50a714bae1ea90daa5d305ec19b52e78baa4b02972c5350fca2022971c7b10e554b862f691fca5bf17dc8fe52a99ff24aa296ec7170f254b6e40787f2a5b31ae496bc80f0fbd4b561b98392a5a702c45d352d187024b3e3c492cd8fca14d295bd0cb218610047cb52a182762f0294dc1b3247d47760d680a323ba14d2944c05700b2068a93fd1dd256949de0c287f0a4c3034430387351015497e00a8084a4af15d47fd5239877e131a915c0b101a548967d29107046e4202903c8050c0d47ae2f68264a3d31dd419a51d781f218ac154413f837e04fa8d7c379256d41c62bd85cc9f2315ac8f442678376099a5ecc1bb253520e67fc92a0906f08fc7c84835805a495a419c6f124c120c61b59238904b09fc83841418a560502411c3fb24ed207e018927e903b0dc4944430186022f6240dc36b24bd20560c69206900f1c2491547e7873247aa3edc03b24490e161b5838484af0dc412b43df87360f7a3ebc1ab23ad14d62908534876b0e641da43bb87320eea167c36f059d09661b8825884ab0dc412a42d186de0b42165c36f05950b261b782c886670db4199478d86d646ba1c0c36b07010dfe1b5837e86fb0dac1be4445873a11121dbc399076d0ee61cc83b8877b0e641de4441873a1102224c39d0891110e1ce844289d7148c27544138a4e104a38ec78d0e391e2e3c6878a8efb1e343be47738f1a1dca39ac78d0e6906163f381848f5f1f9c3d747b98fce1ee23bfc7e70fad1cce3f3873280131dfc004474d8efe1d32394c77f0e511c663ed87188f9f1f6c3e747c38fb61f0a402c80710091ede40387b68ebb201c3ae476990361da2407c82510451f5641287d48f5720943d54777904a1dda3acc8250eb11fbe41887ee8fa720c43e947b190621ec23bac8310ee91dae418876a8fff1ffc40747cd8ffe1f323d3c8150f4d1d8640a87608f97207c3e547eb903a1faa388c81d0e211ef640e87bc8d9720d4365482f90721b2a3f9c8330d951fc641b86ca8fdf20bc36545458fde15123f6c7ed0a891fae3f585448e871fcc2a247418fe215120c2c74103091c763a1818480131c7400447198e320022388c71100114b2e024849f07610cd61b68334866f0db419b44b78a4a12da208c5270821103e293840e882b149c20a4447873a111a827c485209d4aee1cf92ba872706e41c9529783764a5a8d9c39f23654a9e0de92a6a53f0e9494f524f8b2a493a95ac1ad24b948de3809236a4930e8c924524b8746492a92ac62b24a948f61d1923ca45f06d49175211837e4842919c36d2465490e1d19242a4430e64910523b8a5648ea902c379240909961bc826484d70de413544218a5e108210ec1bd043908860de8220843f06f410f44f98a5613e21d8c39f07610fbe1d183ee87d30e8c1f443e787460f9a32cc1bf0cb10ba61bb82e885db0ddc17642ef86ee0bba1a8c37506a10d2e1ba834a86930dd41a441e5837607920f0c1bb03c1079e0dd81e6844706f411142a3837e0a8a153c1bf054d11961d2846488bf0e9422f41df8376077a264c52d0991)) (q (ReplayFast.packedGroup 6 0xdcc233940d1a5a4fdc01c92230e961d1c39e8715020a0c9433b859f0b0a04a46c783cb194950366cf86d50dc6128c6d4940b8d16502633d8234a80f024410e5209820a482491154058cee0c92a01c58500a20eeaa00c03927ff041490481c4a7fb161493e53f981ce11129f5c04127d3126c9f2c0ef021d28ce51a8a330a0e28ea6c1c20b163d2dd658f81e906ea0ddc1b982a524524dac3108d971a5a36a423d82c3007215dc0e287490ffe4fe433b83251456360a58fcb751afe4f9458f53e78ffe1d225bac37706e64fa458fc37727d60dcc5ba8aa906f24f9c58f53eb86ee0dcc19093eaa7f7010c1d853f986ea0ddc15286130c4219146d453f786ea0ddc07080e3054635fa9fac61f253d4fae9f583731b064fce9f982f905fe28b29f9c9fd05f62ab29f8c37706e60c829f7c6d50dc61a2a9f6c68b06454fae9f28d7f06ee0dcc9f4c2ad0642360a9f3c2751af54f961ba8377054a4dac3108d2d058636a29f1c37706f24f8602d81dea6eb17849ba53df86c2206a9eec36d0d361fba9edc357022e198414b82f3059a206c9ecc76b0f014f5e37f81ab05224c629eac1bd037609929e9c7030c2118963148624a7a31a6c35c53cf8d9e131a9e6c5b30b994d0e05993428a8b1c5c2a253cb8d9e1b7c30853c98fca1dfc29a817109d54f1e03a87238e4607129e2c1430d4e13f29e1c0b5016e009a9e0c51d277f1c1497653bda5fa0e129ddc67105dd4ee637985070a692aee0d68abaa76f198408b82cea76b06dc9d9c31f274d4ec6134932d0da2473a9d7c76f0ef14eb67a681f921a91dde3bb87f29ec3441c0fc8f60a757284c2e38a0ea75315e41d553a78e0e48fa9d2c1f703fe441a7a2cf45040207e48644f459e6207ec7a253a389ba134c64153a18bae131a91ac091037a48d29cfc65f06061a129cec3030226197c167539b849208f47d25399849208f47cb539784763f129cad10704763fc29c9c5c90b96324a9c8c4930a0146b69c891570cfe46b29c8c67b0d0645629c7c4d509b6315a9c6c5c70d79132609084c8a30b1a6498540f79fb2208c8c28401234503ce07b80f303454e2e2e585c915294e2622584c0a70f069c1b086f5060e0e029c2c3770632201a99dc6f50d32142c99d538386ea04e40d1538182720d3a9bfc6fd0b8e1a6428386b8a6fb3e64117907aa6ab045c9aa537782a603aa9acc09126a716cc110534182661dd419b53158d3a4c5232ac6210ca9202e3f7880aa40f476c068512f8182076c13446bf889613121c9c235072644bc2e293530d7e140c2858c2b0276481c35384ff09fa174c05190d51f4e0574049901d015600fc15d81c10566432c57390bd24520b4c1065207872644bc9a985c50ba60da486a41cf809e073a35fc5c5240e30c49a085d30d7d4d0611a90d10a3a194c9a08c18a6a70a241c953318bee4d62919c26303320bba897d12f06ce17141449350a25f0a2489785030a22142c91993018e1a14e2919c5c50ba6300c21a8c8701464ba409d8fa716d64b7c942809109fe45ce2dd8222a25f17142e990d50d7f440c0b19376872708d461a839306ce473c93486ed192206b42e585110a6a1f7c407930b0d7a1a643208c8b18d6146c2e9917287270e4c2888513192231ac35dc70d245d0e4e11a8c0526fa0dcc1c985d30b964d4c5f5829705e21c3434d8a9302264cc435c86bb0d7e19041668c6b0eda14743bb912f24664c04645533190421dd4919933119154d4e18c9352a6fb301434d8c9126f706b498653798d321ae29bbc0a31f4d4dd613e8606a6e70aa4908862b09f94dc63db87e2a6df04d40858166a6db0a5c9195367822e4d9a9b5c0ed05454da609084c6a6cf14941b68661052e0b349b2c773105d4d8e05880af16a5060610a8180a6171bcc98552d7a5ae14d29b0c26903a6076c193535fa56609a29aec3a5074613ea9adc4d318e942ce14b90b2a6b3031413453578c4249d29aac66105994d4e11a81c116314d3e18c923f26571b3c368932aa5b3171c14492078de64ad496c87e30d8a481a9a0c64121ad4cde38a87eca607074413282630dbe4c0a995c1d104d24c0e0cc82eca6030a9415180f524754bd6225920ca5bf031496f52e38e2a1e42923c04725752f3e1ba9340979701049448026978f01045dcd28901092e9e0d792f4971703b40874b7d8a92156432a4b2da5c6104a55dc0b101a1234699583aa846b08d421888d094731c2c92d48d1846a10bc5e58ba711a24c0a469c08301bd23465e39301178e2e2c11a8ba7179e14440db83910da20e2c1b98bcb0dfa234c46885350fc21dbc141827315762cb418c80b904d22df451c820903a6198406f8bb9014e2f060549246974f2f1c9808bcb174e2f1a09bc135026e009a5d3c2350dfa2f3c28885c50a6a1f8c40286070bbe109c5d34b9b827605aa4d5c7d50f65202e4008606885304d40858168846b08d44d58b8b08524a8499b4429846a26ac1448bca846b26ac4058235036a2e6c3848429174e028c05880d10e5a1eac29c85030a322f045e783d523a92e6e5c5823524d22e6c9a78bcaa6a3174c86a534f979e174c2e4836321a94d367d18f9b07e23e7a11acb8b178e08d49508b9b269a2f3c288836321a14d364d58b8b25422e6c405850325ea0d8c5e7534b842a41ea9a4c3f521c54d1e33586eaa68b0f549a1c5e50825) (q (ReplayFast.packedGroup 6 0xa9465986190ade11142cf87150f7d326664f80e5096633542c287f91966186422287bf0f360ed420594051996139c53d8c7513ab137463847f986ea0ddc67747258b0a15ac33d859f0fea1fe43de87ff09c632cc6c58ccf0966039430a844489c715ac15b8c98832b0e640508e4f03d2119c36e86d5031a06540288d0b1af6138c6b48ceb1aea16142b5867b0b3e1fd438987e70776102c2598d5d1b16124469f85391ac6185ca0f87eb09fe169492144e380a207a4233837706e600b409480750e4a1cec3e689d5064a3c1c094837706e6503c72884e323923b9441a8d8b01c638c24eac1e9005a04a468e89d51b1633ec71e4d7b9a1607a423386d5031a125c24e94150a7235ec0168051025201d439087130f7a37cc77284b301ca0eec29f84449be716143f383bb081612cca028edf1d921f1c1ea84d1150935ee02881e90dc6504c0cd84c706ee0dcc6b48d5d0b0a12cc1dd87130fea37cc34183251a89342e02881e908ce0dd436a83770dc619dc345864b092e0a946858d691aba34fc2c284b301ce18646a9c3bb088a1c5c3cf4d158ade4be49114d0b805a014409480750e4a1f342718ee519f638aa25bc467163e504c36a818d1d72342c6628d53005a12dc24e85391af6192c68a4d7ba8261274759941502520ddc1b987c70d060c9472247c79512141454744b7963e504c6a98129005a3ae4371819b098e119c36a837706e61a2c762856b0cf62a045238a630cc2045c77984371b1612dc71287c7056e1dcc6bd93b69de7354c09483731d8a19ec531837514aa12a454b835702c63982727c0a1079e119ca0986dd0daa06340ca86e323c64b2c24c868b09fa14e47278ef31d723b147598ead0ad619ec30a941d03d2504c409874d06ea0ddc0179223056a4dac712541f8ad6167c3fc87ff283b190c288850b190d3bce0c686d50a72065436e84fd0dc61a2ca09819b098e509c7798ee50966507c36a86e30d160ddc1b9941ca84f014436a86e30d1607a4a09819b098e0ddc1b98585284e3bbc25983bb0e261fd4a0e8df386f20dcc2d08b63184609ec6f954278b0a15ac33d859f0fea1c4c3f383bb081612cca028ec907aa5096544942389a6321a727c18d0daa14e40ca86dd09fa1b8c345819b098e508a724c577056a07124eac05100ea1c8438985851a3a0eec2598eee8e372c7c4ea83cf014212640ca86dd259613f48f186d506ee1b8c1bc83730d161c6c0ef81e1002a15441f683010652393c1fc8e488e37478c050849925961b54371868b031a14e40ca86dd09fa504c0cd84c70e36508e6628cdb19ce3354667867b284312cca0fcc7b0a0a31d238dc1e90e3537f672284b31c9537ce5408c7b184631d409787010a0a20c238dc09f2826067c0c680df283e032c6f98e071bfa38440288585096615ac33d871b0775507e36a86e30d16063429c94130336131c1bb837313ca5076192940ea837135426e89e293cb27944b784d313e1275658f80a113aa08ec69c4d1d8ad619ec94749d5879e275411d8cac93ab2c7c233941306ee0de468e81e103ce07a40268015002e2754094803306ea0ddc1bc8cfb045e0a8ca0cc21d1b612756019837506ee3ae409489d500ea14ec34a8747038a0acc1518e309a3b0ddc1b985831a3a3ae44ea81e903fa48261908e5093ab04a4028803308ce01d43908713077612cc7728d8b092e27547184d1d8aa61544019846706ea0de41008d151a3a48243a59223056608bca0bc21f1b61482602880330e4e371609480749a3b0dd41bb82a49a2b08041ba8377025233ec1528e2499f7038c15992089933185c6c949d58566038c9059223038a15dc78347198e7a041a050d41303360dd41bb86e306f20ec4005800d001e00a40248043008e077c0f381e90aa2154c2c182250e320fac21384c7252202846758d151a16326409484b308de29c2050c6e30336131ca0c8dc5045e0e649488ca91b963474259846f014227523e1c7c30e951c661ba837705561c6467d839b01123714a0b8d1d283308bc6df5417845e32a26e2c22f1a653476028837506ee0aac68e87130e220eec07280e309624a447154d1d8e42028c0394cfb845e371238ccd1d19d6342c67d8d11193233cc1cc82b301c6014404592230e321d2aa0ac6dd032a125c24e84fca8270ddc1bc94118b2a019c0f3540fa81e1a0c33f8f06a81f394433d8e56a81b00e415d8127241150161bb837907ce0fa49fdc55127ef00540f34da98b6248f26d2c67b0c89367e20b92009b3716141da4d9789da48f26c9c67b090e19126c7c57f093a46ca6c5c37506ee03e431582aa9b0f0dd41bc94069b070dd41bc92d29af7185c0718d7b05321d943b1873d101a041418a86449af70bf417d8d7a9aff4af40824d7b820a4af43224d2d86ea0dcc1b44cef8c420a925bac01d021d2c7e5ba8d7f163e0acc15882b51a5a361c6d4816102ba366c67783ff23c6362a652c37706e60c9258fcb1f03d2367c2b78ca51b1600f4911874b0f2a0eac233848508d611f42418d2d1b2e366c6d4861f253e13b46c983f502be33ba652cd9f1b062c7c373837706f20dcc9fb8da51b1e329404183251af64f4c2ff8b99165609e44d44d8f9b3e15bc6c18b1f03d20ddc1b9802f24461d1c38a94050b3e16141e48d8ea7ef4fdc58f820d0afa4fea9fbcd9f0ade360c58f81e906ee) (ReplayFast.packedGroup 6 0x351627683e89a23494c03a42178e3e1e5a0f6c29503da15e42bb82169967003c00e80aa8ff30054055422587564b7422241ed9b6200f469c8d8b0012089417881ed196635743fc8d751a8a11dc30a81c50e921ffc6884cb3844a36c42428009007a07b415d8cb29a23191433b8d10844b36c469c82251b9635a401e8d8b0ff23b9478382c31bb607126e5c00903d607a41bb83730642378a6d8cd391b160a540048e8d1a9a00e46e58db11bb607140f58dec9bb7185423d80e50e8a1d2c3a487bd0e7a1ffc222810509aa19126e5c2c3042d36c614a82169a730dd41bb936a965b0dd41bc8b2c844b0dd41bb936b044933be33e8644844b33bc1ba837706f20a8c152801d0ab2089469982271a7134a6468922299df385c01e800903e2376c911874b0f2a36c41ba83771b9633bc6944dcb807a00240f892230e961e547088dcb06ea0ddc1bc8091044a15641524dcb9b16372c23c83aa9c2300f400481f12446362c1ba83771c2233bc7774e118012161c1ba837701ca11e415286130c4238926edc37506ee0de416182a3054a00742ac8621044a376c1138e109c4b0e5c3a287bd0fd6111c2d485ab09ca3c2c6d48eda9c2f0a541ba83771c2e4dac10b82c31a99385e6c58e8d073a3414004858703e20a541ba837706f20a8c9b582a5042e038400e8d4d0c26156401c847b044a488c6dc87450f7a1fac22385a90b56139474e8da91d0d381e1288dec9bfb0dd41bc85b3165937ce09581049bc309c41428b489bab16142ce4dbf8c3e4a426a2c2bd058635126dac4a3021d36c624783aa9af700c41d5925300e535be2ba82bd1ac700f465947418f421d02688c37706e628aa685c5510ba9339e1ba837706f22c7e10f93fb043906363938cda801300240c6856f0af23a5a0c6c009031a2c7a670c5510b9933562fd859c995b16c49214ca58af6193a3e1d3f3155106360c687c3195a1b543718cd50d16329266dc05100e9335636a86e30d1a503c11a4cc58d1a19f411a4cbf8072049c0fe93c6995b06343e18cad00d6504c1e84cad8af6504c65f8cad19ce331265fc57b19ce336a656ccbf19aa07fc6564cd5807a33540e24cbf9d2e504c740857b19ce32fc0178ce099cf1b541bb86e306f2016c67381e70aa61a4c3284ce18b0a15ec10081c50e8e1c542ce859f0bf619dc665c5cd1973156432847c386ea0dcc65487c31c3e0ac41b48e5a8f870dd41b98ccb19720ac415982ad195a33842bd83690f8533ae23383aa9977002c00b810e8f8700f4a098e731cc239046738cbb0f860eac233846b0cae187c7344ce784124f8a670ce7d1aea05840ae8efd07fe34a2656c1e927c607a41bb8373241207ec1008cac997332a465c4cd58e961d1c3ca871507564ff42338ccf8cee194a665cca9056a32e66f082271b0636c2659c8d1038906360c6837506f232a471b8cb30aa208c4a0b4cb386ea0ddc1bc81e7002a08c4a0c4ca986ea0ddc1bc8c9f854a0a8c2a98c99802e079a10bc37506ee3a8c6778e1e831b063410b4b2d8122089210bcf01047a381a0c6c18d042e16fe74e823d1bd9085ea09803d042e338475f93e3041207a472a82ad24461d1c38a868327f9085e2df8835042e08c4654421786ee0de402d81e70aa2085a2dfc6dd06ea1b9c1bb8379042e15442df81e7002a087210bc37506f208f4118821f1b5906361009413031a3a0475f821707e63a9a10bd413106a08c46df418d8b0a0144017818d1d3a085c91182b30562353472d824902ba34123e1c02f0b0a01441bb83730f2e1e44394874d0e2a01cc911859d0b3e0ab41448677064a378a0c6c02f0b0a01441cc87c3103e1e3c3cb87910e261ca40c647e7851249823e1c02f0f86326420083f30fce488c15982b1046234cc6db815d19e51f9e2c280510e8a1d2c3a387130e4e1c543f3807500e616740d280b10bfe17f45964c99805e16140288dd519321d2c3a387270e2a01d426d859e9933488c11782b30562348c6b7815d1cf11f0e3e188351daa0fd46c38d22906b0dd41bc85bd013a08923e1c40107e61f0c048809d1a211f0e1ba837904391c6e2ff859c842f1d143a587470e261c9c0c6c715077601d426a859e80132c7ca09837506ee0de400485470ace15242a5857f0afa07840f381e9002a005c02d822505561c6c1d6818d1e1608c46ed418d86ea0ddc1558379044a06346d882311c6d06361ba83770556066c36a86e3098e1a2c94887c3031a085c2368eac831b19ec0c647c38c2e3ae4772802f056a12cc23680e7038a1f0c2224725805e0ad4911471b99ce33846628cdb195232cc2d483990b0a19ec30b84b7a66e167a0c6c5850b3e1ff43a6837706e600bc9479223025e0ad40c642179d723894762802f0c2e0ad433d864527ce488a0cac00f076106361928e16814304a467d4009963e504c0cd83750daa0ddc371837906e602841e784c7031a077c0f093f1009a005400b85510aa6160c349822505560c046da8e171c8a394465c81951c9637f430c8008832b126424b8d451cae038c15b84e3257a20d2004c39908ce0eec3d1879f0e2e00246a2849927f2392a004c37506f200b407181290012293c10b8a1e831b2c7c05083cf0e361b8ca09819b098e119c1ba86d5031a0ddc0f48e4f096e065464f8cdb0b0a1c946738497093a505466785390966039464c86770c96)))) (q (q (ReplayFast.packedGroup 6 0x7ec6fd4cdfa37e38ea39bd3371d361cdc69083f50e6e348476993371d363914762473b8a5614bc9254737a66e3a6c6e984671c6a1cec295852f1dca3bdc25084931ada3ba401d812901ca337c0b1924b1cee3b4c95e83cd1d7a4d3439b82bf020d4d3638987bd088a110c29f83d507694af66e98ee51dee1cec71a84a11ada04a466f849325793b9699b8e9b07e23b9299bcdd31c6a1cec25193f2a3bf3c24294852d18b6134c6334f098a5214b4782c4dd271d374e71a8dd31d363c148f18d6c9e0b374c74d93e70e75374e71a8e691dd211ac6e94ec98c42195a6e9cec90a5214b471a8e691dd2315c25985291c6a14bc2968ebd254a368c2958c5f1cd23ba437281a11c823bdc2738ed31d5a374c13591df16ad3b2639d85290a5a14ac2698c5518ba141c28f8ef69c6b14a42958f051d363b2476983f11dee147c7828e9b1d923b4c1fa8d2107e23bdc0af8f051d36119c78485750a5a14ac6b684ab20e600ec92a83ab1c6a1f6c3cb4f058a5614bc9e38d2124963b4c99b8f0507ee3bdc720934d079e337a99bc52f0a564f1c690924b1da6491c1e78cdf266e4d3477b53c78e764f1c76983fb07f23c1477b91c927e735b49f3c3cf0252337a9e3d2451c8a3c1420183cf1dee4d3466f53378e764cdc09484e71ada3c1c774534d8e76127c0948d6c8fb71cfc3ed53378e761b4c294852d0dc214ac34589d5284631d24eac5290a5a14ac26a89d4a5f3017492c52f1892e39a295ecee909660f3475e4d0b8a8e342a939c5290a56128428f51c98afa4b2a783c4991cc13ae6296852b0a5e0fa41f3801d0ab21192756c52b0a5e02742de83ee94671884154473b8a5628cc294851f08ce3ab47228ed31d72127425084931d3635b4774803b01ca040439d879327513c06294852b1dde0f547804eef8a5214bc7774ead8a5228cc295851f1d5a3c148e48e9b09223c1c77452458a5614bc1f483e7001a15241d851c99d920fcc7694efd8d8214d275ccead0da614a4370852f0d163ae41ea8eef94d213445364eb98a5214ac5428ead0da61b843458efc946714a42958ef714664722705c2911d7128ce5198e7706ca3bba519cef7248a28cc9398e0aa5234ce435a52738476089c6908dd302ba0ce46b682b31c694916705823d1e0a49141138dd2a48b16cc111809104763482904c33906d1477e1288e0aa3932a2c2828a909e3f14b42958e569e170bbc1924f0789660f2475e4f01950a3bf62688a889de72a4451a863b151d3bbe77b8a338a5214ac5194ee59d923b4a76fc0b324893b6e93981008f9713843e587909dab1b9436986109d9314ac297924b1c8a3484762c4011e093ae637f85df03563ae41c24ebf8d3a1ddc9b64eb38dfe0dfa756c52f0a5a299c2958a7b1d663ab41ea8d211e0a3b4c11b92011ba53ae697887869d5b14bc2968a670a5629ec7228eac9d6714bc2968a670a5629ec9258ead87aa3b4a74bc1af0e021a64283836127be39f699c86b69c7b3a5c71e86771cab15ec93a85590ba938f673e8ea71caa34842b68e3c9d4f119c2358e611a2d395672a8d209d2f348469584830cf63a5a751c52d0a56184c30a8d171d3b03bc2324e978ada395471ece3d0ff61e5401e83aa9cfb348436986e119da39f4695868b1d1b19ec16182349cfb33b469084851cfa19dc01d856d07561e4438a8e551c793a1e2cd85fb0b9d3a0616983209cfb33b473e8e81046939f6676803b0ada12141d587970e7e33b47398e7d1d0349d431082b319f939f6294852d020a13745dbc4d5176d39ce296852b01c203940718d1719fa18ac2324e618a5a14ac7304e698c3e1172730c0ef08bd395e1d292549cab07ec67c4e51858e0a62727c2c30389392e68792a519e13916295852f0b620f9a720c5290a56147a71ec56d0a5a14bc9fe8d0f254a477c6784e378de61af2718c6a702860d3a715c53b075520ce419934c9c4b3d9480a83f52021387e38186928e37081438d4e19a836279270bc56b1b25384619682229c0f01540e64dfd85a6079a6f1c2b505863c7a6edc3392509372e00283ba9b6319ec26f4d8b8b6617526bac5b107d535a632185c50b35353633d859a9a9316f41f64d3f8276147a699c51f1a4704ec2804d05a41a0a9a680c7490ffe364a679c58500a20ee2468c2d303c9073e2c381ce906b16142cf476185a60a9a264c67309911d4e01a802f1e291d463b087528e871d443a341ed807a4ea20e5c1ed039633cc69687431a0a20d415882b31a9120d62bc803d08ce340446888349a0315e401e84671a0134162bc803d08ce34fc70c82bf1a03234469947438e863402679c1cb03da34146968e1f1a9a0acc01c8e5b19e634cc2b98e9d1bfa08b46dc4cf39c3e353407182b30072119c9054b838aee185c0e282990ec61d120e5cd2d03da072c70c8e5b1a9200f42bc82b3106a1d2c3ca83ab090a3522596c57b0cad20d600481c503d6379a0e5c1cb0e8708b41238cf31b06348a0e5c1ed170635340f68e1f056200241ba8379039636e41978e071641072e0718039056220d46fe8b2d1d0e3a742d285490ab20e6c2b98d330e8a1d343b1800906f2195c75186170d5a1d0c14c81cb165d35762d885d49a6700240e281eb045a361c6d64b8386ea35746b48d3f05622e0c1978d329ad30dd41b982bf17060d545c84d5d845a1214699cd871a65) (ReplayFast.packedGroup 6 0x505a9f6c7370db614b40cb852f254a4fb42d98091282f088c0ae834ca7db16146e1815d045a3992725c52d0a5e392a751c0890e6e14b42978ea30b0e161472587371d46161c58089d527da057436d8197069e4dac1698d79045a36229f6c0450e6e161c2c28c510b0615bc2d993ed0122364411192590672013402e8d891d7a329c160802f038a1d2c393921da43a01ca751c9d51602022437281a11d4634aca0b815d283e09a49ac541f9cfe08b46ef54178db6065c16993ed282e4daa751cb010da61b84751868b283d50961049296a83f0b4c4ea86d326d6473c19253ed85a619642ac93ed26b14a360e691c9a3c21c8275ec1f10402329a751d28d1e3e275475191c928493a8e58089d501121cdc36985290dc214ac68b8ebd1d4633c423981f10d1619eca0f542581da1b6c0cb815d069e0aa4a11c5590a9617528e4c9d50112063c0cb85b326b2087c8e4833902d54fb604882230672011407681bf0da6063c37082d30cb20e442af802703a64fb2a10c5fb0ba54d360488220a51b1b940d08268a4e71b4c370928c960327545809272a51b1a4c93a5273a4e615ec70282271b16373a75ec9d50112472468d4b0193aa02246ad8d731d7a2c042958da90af637ec1138d8b1b913af62958da90a0638f475e8e909a7b07ec1008cb0960302246ad8d7309ce1cdc2b789d50a5214bc580806b01b60f3421a85fb251a4d340f481fb1a794d36234873707e23a1c742859d09661fd46e5d34d0e26372a946c56f28460fc47438d8d1d0a50842ce4b018e6e14a4296852b0a5e0f44952820d28462c041f88b0b09a2134c946542383f607c46be528d8ade3a1c6f88cc31b1a07ec017804f2519505e0ae834ea3f31ca43d14bb79dde2edc51a4eef89a213745184c75896631d275ecee307e23b2a5d1cba30fd538f624d8e609ae738f46844d5ba3c6275269eccb119db036c95649d581121cdc67694171ae627547774d3785a60a924eac56f13aa354401e8d5b0f221c542bd8ebd1a6e089c69e4d5b8a5636a4a148d5a93ab14ac6d48d5b0ade191429692471b1e125c6b38d6109ce0f3c1e48ca31aae080402884b3077629ec38989d523f13bbe6bb94230a56022467694171ae636a46ad839b0e6e15bc3228eef1aa200f4a1385490a9650ac1d5878f0f2e1fac3a69424a857119c23b845d1ac1509e01e8d77284614ac6d48d5b0ade509ca14c3ab07e2119c7208d66974714ac29783db07ae2e8aa13c52b1b52356c1cd856f0c8a1e3c3c887eb0e2a16ac75e8d369ddf022467694171ae635dca11852b1b52356c39b86450da614a43709247079e119c3458ca3079219ec1008d57283e3bbc6b34ebd8ade19142d98ebd19aa1742a12c5ab1a6e02441118ebd038a0ad416094271a85505e0448ced0a5614bca14942b282e35dca1187370c8a15bc1cd87ed0e2a022467694250e6e15bc32285290a5e10d433d85fb0b3550b6295852f01260fbaa15c5a70b52356c7568d36a84b191406d8ca30e3634f2a0bc08919da50946a88d8f1ace1ceca0b54258a5614bca125429a496356aa13c3391a95509692583f31ab5508e296852b0c2a185c6b08e571a8535a64068d68a84312cc3fa87132441472671e91c91a1150761538350a8333b642738eeca82f0fdc6ad4c8f8a0a323aa0ac4931cd1170e2e1859a9bb34b8c93e4d318c7a31b2044c0891a6237629fdc52d0a5e161c2c293c69bb33ab4124822f1bb134c672280898476022469893fb1bf60fec70753fba39208ec9fd540f847637c28efd1df14ed501697183aaa7f737c41fa8dfa9d373a6c3c853f980824a6408753f38b0e013c0fa81cca7cf14b42978051009e4f1e76192a51b4d4e3e2d98222a66f125473052bd8b561faa71ac62109422cb2698c0891ab638d469887370da61b847628d771c821a2c33d8eef89224aec2598d609d8b14a4295849d0a3d38d66ab8e350792354271ac3f51ab534c61fa8d508113022476246458a5a14bc2c385851a624a946ab4089811238d432283f90e6e3b7495e867b1ddd4af636986e10d153bbe7838ecb0a5214b429583c928423aaa774c52d0a5e161c2c28d95254a3aaa743c52d0a5e161c2c28e779b1a4a947424c4583f637c2322c0891c6a1cdc36986e10d1639dc7458ea50cf619146c68e870b0e19ec2b5839b09ce3a446a98c450c261fb438a8e9d83e2167a322cea50cf611fc2b5839b0a5a14ac29792a51d0a161474384e71d220e9492a8d531c46311430987eb101a0ad43224e878a5214b4295942518e939de1ff808898a314b42978dab254a3b1a622c5290a5a14bc1ee8c51188a134c7774d538a5a14ac74e443d891215b4296852b074a495407784650c2615642a586430c8a1aac15a8e871c75022671a87371d9e3bfc0448ee91aa639dc39b8eff0ad61b4c3708f071dc61a2c33d8ed3073614a4296852b0a5e4aec2598eb7254a0f2c6ce8cd9009e07d42cf87f50ff61c44393843d284601d295dc52d0a5614bc63a83d51889354e2338ed30002000c01b802b1d2a336478383cb1dc63adc30a84b31aa53ba67678ee91cee3bde02492ba9dd30fec77d4ee584763812769c52d0a5e161c2c28d9d254a3ada71acec523c638d473b83f91c6b38d47674ec59ace0fe46ad4ebd83f634f274dc7150b3539de1fa8e949c6b0ffc7454dd38c4235b607682a89a43)) (q (ReplayFast.packedGroup 6 0x2c041f98ec2888f0f340fd83cf1d0a111c732856f1b2204142a984851a520aec1598d8519de150611382d3054a0ce46e14447879a08e46fb419d854a0ce413341078a5a14ac07080e508ca50a202ec1050aae15542a880870da614b4370852f18a215ac0ce8107254a0f2c02e868b1b1a19ec24191df0a8203f42238cef007a0ad47fd454198a2120c0ce852d0a562754255803b24aa3fec15b8cee888f0e5c04489d51c960104076942d007a009c6ca83ab01221e3c95e8d78833b14b429586150c2e50a492a8cee820f364402d8c510ad604142ab85550aa61544043819d088e02244ea8e4b0082354c083942d28523aac1ce87eb0b56370c048802701c203b44098cee888f314416180390ad637dc0fd8d01038906763fa85410ad6021c8fa4107856a0af46778d8505a61962082c10519de111c6c292f91b22067408382bd057227546288e650c4219540b092731d0a3adc1fe8ec2833b041467784471b0a4be436986e10b063a140ce89d50caa331462846558da61b842bf84a30d2619522c1c10519de111c6c281ff0ade4be401e81c50e8e1c542c18e4b07ea10047558e451d85160e0828cef088e36140ff856f010e14a429780db19aa10d20cec10519de3c7ca1484471b0a00e40ff856f038a1d2c39e80e508de37ca082d2f91b22016c04386e5034206743708295020a361417581e503ce07a48fe856f055a3ab4755839b0b0631443b280e3007207143a2874b0e7a3324a1486191745204e7568eab073602444094cc99cd2119c6f948138ec61fac14d85a51c211d966fb808913aa392c0ae82391cc9160e6c286d30dc218bc6624105a5f20414159856f079e3a142428d290a8307ec6fb41059b22082404489d519da392a043c5830b0e1614043941f25f23644082808913aa392c3b28cef0a8236141048cec8ecb160c2c38585010e507c97c8105088e33246c24447a5f2111a082c5870b0a021ca0f81050b063644083c2b3057633bc0838d84810f080408285850b0e021c67782b30b0e16143b28d91010e33bc082808913aa392c1588e468ecb161c2c2808719de15046c281050a5a14bc95282b3056a0ac44ea8ceb18a239949fd81611da6478c1fe8e868a830ab40824087902601ac2c285870b061b4c294852d0dc214ac29780871b0a1a4c09787650d0629dc62886210a824a941e8849d0f8e3b4a2a0c19d0dc236441769259002e0a9a043c1050b0a161c6ad808705863142043cd5b020a188415f85870b0a3c7ca148d5b01ca04a401685410b0614b42978d93254a4964a138d7f1b12013400b87211c961c441548087067235e26c9c6e50342364473282d3054e0a9400b833923fa079a6bfc5870b0a3c7ca1480e5025200b42a085830a5a14bc9529259284e362402680170e421c4415483391af2022c39d8ee89ab716142c3808913aa33ac72593fb1ab631448df82d31b22091c7234d5ba7f6161c2c28105058208f49f64cef8a5a14bc6c94cc9820a16142c3808913aa392c15c815d1cc91d9615e81048e3308040e2464598a239a4a1444479b22041e104805b11a104162c38585020a502c62841059026111c2c285870a7614fc2c1852d0a560414a1483a524aa38f473484970c3e191474384650076038400b83ab20ea49643c781291b223324713876319dd041640984470b0a161c29f85830a5214b408381050e3227542518baf09a62eaa38cc0e5007204a4a0f83cb1b22509416382d31c4e0a6438c8764820b041c4098d5b02091ce634a8738820b161c2c2941f102614ec0178201038a1d2c39e872700ea00140824d5b888e16142c3853f0b060f2c6c894250412016c46882c71c4e039c14c87650e7a04166ad8039020933be7289424820f204c29d8e8719de35fc250864501ca00ec1d587970e7e041aa0bce65254a36226bfccef1d0e10dc22385850b0e129c07e8d7e99df3a1c40984470b0a161c6778d7f811233ac725941727f533be29d853f0a52039401d907507561e3c3de844509a62eba409c5850b0e119c6778c511cd2204ca14846b1d0d33be2c2858708da11fc24394291da64cdc4ea481388ce16142c38e69285211bc23480891da6363c72544478b0a161c6bf80891c9650aca14844708d211ac2368ed31d0e363c62844478b0e1614a1594291b0a35fc0ff89d50112392c34186e10da61a4c29d853f1a523a1c39d8ee9285e3144677880d10261ef43a681c50006111c273815f1da550be25191de9a5300f4694542b9afe27542c385851b0a1a0c29d853f1c7a3c1c7308c511d0e119c01e8ffa9aff161c2c28d850d061b8436986930a5a14ac297812b10fe35fc07280e3285249546c9ce27254a36026bfc5850b0e361409586e10da61a4c3418529151e14b454084cb0a562a2429d853f0a5e41d47438f010a0a3ba4769924b1d8a392c62880331afe364aa14c52d0a5e36649528eb099df14ec29f8ceea84f49640268074a83f14b42978cc9254a329aa0bc52b0a5e0fcc9258ee8a81718bc36986e128154fb64ea80891c9637dc723c52d0a5e4a940ae8d889b0b14b42978e47254a36126d4c2010e4933ae7518b0113aa022439b852b0b06150429d85870b0a31447258da91dd24fb46c88d8124b2013400a805d1d7a329c01787250e8a1d2c3ca94171af2022c38880e71b323c1c7308ceb1d0d505e36d81970b66) (q (ReplayFast.packedGroup 6 0x15b40438cff1d4e00f40ff8683024b37641d5410580ba0ecc0298b0107a2036c37286d30a5214bc308843480a7014c083810500ba15b401d83ab0f2e1cfc3c78713010e04941dd800502010496092941500a61504083810500ba15b401d83ab0f221c5405080870a5212cc1ee927d0d0613447268209141904960298107020a01742b6803b07561e4438a80fd0a5214b4092843d094e29c453984b309a2151221ec52d0a56187c232412580a6041c082856d00760eac3cb873f01c20402029c0a10a82041c082856d00760eac3c887150a5a14ac02994150c3e1194007812b024a10f406d8eb91065049602d856d010e02140f4927d0b3a137426a8124887b041c082852d0ada00ec1d587910e2a021c294843d0b36137426a843118f110f62a080db0bfe08ec21e4053820e041402e856d00760eac3c8871500a61354259854587ba4ff2029c545025602842a0805b020e041402e856d00760eac3c887150f261f343c78713010e14a4296852b0a5e0ed40298c7109be049463c859d086207a404283d5001a00fc1f48d13047637ea092c6d30a5214b40c78599160608240418de5247e506c1488c1e80a715b401d83ab0f221c54092878f0e26021c1da83bb00a6001426e859b0bbe1bf429a87dd0f62104c2fd87bd0b52036c1ea844307ea345a2d4c5290a5e10d22c1c28f01a51516083810500ba15b401d83ab0f221c543c987cd01fa14b42958503094e3c249fe854509be141462a454580ba12cc1ee454180ba0ecc1e844758c421d82083c05d07660f4423a852d0a561504748861f08ca0384083856f020a37c40fd845c8a8311d4082805d014214b425981070a8204ac7218209188a2aca2a0c56f01ca00e462293fe88eb017437286d30a5a14ac04489d51602342471e8ea11d2212cc23a84a11d2a1cec74584e71be218442ff8c7288eb3a8437286d30a5214b46f886110bfe31e453f84d918b1117e310865088bb00e490581c4887b35cc693443b86720baa1eec1fb1c01065615982bf1c390286296852b087636541ee8d8d0ada117423380a1074a49546c0803d07561e4c3c887ff0e2a06544ea84e31b56505422f4195810e4cdc24d8d9d1b56065421e400180020eaa050cd9908ea0284678447580ba12cc22e846707ba36342b683b307a210ec6ca80870a5214bc06d83f3086a369c2fd8dcb0f1e1fd41d5859b00762c040ca445d87ba363421d8d95014233c422e845f87e23672050c3dd1b1a10ec050445d87ba36342b6805d07660f4404385290a5e036c21a85fb02be2754082803b07561e5c3c8873f0e2a166c0ca8f09282a04040728d9887bb10ec6ca805d0da61b8422e8cf108be36746c783dc88bf1174678843b1b2a117c92383f71b4d117e21d8d9500ba1b4c37083cf08be3c1c2518d990d16065425992ba88bf329c02e852d0a562754094845f092e366425984e714f5117e36985290dc214ac34581950f8d11760c78197013e022407e81670876365402e86d30dc23b141eece410d16065424883dd257510ee02e8399010e3ab46bc873b19e20224082843b1c8a369c2b485a908ba491424e84911b56366407284b30c2a1514222445d9c8a369c39d8cf10802363221dc73b19e2022407e818f032e1cec0b343dd896636620cec0e30c2e47b427141958cf636aa083c6e903420b0c15f82bb0566041c6d58e7f1cb238fc02d820905a623442a9819c820f0acc15d82bf079e363472f8e431c46082431086e50342016c16981df054a0ce48fe4105820a041c24284871d49041e237810508ce39a42428e90820b0414233854b08ba15fc7208106820b0f3c233805d0a5a14ac08291b307ba065422f43dd87ba334c23d8ec519d10f7607e8f0f00a2021c2b782010252336c94787210e2613341dd4107820e3bfc23d8ee2820f123423a8ef0820b119c0828e690902121c77f4105890211bc77140a187ea365202ec0a118a20f7402e941f005e15bc11e8105020e1c646d482c3057a33bc7518d84820f0284628805d283e08042b780870e8e1c548fa41058a5a14bc9e340a187ba0284a14839d00ba507c01782010ade021c08289d50caa2c0408384a30e7a207c3cb87910e521c542ce871b05124f9c03943dd8a5a14bc6fb92a51af9041e082805d283e08044ea8655160214b42978107254a478c1e841078dca1b4c308820d1b4e17fc57d4105820a0174a0f8201020e50346c280a128520e74017856f010e14a4296852b0a5e04a467d93ff19de0afc3108541254a35f4106823b141628145068a091c96134421d859f0fea1fac2d283dd0ec915062c18d910a8237da050c05d283e00bc100852d0a560e9492a8cef0e4a31447348e3d08ce02844ea47258a5a14ac1d2925519de0174a0f82010e4a1d243ff84e300ba507c100852d0a560e9492a8cef0e4a1d243ff82b50c2e15bc32a8da48ecb50b46ca473d8a5a14bc73b46558112392c4ea852d0a5e119c73094290caa4a9439e8e8508e2057c75b473d93aa119c730942923c61cf232ac9d508ce3984a1486550e7b11b4628465593aa119c73094290112392c32a8d8d08e2057c6ce465588ce19162bf91b2820f03940718107285218ac67745838a5a14bca0b4447840215bc15d940d000a32fa082c467090e11bc322405d879a37dc1e683cf1d0a017408285510476392ca168eab088e) (ReplayFast.packedGroup 6 0x519ca348ab9047a089c31783530a920d9c58d854115aa401c34d941b05660ccc58c87750dde51ae41086b4a8d3519c3179461104a05742a49463047a089c144835306ce26242a089790de2401c34d82b30d6a47341995467a8c205742a49467157208f411392e9a8d20b0c15990b125d244d2a34d059200e0ad42a083392055519ea319461104a15241b3815d0a8208f41139007058642c2a32c2811351518e1448974a8c3209436892bea8bf4a949288262887715242a386df00b609746d5843b03cd51766488a9328ab134c63f5451a8aa0a24a28545b850e0a244e05459a87a5136143828913954a8e95182872899515e5b7827113e95156a2a945712b60bdc4ae545786060c3c4cf5455936e08d417a896ea8a7261c1448b18a8a3514411a8b7b060628daa28d451061e0bdc522545197d60bd4549544f85120a0c4be49c993920a1c14482731321513655f8a0305ea2ab2a25c31714c1512603181e4a547283c57282fb158d3a5674a827f050630d23a8c3870dce1b94951808524164a22149c7510525511e10c8368a88b01548f8544382c64bb421a544196e209c44fb4393872627d2a1fc093015550f64fa8285186950ee8eb82eea873502c6355437941e2c6c7088b13161a50d60d48da29dd3283c58c84d5160926664cc828904e60a0c4b948259dd22094143828912f550ce64b84dd15292a8e551828704e60a0c54e5431a8162a4ca17cc6b09b23242a16ca631862136460c542b82860d42a14c4dd16314e365728b130f1a1c040d787890fca14d42888b1a95474e34572826f1545509e03381e2a577018c95d541b8c9a283c07f8afaa82f02ac8f6c0bd23d9503657d828113b51d3e2c393f30e9e1672939c6fb034e49ca610cc2f14c2134c610540ba8162a3426b8a74a817137426d8c649a6318ec69853ff81463f62905c1932416098a1c9c393192d26669ff898504da26629ffc27105022a8a9fdc96d04e228929fac9a904e22caa9f6c33b05514f6614289a8a78f30bc1378b689bc313745b449c99bc227241378998a72b13744b6538d84fe09b45a44ee99dd220944c25371889612929b4c69b26cd4d864ad89a7268b137411a533f89ba2d1a946d28d00e54c9614b8cc8a6371b4436f8692a63333541935301879a131a93bc65f022649da97ec33905dd4ba619c8540a58b058c2a252bd8eaa1e8491052bb85b20792955c3fb082549ce9ce93d90701495630b80e305324aac1d5520b867e02649965207867e088a8fac6e70dca0a9c152833b01e2068a8f6c09104c5477e2c3859c9e133c248e4c19901bd47069458072a30b06dc91f51338bee10d2824c25d0db21b9436886df06d204e40ab9049235d415e28e8434a09339441a8502981e611927fdc50b07aa468a7e6c6d10dbe1a2a784c5490a8e1b9c73080df10e202e42fc4f018cbe4d92774c28505022b92769c13906993b3e05c82629d6f172c5e64ea795ca2c6418a8a0e9d470a1c1398b4a9d2b2c641438ae69d0f09742fc4e859f9a0fcc7e44e4d9c9a458a73bc091015539a61e7820c9ccb109c2fc4e61830e064c06f4e59a33246941fa8ff29ca303c41534e4d9fa60fd48b64e4b8062391e02793f3239201ca721c0db1c7b00fc0554e2383620592708c5cb163537ce20c92429bcb185c92b4dcb8a92151c6e54ddf8362037a6e5c25d03c600541104dab84ba087a6d3c0c126c136960d593189a5315b46944b83856a2e0a6d1c507230933ee01c8cfa9b3b4e6c9ca4d998de24e326cac35d25d1364e0d5931a97b34f8c5ec4d7984e235e26c8c48319d91d9695787648e4b06b439247198ade1c626c6c56d2589067615b819c9b1302cc9a24d8582664c926c0c1ab267d3146385923e903f0474628443d88ce10f20e7c1f5039d1d4e01e8752872f0e5c40f480786e6201a3c6c7010f1935fe24d93f4814302846d14d7d816206ac40d92fd019935e6136883e9ab706fc0de8d0186d233fe09c835099e307dc7a24cef890a0eaa676c575075533ae27683ec99b34cb410e4cd58ce64da2653c51b194d332632f82cc998b024404691fc997f14d49b88414994f112c63bc13b09f918b636f86d90c5a28f2639c1910312059a62ac061034531460eb82ec882302c42084c45836202dc0d14ba381c6117253eca7d056a0acc8244a7da04a0b0c8934a6794ce44cc161902894cf0ad41599056928b189415448718a5e02ec0d1486f90de21c42b249339266134c4a24831835e069c5474813834a06a44f84765a3822a3c8e084cf18f51cf614b82c48bdf17bc2b2472584fa02bc90392b48e371c0441846558b8e1bc430345a98162177c20a454583724c022a0c091044510f62378487090a3a947348e9087bb1c4c3f583d719e5041676e8ead1bbd014e0828053031e065c76291e302cd089604480fd02cd041602983cf00a601749788d8f23c627541128cd3005a04a4082843d0e763b2c780867707ba15bc947443d93aa14a4296852b079e10f46694225a5e2363c8f1810513aa1cec25983cf0a5214b42958225199a10f60948a7b0a0a29f2112c5290a5a14ac273810798e2144463b410593aa1cec296852b0a5e3b8c76784b3079e33640948a7b07aa299a029c43d00a6275471e8089020e15b402e810519fa345c753861901ce12cc01e8224887b014c4ea8089020e02848df82d3020a))))) (q (q (q (ReplayFast.packedGroup 6 0x31a4c8c6d10dbe0c7c349497980ee17b44bc8973953a25cc13f826d132125ce54e897304de25ea54ec281050a09c454e547b82420bba4bcc077085a17b43688979050209b44ac899703524a848e78353131e4c3c4ce49798bda1b4495091cf06a651e44bc898304e22a8254dca9b050209b44c54a9b92ea09c454c49798a622a6c4ab897928864c3a54dc271035a4c3c54d5479954e09c44c4547789ba255aa33c65f28cd51d6512826d141d51ce141827313f54b6e96d86b4a8e30a0c1448956a8df2c6c14089f6a8d713544bf53658cbe0dbc36885d9239e300464982970d361bbc9b28cc8a8d34afc0d98353072526ee36885d9239e26ec4f9869b27ba18eca3554678d364f74a354ebf86de3afaa32c2730512262aa30c1d10415514e18d868ca88b0a244c15443835206944c154378506514aa1acb1909b62beaa0dc4d3160d47e6028940323f201ca992d41b04e22cd49928b3ca83726d44de932582264c924facb19050227d29fbd46528c53e0e11d82271f052da64f7827116d14fb6139828913354e36139828913194b461448273132d4af695e8292a58b18ec35a4187830e13f2946c4dd185d49f6530828512d9485618a82fb17d51dde3bb833280ef174c03b51f589ba25827a9c1f91ea547ce0c882eea093044c664500995ce13745014f098e024b4240cc80f103139962848c269c8f089c8044dcb841a074421dc325042104fe40d933926f101de2a7813f0876020c03b4695a3e609cc1438a1a80ef372c2a78227047a08e421d80c9027e07a42a5820d038e399405c825d03a23c248e2909b215e00bc03b86950e8e1c6482481b723ea05747235049841a152c82451f394c209bc5124723a416068a038c72300e1372e2a78227047a08e421d813f010608340e38e6504ba3c248e2909b02ba372a8f6c5851a2939962a7843b0a92151c73251e989a631628edd1ed2761454e02891c11ba9429e0758122a093089c11e823904ba07448e2904921353fbe1bd83249e53144c35e4e0781ea068a6d5d2010eab454c7e28fbb07e63efa2c5c58b077910ee09f86d11c0e4714a338dab0eaa082c21d825d031248fc4e44755847a08ec0f487551b3a47146d585490ace1b441048f7d0b0e16743fa87fb23c21e54794824f1392473c10f4f29a8ce08ec11e829323e63f8c1e58fdf075611f42428fef02c23dc26d5c5490a8e0834108825d1392088418c93f6806b00f401a8fde8f43048417647558a921b44794823d238a08ec1398755239e36aa3aacd9d03d2159c1068f7d079a0f3c2c38fe31fbe511402a803d0eaa47843d087950fea49f41dd4f2983d2159c794823d238a08ec4e4827305120a1c12e8f7d1b3a25841e683cf1fc63f7ca22803d0eaa1e84844c7950756133c9104f29a38a272412e820c9c8f391c8034e07827e381c2a485471e5208e411e822721120f3c2fc934d0832426c85090a702c60fc485550898da200fc05581b323da082491f4f298a8e0844106831921123ca40f350898dce1b94368805f00c64afc0d992149e531b442fb8435258a4afa784cf2d04ba3ca2723c2b32111381e3688239047a089c4e485f71c8e27242fb8227047a08e409f86d1041a09747034e47807e02ac0488e07a886426a6e5c129200d1d468ed80cc8527162c70341cd854e0d3209fc5670ea204fc72381b71e120f3411e91c50476372c7f18f7d0b1601540f5829304e607341e7875523c236747ef87a10f2a1fd42cf803d075613349104293847608f48e28dcb1efa07ac0db8f09079a3f8c02a858b0da20e441bd80c90a920a4c127906b86ce087a149c29303993d0e07a93ec9c8f04fc3a886d9047208f48e2823b28ce2a8c6e585f724163df490081eb1fd2391c5728aef07aa2c3427f8503085e2c4c9c681af0e0214d43ef880f1e863f347f9867f16313d0e281862f1c6e2c6a723c23b047a471455185f724023fa40f5824f0db20a1c56d83d515c2140427f8d9d03d610bc57180c91c8e480c1e78a030b0213642498adc9c8f00bc7234f238da206dc7918390827f04fc3a885490a8e399436881b70722151c791c14b014e47a209fc751085e04fa0fbc129206d04fe3a88aa3017217dc113823d047215342a485470dce1b6437281b1014e02a409a9243027e506c0a58163034613fca248f23286e07dc0f5906a9e470a1c1418ae314062ba4a1a8ae0827f02a40d880b9049e03242a6854b0a921b64372909b1b9615048379383027207ac1a680f1027e0134032805922d23d342c5802f2519378e6f18f2305663d0a8f4c1b70da2461405c9461276141562e286f10d36144498593d120aa05c441082b323d1506e05c854d0362029c0548321026b1b9c37291d92706068c996813503b6009a3a8d41b0ea207ac11e91c50476372c7be53ff8a06151293ec3ab099a49f23a8d4690afe2664412854b0a921b4495f91cf28c61d444c2823d238a08ec1119285003a0aa47da82b31ee205849ff47518da206cc91f91cf257e15fc1278549047a471411d82891b3a3f7c6e582231efa00347258751240551b69178652a8d3519ca31823d238a08eca3483391fe60ad47da54698a96152411e91c50476088c7f9801d056a0aa47da5463a8c62ae2a33c239047a08ec7e954618db21b9436886df257646baa0dd41b28c20704a3254618506506ea30882502ba) (ReplayFast.packedGroup 6 0xb2414b8bfe8e3b2fb498691cf0d362f42299c6d1050652a426c84d315fa525458344e989d21c7451580770bda20ec22680b9050e13a426e871d0506280c04185610abe52ac53285c7064a28b41b2913f036247dc299471d89ba13a4226883b0da2461419385f10106489c6f986d1036e0e441a986fd017215842af85210db2176438e865f09a2473c8fb8163149e3bbc9848ebf14f51c768fb84d11481114628d845089d30a1c141844d107617c42fa80770dbe13742748a03294a14ce2688a5a89d31b44a5484d709a2281ca4a8a08889b17b4368844d09d214cc94d943c8a6713a4226883b0bda1b4436f84dd12da0a14530923f031214c4268940b296e29fa274c44d10761b4436f828909d2513491f818912de14c426c89dd296e2792274c289050e113436884dd25362582226c5ed0da214cc226943d06f651a2226c5330bda4e5437c8533281a20ec29885210bda17dc2ec86df035a13745228a6b06de197c05884d1281629fca4b844d0766131420a8cbf022206443dd87b70a061c74365923b09d22a1a299c83b0a6217dc36c86d10bb21b7c14486fd0a6651344b789d30352279426c89dd089a525c26283b3032206241c887b30a6a140c91d89eb277227e23d9c3530fba1f7c3d8880f081e0f4c28089eb26fe27e2299c289050e47d437e8289281a0bc441d85f70da2176436f84dd12b625744b184d709a225944b3844d292e13141d98111032206241c883530fc225a40ba8533082a1ecc40789710c7636624b4c5350a0648ec4b493b912e11f8636887e10ede332414b91cf12bd5036a0685ed269e5164a06934f0bda518c26e927ca8c70a1c14491f4a81b17b4a06946312da0a0450754638bda13744fa540d8bda27d426e9470913721a418188dc9077226c41d807729323f741cf83a101060f4241dc5ed00ee20ec7ee94630bda5032a31c94f05122152a06d40d09ba21eaa06c2892467137441e483b907625341448852907720ec26e887890770a2426e883a913717b403b923329323f74a06894f0506226a44cd463121609fc44c546385060a1c445540d8bda518a919c0770bda27d4919940d1fba518e26e9462a81b17b441286d1037a06ec131818b064e48fa919c5ed0dbe50349198fdd28c6134c4268289126148ce0de81bb037e48caa31c87b0506216aa27d46305064fda4fad43713e9503636f8121281a13241d08fdd037606fc177540d8be217d436f83a529463f740dd82ee9b0b51bc141828913111f56a27940c88af146422b45f98aa615642fc469d8a4e361434e87d4823b0bac174811d03c552de22684c4a96b130424b83d0a3ef1b9c37280df0152052c05391f6a9670efc26054b1837606fc17454af8b6e4d32a56c3a707a11f563ea87f2a95716b42e854a9863246122f9c3bf292d17be2f985eea0a34144235904288a3114463b445788ae31da9cfc1610a89206640c939ea94b0744a5254a7874a0e8426054a582420bbc90694a3837e0e943158564a94302e4a4e534f86324d3ca4fc1d1102952767678083244e02449d8549b878e01941775499837a06ec7675497889a1302a4ac44d24192d165a28271168d524e06381a2a9230a5c3bb548fa91e0a04136899aa91f2a941388986a91b18f431d8afea9170c1c11a5489812a08824d5cd8513563622a43c6390c7628baa41d48316b6521632082349327264c41054838c7618e459253858d360cca967c363062a206a962c57b0d151af628986410d793cb61ea86991e4f4de49e4882a905b2dac8e7882c900f07ec0f58f2680ef201c21880769e53390c8e24e37844e3cb24c5c6ef0c723ca24bcc4db1381201e403842d00ed201e03b85ed12f238dc403826f1315201e4038979134238de4bc880700ee17b45a289911c6e09bc4c6899c9c6f06a44e686d10dbe0d9437985cb0a2214d43ef880f28fa38dc4e5862f0d152d164e38b4184de265a4c8c95904de25824c6c701034e1444967938692f3201c03b85ed12f20a141388b2292f3201c03b85eb0bda0a141388a1b168e2d045a680b1034a1b642ec83650de6172c2888da30a6a2d143ee87df02761ec440784130d7a0f4c32084ff0a362d0a403c9791322201c11a8077085a201c962895b09ba269a403c07712f226449628807085a25bc409c6d1102627c495091cf06a626fc98789f8900f01dc216880706e24b144bc80770bd61b442ec938512c625ac29386f9239e06cc4af8971247e51f434d8319104226343f75385a58a25e403b85eb0da24a840d98353247e0c6426e89d1136627cc293865f0dde172c4dd52db8672087a4c9c65f27b9263632f895c900f4b1403b85ed0bd6264c293895912f21b442ec898b29064e144039269131a0c7c1a9836f1336197c8e7898f25b62672a41c5ed132e13744c8899aa58b09c403b85ed258a51fca40c42d14454b6e34d86ef0c76172c96d547f8bda1b440d692a1239e0d4c50c930f14514b16138897900ee51fc962842d0bda26445b552c5a8fe09c403b85ed258a10b459452c5a8fe09c403b89790bda1b4495091cf03660d4c91f8319085a20b61878b33167652040898cc90ee62db42e5869b105a1bbc962548196660a5c59d547f834a09c44bc807709ba17b436892a1239e06cc1a9947f27664c3c59f547f8bda26445b9547d8df20d942e5863b0a221af254ec01d002e)) (q (ReplayFast.packedGroup 6 0x9b44c185eb13a2149c4f986ef134e0d944bc89b30cbe08f44dd49798da20c6494d483b89ba0e4c1368241026a01dc3688b6929562c4ca548be5239e20ec4168c01042a4e4c6eb496984e20dc436885d927ea27dc4cc830f0366473c91f89bd06321a6c9928f01136911364ca8281153d0e4e120813500ee1b6436885d9072611346f085eb09ba22bc4588b6d16a22ccc51e86ef239e4afc293865f08a22cec59483531d7e2d92226c0771bc2137445788b1147a1354a4a8b60872704d426d84dd16ad090609a824104e60a0c2fd80770db21b442ec94ab07262a947518b73036e0e442e3896916d6113411a813516e61b445ad94830ca603fc82c91cf02ba20b48e24969a30a08d4a548b37036e0e441a982f116e613645ad86f1239e2cfc34d936716c6329c5b3937f239a4db21c9c393026a10bc1204841844e42c2416c5b7043d0e4e09a8273050e4cfc120827305061b440db839106a6137455094a9105a2ca2120d3ed04e60a242fd89c909ba4b4426d85450a3a265209ac5ed04820e4c09a884114c22a34142842f12d9210609a839304820a1c1448a5f085e258240acc2f050a27ba09ac815085e20542f6813507261b44a1e8841050a136c91789da9083205422685ed026a0e4ca1e883f89b6305a40ac135072609042f680771922250c4a08c93185e3f741b1828504fe0c544f78b132816020c26a8c79292a2f9493981c7064a083a226c6d1245d04d6226807704820e4c1418287085e06c4a4c80b90bee1b64618890915c6302c61986f71fba171c40a8451184e1a6428583d511a617dc6058527121206c4a4c80b90bb2027c05480a7026a2f541b7865f0fde1ea420348159862115e26d8c14889b0a24143839304821b444e3922f07260a1c144897928990e4e12085ed0da20e4c22b844d245e2a32226c4570da20e4c120844d245e2a3a22bc0770da24afc2f694ab072609042f8865308ae2a4c5468a37152a34c49cf85cb1029115e36892bf0ca601dc2f694ab072609042f8844d151e08d454b8a77273e171c3208814889b0a0c36892bf08ae0d4c8e78393048217dc2ec842f08992056113823b25d23fca226c6f714d228347798a9114a2149c9a785c70d36113452144578da20e4c120807708ae0a2440a922f12d5115e36881b3247e0bc495f8353239e17b42fb86d90bb221ec43c8a9314d62a344b68a37152a294c7ee852705021bbc34d8a0f269e291432f8ebf26ce2a1c22b8a7e902b1b4495f8353239e0e4c2fb85d9051251c44b7896312e2257c9a786f70a4e171ca43869b12ba11364c986b4872717b4120844d102a324493481b9072617b4120842f19210e4e1a9837b07252056120844d102a10bca4c80b90da24afc11a81b3247e0bc48e782830bb22c544a38c9518064d3c378869b17ce4d9c63d808323ed2056368823500ee17b4a5591cf051227c4a1b89f9137e4d3c2e389b7052e48bc4ee865301fe190489a936b20b11136120844d107e210421786d10bda2f348e78b890d360db437785f7174a149c36c85d9102a26a45bd81a50162197c08987f10f7206140998bbf0a324cbc98448418482113441f842f089a1b442f680772956090441f92bf245e194c69884db0a8a276c63681630146172c7f9483f8bda17dc6278bc50a4e20ec5f2934f03822c4a41dc6d1178a06cc91f82f102264d9240ad34f27ed1a7611e823b1ee1113637b8283048217b42f885f700ee1b6437286d10dbe113405c81b7230a0e441a991cf29561a741938083085e489c6f980a902ba029c0b1814b0a824e4ca4e9309235e1c740e381d3107e4e743b6880f102a2f245c38bbd0a164f4240ac353293202e42fb85d901fe205441d855f23ee009c07884d502522ff414b8f40907f2fa45ee8ffb17c520ee7ee8651074a0e7c256481597be30ec5fc8c5f0cbe149c75f469d8bea1b44a548f23244e0f3421784d519aa2c0a299c4d516051136226934f0dee0a2412085f70da217648e7869d245e136c2a289b11372273c281851906de197c299469d8da24afc1a986f713a226cc4d389f30a4e197c2e389ba8a671a744eb44e981564712226c289050609042f68077108220fca228fdd25aa0c9c144828309b613543ea949512fd09062f6807709d20904549844d14c209fc50785ed0be217d436f8533148a0bf42688a7f146e06bc29886d906be1e34a058789194e1f9454a93b9150d14cea5287e0889b17b427482411526113441d85610abe1b448c2853301060c9c26b8a75292a1f862688a7e8a671b448c282f1036e0e442f68a370df202e42fa85d9244e3c8c8e791f7269e2a545298a7f26d22912120c4e90bda17c42fa80770dbe14cc26e8c351d2a090490a82350e020d7c3c687890fca06a429a8511192d0906a529454845708ac1208229211d08ae846822b227d1ede12e88148f674e649cb4533889a137436881b707220d4c27485ed192e06a4986869b239e3012274c44d0bda01dc3688283050e13a42998a1114c6020c0db9227046a0e440ae94ab06a62a5c8e7816320aa2952299c2870a6613a441d8c390b8e30e40d486d9046a13641b28c191b461144615471d847a089c8034533889a1b448c2883b09d214cc1938083036e0e441a982f1046a06a437e80b90ac2157c38e8113239e47dca5081c70f661dc43f2853509a6144464147b3a76e) (q (ReplayFast.packedGroup 6 0x3bce14393d898b7316c86f9105091e4062670c54719c13bbe1b086f51cfa4e1a751c5b907cd3a562d785ce9d0f3ce41fb8f369c971b6436686109c47048466a920d166650ea703c6cd0dae1a2a6f9c0530e6d042637f931706fd040e0848003020537961ea85df0de2171428586990c0220243bf87b909d605ee0bd84129bc334fc7114ddd8dfa1bcc61b4dd79f4a08bc8404d95a1c23e941fa90f299df00b46774d9184e636525f5d1c517d52fb62db8bec86070c0c8244c918cd6525a641c0311b211c66017871888a31a7c22847a18ce61e82599c595284d2cae2da8df2883b2cac20e49338cfe1a0c884492d9666319a099c133126621f2099c13310ea1354496413389ba04ca4d9cc8313652fae5f591c7045e3e9a5b8cb710906121480f4c8b926224ec21c8924990746c412482311f0931fe58a8b0309aa283241cc8391ff2121423590529807300c632419da202441485c819d20312efe02d8bbe9023064427e46498aea00ec24788110c91317e7d281f11ee9316e62d901f0912404262dc48d09164392627c0b901bd30162c781e09807300c53a8a7f899629fa601c4d923d12cde59b8c3096d31bf49728606900f201c5b44c01980228442688a0898031374a0d4b3b96762d225ffc4cf16052ff657e84dd15f12fb62c78e8696c315bc0288b6097d708c48e34be99ec22f9e1008f3c97cb2cec97f4bdd8cf6379259dd2ef1675201e0fc8806911b216444684d311212f462b785730af246525dfc58f03c52e96885848f20392e1e0f88d14970715dc2bc90e496e707d47254b6783de2d9a5b8d0e5090e40425b4cb7116d23cea5b8c20103de41825b7c1ff1e752da610081f11e49191e30a864696cf013c5b04b6384ba094a5b0c02f243e07125a9cb53233211b48c54b5388d6120c8d449eb837e27aa47dc03b091e495a46dc8fb11ea236c17e871a936f26dc5a8c247045a420a119c2332362420a4dbd07b0462435222bd42d08ae26da4d9cfd3045e426a44dc89b13652d2637f8384966f307c26a8a5e936f2cdc52f489b936e0c5444d4b3f81c62e0a59dc6ff0c0d2cde26b8a589667316c2698a76830b3c14957818514e52cae1d0839f07a12c1e07c84aa936726cc43f4aa58ed21cf2411c5110a691df62da841907cd0cd61b6865f05ee0a5c41787730efa05e66648179066903de7ec80f71046100c1ff9186950f14649764a7189a2270a535d1d70991294626a8b92949f14649844a418e7e1ff2512c0b1015e2d424f7c21105b208324f5c9a9004d1d463a8853493cb0efc66a458b8b1627944e5830f12c12796183830912dd162e11a89a1062a256a02ac0550b15275e31d863d13bd17ce36f85f30bdd274e66a8324939f26fc5b584d316c526fe26e84d516c126ee07784a4936f226c17e88649367243417d88ea93531b9c37280f11c0d266e1048f0a8fc351744cd87e11519266e26e84d518f1264e2c683c693230fd4821498b8b8a368a4afc5c52615210631082a680d302dc034483f80c604d20ebc1892391006600c80150016075c8ec80689077529c9d0482d917a243431d8910883b10742c683d0826b1b9c36c86e50da204d23bdc5b507d5023e047808d03451c8e37386e504ba097c391444d889a09c44be47778dce1b944169489242d0e4e07a833b0545094e2db8220848302640d14135a52a079a089c23d2135033609a811310760334a399474819b03342178113026a20ec1208a9304e6289a120c6d1019a044c09a883b0d2a52a40db839106a617648e78241144a28545148a231432285c37b863b0b8e1484a33424186e209cc5228a37151a2a54529865f052e148437c82150d361dda0c2c4d114e104ce268886e822720ec4af826d0482033409a80770db21b44a55811315462ae458d8b19036e0e4431d91cf105a2b547088841238a0854328865302c642ac228850b1619044e41d895f04de09043688113186a04cc917928c826720fc61a41139076257c1b88241019a1b6436885d9036e46141c894a905e20d4c8e7899113160e4c6488c9717d6301411a852103521bcc34d8113052e08549b3833318fe1de43bd8ca70ede322c164813304a606124c8c83b0482262c1c9942e931710bc0664979894e12bc30f865092c70c3c556445789ba115a4afc1351076090403b94ab16de1b445b885cb12be0e4c8e7882d165618eca36884092bf172c5a481a706c64b3c3c1880f13162d6426e922f278d20ee21880cd90760334138827312da09b44ab896f026a204c4b886ef0bd6258c29383710da217648e792a112be0d4c4ad89790d3608544ae865f292120ee09a80cd12b20a24512948112b2204c144947f1449204e4c88271050a286a066c1350482264c41d9457085a04d44c9883b019a09c4120881328ad033609a8241132620eca2b899b085a04d45b5813516e61bcc2f58b53034a4d8c2ec85110b96028c29a8cbf0fbe1f8c1d987ab0e62102406683a700d60f424c9c9c912d2264c138826f09ba10b44e3499392d2264c26e8997085a27224c9c9c9050a264c2168b46932713744b4c96913360a145a5496984e209bc4e5483b8726090409a883b085a4fd241dc393085a090441d827113ee18ec3778393026a1b448e7922f12d220b44de8653042a377241dc393048204d4368842d09b648bc5ac439390760e4c26e843104e2) (ReplayFast.packedGroup 6 0xa5416f82c9148d173611a8a970de60d942e585110d7112d62158a8f035a2a5c1448a9325420d9c1a9930f14a90aae31282aa885710ac4b78289085a2a4a215c433152610ac93484b4885710ac25ac28714c510ae54b842d15261bc411a840f25aa1c341a980b923fa09a42948379050628449a78209148e489c2158cc514da48048b985270bbe1bac32d836702c64c2452a8ebf1511103e2e68a63096a0d4c2078a8f0bda2a4c36885d906ce2a5c52a80cd0de21a6c2e386551006203c35a91cd245e29da2e6c4b506a617b454985f714da176437f85cd12de0a440d580b1149a3c2c41887890f724aaa2e6c40f085e2a3a287c54b0b9912d62078a8f0bda2a4c2fb8a6d096a298c2878a9690630a445f2450f8db2176406683630b8e499432a8be5151220240ba8a4f0f724cba25ac40f24d22a3a207ca97081e14449eb440f952e03342f68a930bee29b437e85310a4e1b642ec83531062298c32a85c71012200440187b9101e4dfc544836714aa4f449ee85030a1e4c2463b8a7707a6112c20784b515014f5e54b80cd0bda2a4c36885d927ae50be2e28b68a7af06bc95f8a62906317b454985d910622f942f685c915254b361bd823514564f7a90fc4af19d612aa853c1210ce6484c17781d10655420e24e90518afe0ec225fc4bf078d03560d88168819f033c0ba80d4a08b120423f901e949b02c49eb42ed86560bb23e0c3f30f811e9605887a48fe71c2c1c6411d843a087c00e811c86db0db453b81b32766281c0e08a2e8cf302e476791fd034617d4a2446038a8e154c32b436d8cee29e45178653290e0d941b68a3f1dfe29341b392a114ea171c2e9917a86db411453c8a2f06ca521c33b86530dde06cc1c5923f25aa0d9c3858a73149a29d4290836d0d36171c35a8829101e20148288a07269e28742f082730fe6180c33c90cca0a30c3414190cca08b28bc18c81c1140d3bfe1ad81149df71c1ca174ee58dfa4b32120c21d012a0902771c28f039202bc2f0881d264e034a738c31b0cd21a4a08ec5510ab20aa408e429981ce0a6272dd0a7034538be2ae854f0ba9381690f9123056641126f6c3132895373e5498311186936e62e485cb18d9359e2e485cb192d346e2ad854d0b99332666a8b330f41205e381831d0d251de633482ea8b7f28f430842298b7e37b43bc8d83045236e23bccd2d1cb51d9e06d8fa68e7b03ac342c041021d17f6828848508de462a19ac1a7035625aa196c5290a5e036c21a41c58966500a0bfc685038a05fc165c57b1b150a6e0488e4282ff05fc0e2cdcf044e38120bfc17f1dca346a0bfceff0e7a0b0c0bf85fd059602443bc8e2f038a1d8c14d832d0ecd071616180390aee1d1419a81c48ef3024419c8767a71e1a1239ec5fd1ace381411d815d1a351a1677d823d1c0917f673882391c0905fe07280e302fd0cd639b81fb1c090b2e30b861502ff38bc78f8ee282f31bd414385c72106042208ac2f7052e1a6c377863b02f2208435a81150ef208c419941158c761a6c377829705ee05e441086b50d6e197c40b86850ad21d9c39e80390ede0b2c1818cc903e2161c0bf8115066a17f4240810114821672a31c70b0c2105e63b5877502f12a965528778a8bb062491f545b8cce1302a2ac64d0c961592a26c61f092e193a985c03f2615511633387070d2550f62ac8656a8771a7c9cb84fea86f06dc1c5542f86360e32a16c1430d4e0d3273eceeb08f23a7a1c0ce7d0701509e3339238a72f0e8c2bd9396a83746c430f861b03361312a06c4871ad5502e02483b0a74311fc9d043e5889632449c484c30dae19bc0c885d70aca0f94280532182864c8234fc69f0d461592992c57526494fde2e28e9ea7b311fc74953c79b36331a974cd9b25d236c29dec5af0b6213e2977d2ef262d4ede2438ca0a743121c6b253978b6215922d5c5270a46022c2d583dea72b149c29185250a4231c41df8c46a6d71c0c83d536982be35c26d8c5250a4236c29b3c2471cb94d961618718a6c71e4c3e692e4a64b11dc992533fa5ba0eaa992c3ab25ba4c5e29185250c2a1102985c093004d4bfe2928521025211bc27092af25df1ef43e452e98f9a1e7a972c12909c14b46016804f1b89366e29385251b354b3e3e684e0a55f148c29280e508854a3602883b68533186414c4f09835e3c2291ec3770cd21baa167c65b0dbe0b3c0e38268a32b0a148ca4d49813a3522346c6670d1948ee11d82271f25007e008801f015546d68da81e6a43f0b0c15a9022a42f0e9422792b2a2e70d048b951c78bda48148e38264a42b189415251f7a3ee24a44aa863d11ad47de8e689270c7623028fac26523fa03040f251e9802a02f40f29204a39b18e4a4246238c4e188c37551c99aea480405e91fca38f02f411151b18c3a186c37551a9a47a1a942de834ea32b06ac1b191caa26b042c08692b2a16319943318564a1071b1435a50818bbe181a82cc1ab20b1388e3398e22a0f7199c3455061835601bc1459059a77a034a5a4c29116914156383918487c70f8c21050538cce131a824d10508fa4392821c5df0211401e2c886ea9e8352347a04ff98e0a14e27ecd3d5004e4acc02d82689e8308d457e864116393c960d58be49e470acc8194f0b8356472a782d3bd01a13c0678282851e013c164e0828713b53c06a2d8c169de73bcc5cc82891341)))) (q (q (ReplayFast.packedGroup 6 0x232c28c83a8a46721344a888cf29ce06cc2af854d0ab64ecc46b86510b9e0a242e3910b20ae47da7f3c36729b52546a76884d29ce157c2a680210026146428e86571a3602ac4a88929124a171c0518fe692a3346c1cf83a32466254432085cb1cb148ce2e4839f074a2d4a53bc5c516a529b653b8a6c8b0706940378582a3ab1cc43f18534a3a70b6c0f24efd86ce3bf28e3c1b32765467626a8234922b1374269891b29c624528c0c52710d542e6385854d0ab64b9a7f3c39f1fbe0e8c7f483a528d224841ea8912909b2134428870d0a9a00842ad9269239e058c77ec5d504462faa42ac5c727a12136426923310a9213642681b30ab61c1c9d985631dfa473c8e34efd8e0e1534010855b239e4afc2e7822302c62faa426c1b3109a490442a484d87420e9426484d110991eae2a6855b073e0e8c3d549038abe15341cf83a50ca212923d5c15d0b9e03da35cc1b3274d18e61cf83a3074a316c87b910521fe139c49046338a9a00842ad801301561754a7045e3a1720ad488245898a9a156c2ea440d8e164b021d4c3d5118d0e561ca8909085a53ba1cac84b29ce23fc2af854d073e0e841d183a5035a3f9c28187ab120a4c84478839512221bcc34d85350fbe203c2c4840d0752243428d89010c9e18e435983f323010ea6a778fe70a06212c0d689110de614d43ef880f074a0e8c3d5890526420ea447845899fce140c42594e711fe06b448886f30a6a1f7c40787dd074a0e8c3d58905264223c4a77852727ba104448683a98e060ea434d86b906b622f2208c3a1074a197c32e88dd0992240a1cad4e711fe212c05881ad1fce140c77e87ab120a53bc1d183a50a36348c48889010d2e1b3437985350fba1f7c3d8880f0822104c2c485e3072a0ea62e092c0872b17ec1ca83a3074a101435983a908ee18e431987eb0fea166c8ce47ab9fce140c42581ad29ce23fc05883d50f5617048e98efd8f521eb43d887e31dfa104a3d5d4e711fe0f547f38503109606b4a7794f30a6a1f7c3d591d5122153ce37692c09fcf212c01080130156539c47f83a326ba241428283d501463f9aa77c90b10960a24a7694e711fe242c2ef884b29de53cc40486070b8a2442a79c0b10f724c1c1ea890529e314649ae54ef8de22442a76d4e7086953aea718902a9cf17dca7354e991e21a649908904a9cf0e841d180c5084153960c8818902d1538e33394a6a6bb04ec9ae54e1873e0e8c07b4edf95764c9c76f54df89ba134ca6f89270cce247aa6fc4d3294e247aa6ec0c523f5536e8de92bea9b30c6c33482eb03124902a6bc5470aa616faa5dd4bb1305535618b831314c9534e81b82c322f52e265c48b99179a0d5c78454d18dd613dca6454cf8af6528aa66c1b72481532e20b8d74a993188c23154c782760d0c93754c58e124bb2a61c7050d25530681683209ef713bc35441eb83d607ec7bd54bf8a22143457f4abf860e0bd455f54bd89b2260a2d6c5ad0b5e1baaa3dd47b154552ee1428ae2a927023ca4954b99472174aa5bcb1d162e1374509445b88b6264aa3dc825019a4b3a146d47b051e0a344b054a98c3e195aa52d46b12ad528e7ee85650b6647f24e5c9cb04fe261aa46c4d7291925b64b68a0ea94330cca4eca6509a63092a4bc7e105062f5aa48ca0d162a136c57c548d940e137457e546da6621deca364cb98a9232e2a43d17307121baaa42c0f9241951b6900826496f72deca3682fb05ea2e62a41c4d918f1520615d947f890a358a4b6c96d05162982a3dc95714060a44507547582364b0aa38c61f08c551be3838e70a8db28dc1798a6098ff31fc81a8483207131fe242848722c930066408c9309a62a525ebcc0118fd2dee5bd8a45060e2f5aa34c46b1fd5519e2c88667078d512e96183268d0b03bc342507783f607ac83b543d89da12aa9ebc07729554cbe2d9932e94e329c44e353af998a02aa9bfc0bb016a0faa22dc3a10782046c262845b0ac94d1ea3b898294b30db452c532fa71e087c04a82689ac715e46b1531f8cce1a4a967c0b904d14b0e33384c4a50308d488ec4dd145944362d98540906f515483d4103a586040a119c353250220dc11950bf8472091c1228fa6a05b19cca3d5021a17e0acc80f443f86b60a5c9b693af26a90e76028839d0e261c4421f94029513124c5444ebfa516167a279c5b909e60fb26b4cd4925be0fa23f6d2cf0f3d106e04b841b07d1190e2798ea28b8712cc2c283990cf611b430a8d69000a0eec3cf87130f361ffc3fa87ed0b86190a6b4c6150b0a15c4259867b088a1efc3de87151ad106360c6874a9513187c540c4ed08c529de15a82c105864082536ca6d05660afc88e4a6da0720ac48164a6b83a209a252ac2fb04f62cea527ca6b2425291e2a4943c90fb127432945cd82d2363c0b244b584a24fca215c4ed1afd103e14b910c866f37cc8d842c98a5a4d1a0b9c17314c60b24142896e85932a5c2158a8f0a2205cc531836308562a3c0b98a630172103c1348f0904fe4c7c5084173952e10ac207837910fe21f425a896f017206dc13491fd02e61a5c34d869914aa2a2410c852b0286068c03181b701720de41b3838b069a0b640788327024608245e0922682e7103c05c91fd042608d413481b7152e2a3c1b285cd104e20843b78775261a071c0b98171066e29541b391cf07161b4c8de82f12706) (q (ReplayFast.packedGroup 6 0x43c0b2476da4d20a3a377c3a1074a529c36794e30992219447584db09ba238491788e689cb0bc43d443818a060e841d183a506a621341c084c9294e130ca7186d703220584280855f0a9a0e7c1d2865109562384493886d124224a48fb83030d321bbc35b880f0ed90e0642684e510da2134272838129be248c2af854d0cae24a40b0839f074653c421684231242249468d89130b8a0f5472c82c3209913960b0884b05e20e042af854d20e618bc32888bf09ca23041a9828f0a3624ac47293550ed61e043c6851d1271216e34c86f50d6d13961c0884b20e618bc2af854d0ca20bc4272888311520a3c18f81c110b513961c0884b20e618bc17884e5051e23062a680210ab63bf2272c4e50a0622a445084d30a3a252a45fc2f10a060c6c147851b1142147445e88a91106134c4a548bd90e6134c49c48a98a063a5c34c8eef0a3a21da450c55f0a9a156c2aa886f125624dc34c8eee90970e042af854d0ab61554425886f0742058445088a9117a0fd47de82bb1ed522f61d083a3208e0aec8a648a9873e0e848a182bb2075228625988a1073e0e8c1d282bb1ede40fc1fa904a91430e7c1d183a5229e3f041fa914691370e841d2912d0966449a44cd12b1f6e0fd4891486985e63a5a425c3810a06157c012854d0ab60584839862f0ca221a426993c10a3624e44a586991dde0a3c1b385d50552172c425488b87420e9481384b32049221e33494c290d30e04281855f004a0e8c1d2886905524c8449b892b0d323bbc1b3828e90d30e041cf8869221e0aec0b0902290d30e041a993c102c2146c497892b035224dc4348fab05763d9a434c4011b45212e88882bb02c240aa1c0c16107022134425485589aa249a1c0c3530a06157c012854d07460e9431781610ca2235c42a82a705524c8419c88c70d3221a4178831b10c60a3c37a81a7070121a643494e3118612cc1d0888b1f7a221c7b5488b8cd20e8470f822f0492174c85248878256218a434c6691c3e15342ad83a510d23e2c2e782311fd521a62a6855b074a387c11782490b9e42a242ac55f0a9a0e7c1d183a50ca2538c4618855096644847d983f5225121561cf83a10746449488f83f51f5d21361cf83a5109a058441c484d88ce157c2a68656909741cc460482d8942043a40bc66905d11eae09c83488893149429184488f530e3c44d47679296142c49c4633816218cc45f94e711411986383925a8c73157c2a686512782195a319c0af0166211421388be8ac71c1c1c644ad8cd2205a208d21b0755101e13e88b0875314144d5428f851e24421cac16109550a3e2e58395121214441d4890b0de60a3c20887df101e1acc4348407105910461ca89090a221bcc29a81ad0862212a0c0c35d03010ea61ca89090752140c11f88a90bc21bcc290828f06e221a40d4925d0fba1fbc208890d080f134ca7543a98bf60e54484823f11524d7448285071a3609cc8814395885a0e5428e890b1a361714480855f0a9a0e7c1d2865716a50e56a62890b1a361714a7889050a160e8c8d183d5084623fa147c3a3074a1a6ca74423fa9ce0a3c1ca88ff0a9a00842ad83a3074a244411f92f70866088c2ea89092642172c3b385110de624141a98f2c847f0a3c1ca8911047e539c47f80b90a9a00842ad83a3074a242c2e785df0de2171c1d481d11d9e4b3c99686df2642241445e84ad06ca1d9c2819379067220a41748805063a033432a43a9851e0e54488890b0b8e539c47f854d0ab6173c1d183a511320ea4990890507aa43d21d4c8991222242c37885df11e20d7432a926510062414407935d0a06215211fc28f0862539c147839511fe242c1d488dd0a9a156c1d183a51222173c2e38563047e435487a835d109908fe147839529ce23fc2e381e90de2177c1b78527019200841cf83a107460e94319823f06ba23c499089050d3212b428183d51bca466c8c384071fd2390c3d48f590fde00c433091f88c670a3c1ca94e711fe00842ad83a3074a45b431c822325f61b6469186328c73539c147839511fe0e8c1d286388ecf00842ad83a3074a1eac11c916d044e1d9c84d484d8c7223c23d5c0210ab60e8c1d289b721ea1d9e1118639a64218ce1ea89048ac7242c48885c70a9a156c2e7801b0aaa222c0f2889920c643540f782450ece3cf21d4c28f072a0ea444581c111790ea61a9828f072a539c47f80210ab60e8c1d283a904464c8448289110d32158c21989090b96142c1ea86f31e4d158e14783951222539c47f81b1017215342ad890b0b9e171c256816311a512b61d18ffa87530a3c2af802525f61b641d4813928390ea61478369072b06c405c855f004a1534010855b073e0e941ca935d27620ea415385631fce4ecc111865125ee4bec36880cd257e1eac25643a9872a4d742af854d0042156c1cf83a5269e533432883a906ce088c97b92fb0f560334256c4ad23ee18e21d4c0b900424ec40d8801b0ab615541c8838b0da2234497d8fe704450e561ca934f036202e400d80210ab615549d883a925f6088c1b38fe711a20e2a1d4c1b10dbe1b4437286d9230a4afc16c814f235d0e5605c855f004a00842ad8555054e4ec47f3822325f61b448c292bf284a058c913428fa9ce0e54319884d2172254445f88cf2466221c14783a91012233c45f85df0caa235a1d4c0b10a061f943dc92b5260e) (ReplayFast.packedGroup 6 0x24ac28386f30d32228411f828f115a06cc1c0835306ce1adc4798021904208549a0401b9dca2022009c0250042004c275801b05fa134c43d81cd10f6027c281883d0e4a10d4a73885e85fb004c27580211152009400d88771286135417e83a310a210d40b1851b0cc2539c4a588bd080e49921d1c021004a250c0e6c427039a008400984eb115215342ad85c90ba2231c28d83d511790096010801309d600942c4822b89a21e320e6c917122a21aa012c01309d60084454801b013e140c1cf83a10cee0f44035816301b6057c212929d20e6056428d93b30c5e0a3c25681cd004a08ac43b8661122e252c46583071af908ae0d585350ea21fa405886330f16247446f82f327bd07364288857108a213c4348846804b1c0437a894a804310b428e801309d6006c0af94f1119e108c4368d1b073e0e942fe86f9004224fc2e2893a80430e8c1d2843907aa1bbc242904a8027006c2af854d073e0e94a71815f00261474216864f10721dac31c401387420e9426184c9294e006c0b186df0dae06442af80250042156c00980ab04564bec0e682228457529c367801b02c60e841d284c303121324a7186d70dbe06641d181910a020e441478021002602ac2188d1b09ca1084281855b04424e043b6832504551ea686190c507e6432a3b6c71b11b622c449c89ab122d13ae3b6801b02b2058c275828f125e1dc43d4839f07421c1c1c7831f07a2036c94e476d8036058c3b684eb8036057c27585030a3641cc461862f11411ea62af854d02be222a3c6c4d310fd0b3e26c82ce8ee314c42af854d0ab61554454884b123d162645f894682e30c7c105401b803616240b842fd8bbe178448b94e7116105c61cf83a1074a0bf40b886ef07f61dc47ed42fd87420e9417e88c707ea3fac2598fe28ee312cc7eb46f9923a171448c46ef873e0e841d183a50f1905c620083f302e10bf61cf83a1074a462c259917e82e30e841d183a51fc212cc7f24111a9be248a00dc17100361bbc08883a1074a130c0c883a3294e1b5c28082fc8ddf1bbc0b894e30abe15341cf83a51a361be443d88830a3a1714436864f16a51be6a5386cf29c61be431c922f0ed7346c1d094a70dbe0e8c1d284c3033210840c886d70a02538c2af854d1242244c49289290c9e0f546f285c50cf6469237ccd1b0abe15341cf83a508ce136c327895514ee253a377c01b02e20e841d284c303220e8ca5386d70a0210b408882fd88ce147a167c4d710fd04461d094a70dbe0e8c1d284c3033210840c886d70a021bbc1b781110cb6538c281876b10ee21fc439886b23021be41ea88830d324f243b887f10bca217c11f82fd059d1dae1d083a509860644a5386d70dde538c14a855f0a9a0e7c3b584dd1246194446584ab052e05841a688f48ed70e84a5386df07460e9426181990842064436b850129c613244a3893d123606a43d483d512aa1f743f487b10f164d0c45b92cd047d18e628e892682e305c448f876b125e10b449b839f074a24c468d86388ed705c448f855f0a9a156c2aa884a82e305c428e892e82e305c449b83530abe15342ad855510de06a428d892b0b96368a166c3f522dd05c600d85030a3a24dc497817111860b3444a43818e0e0e42166c361055a3c220b8c92f0abe15342ad85550ed5006e2af854d0ab615541c08171059a13ac28e892f00361dae3b58934803713ac28e892f126e157c2a6855b073e15541d288c3113612ac0aa886f131a157c012801b073e15541d1823f051e22b477d8707071e238c15381e7063e223c0e4906720d20fd47bb489b9186146c281862f11422256147884d8e0e4afa275c55f0a9a247c32b89370abe15342ad839f0aaa0e9443784d9125e10b44988d1b14ed0b360b888d1109a0e040b888d1059a230433084d310da0e040b888d1059a230433084d310fe0e0416688630abe009427582a71df60a3c1b0888289d713ac16084a1113519864a3894b11960d8411f828f11623bec33081b3276649fc473887710a222544a181a500de3b8a469c5e116d1234628e88cf11061474a78839f074a10b42118d1b11a2234c490893b0c73171431c8b5291a70e7c1d283d51226246421c85c51fd60fd48c548d1873e0e8c1d288c70b8a322c7f284012305231e1d083a3074a231a467c3a107460e9426794f1124210b42118929124a346c48985c507aa231e8cf84b32335230626888bf89aa21da445c65120e51dae26e886e89d70afc44542cd859a1dac27548a9909a248c432d4df10d9213626584cf10ed212e26c886e8f1b460c259917c8ed70fd41cf83a1074a457c259915a89d70e841d28fcb09663f3a166c3a107460e948b384b322d505c61c083a1074a1324a5384c329c61b3c0c484e50f1a538c1d083a5098606641d194a70dbe108448d81910dae140449e887f0cb6044437782cd0ed61e043b887b90efe1f9428187a9128e25546c4869907aa22dc275823f02e210bc216837b0dea51641c247a983524ee44aa478d87020e841d284c9294e130c0c4819907461b7c21081910dae14042af80250f1a137426b887310d621b40b284a1054e1ea4431478d87021e34a5383a1074a1324261818903320e8c36f842103221b5c28088771272245c26d89230abe00941d1816509420a9c46587a987aa44ac16091168f1b0e841d284c30312064401280130a3a))) (q (ReplayFast.packedGroup 6 0x1ca43fa807509b64ff22d0c5a30a76168243cc02d1b8916362c690068027004ca5148778026533a439c01329ad21be009935e906f004c41b486d80265152435c013287521a6009930a8d3f004c34f43e580260f922dfc0130b7d219e0098fd890c7004c89a486180262f0209bc013026d217e00990b090bb004c9914855802627aa2f9c0130be5006600980188bdf004c2f7462d802618b2429c0132785212e00992349093004c7ee484380262f2a41ec013147920be00991d88baf004c2eb40278026009a2b2c0130ac920b628c8544902f4fb4a2b47f183821eae5db82348eef3d8c1618f928ee7189c27784648ebb09748e24751847608f47ef4561847608f47f941338ac2153c2ae855702651c8e194830102f51b2e3338e1e8a9b1bd441e443f88fe153203cc079087d1646020882c866f002419b44bf8a5a506a174c72305d10e3e6ad811486e3164425f4335835e0cd21adc1ab16910d2e3808ddc869302448b943318026093c08992b2860706b43a842e98b6e1dda173c20116c10a3e17d927284fb4b7ca2f417d83561cac398875b0f0e2074360817c84db08b47bf417d84f20e12098c0a30b92498208ac113022a085409881bd1c5e05f484d411584fa045408981bd11de09bc71789b682fb06f411e85c1136d04c60988115037e06f41b187ab109504c608a81bf037a243c098835504d904c60898115121e09bc0de8131113a0a3c0e488ed02fa4d2c47e428f82260454487826f0fe104c60898561037e153c0de88d504fa23f410a9087052e0ad4476909d0262194213ec1bf037a1eaa136c7ab11f9050e384922e826306fc0dd831d102d04560a1854f0aba045451c85cf0261050e0a1854f0aba045451c85cf022606f444b826d136d05f60df81bb037a0d2c1a486d723e5050e2a7855d022a28e42e793b524d204c443c894d09ba2502098c113037a09cc4db4115822606fc2a7855d037a218c17382e9022a4a84474828f11b2173c2e3835d042a426a08ac115026204542b081bf0a9e46dc2b18650826349ac464838d0e0e215208ac2e910c6044c1b8831f071e17843788115108608d443080af0cbe069442f813111761a6c0a1817d0d9620bc3ae877324ce0cc418141438226178405781a504fa0dc46f492768263044c1b881bf037a050c1a583490262231208ac1bf037a217443182e9063e153c2b08651071e044c08a827d037e06f4147835b0c76435a1adc1bf216623e208ac1bf037a0d6c429811510910e3e1c792a111990e3e0df81bd2542253477f828f11ed0ba6433886285cf06fc0dd831905d20b9c3678189071d219e440886712a649a426e894882631a5c098852324ed219e18f856290cb06cc5cd48638226153c2ae81bd1af24a842e789b690bf06fc0de885d851e21721adc1bf037a210c1ad8849851e212242ec85d11760d7446a485d86ca0d6447e48578376201a42ad34510c1214637a9194909f02c482c484b921e0d744774847a7820caa012c1ab004920f61ab8f0a8f830c448304113822610cea4c81bb037a47ac3e04113822610cc3bfc55d0a9e174442341138efe10cc45985c9114e0a1c2ae854f0ba2044c0df815d203a42f4159889e8f8315742a785d1037a007c5f54433907a1dfc4538433085a22bc4258ba6886710cc0de8e2f238910ce41e877f114e007c21988af109e1f04784484f803e10cc457884b8a2222e2423c1bd17d5044e41e81bd1c5e26dc1138112908b089c11d8f84907b1dfc453835f113d20c628194c48faf45d415a91188f83227c3bf88a7060e21723bfc89f0f82228c3eb88b50efe229477f88b88faf1f5c44281bb02e11fc60dd905c8faf070444f47c190ba06fc0dd902d11561f0418d84d511691f060df81bb05d20b9c367945c8f1b1bc42e386b48eff06fc0de828e89cb38bc5f54143828613923b8c5f104d51db637d90588ed706d428e81668ecf101c348866906411c961b38e308df3261c4bf84d113051bbe1a683490b764d32330ca370b8e28ea31cc60d0c1e46c2319c5870ade3a722aac03b0aa9162682290188abf19942cb455b807603942aacedb07551536241846d231113ae23f847d08d24632272c1bf037a1a9c1a844cd9f3e436c20090f4851b0a344b6443f83a601a221cc50d0e35101e381868a874b1f5c993881c87470d9c1c643a1a28a3f0a1cfd1030f8243c217ed1ef10690b3e0cc8420851f0d9c3d5417b9f0605ea11fc30b062e08d20bdd079045e3e5a088c0b914d500863dc877f07aa05ec982401380260444010823f10ca538c481423f82220084a7182ce8223004c1d2839f00420e842618189294e1b3c29c887729c6251c26d8111094a157c2a686508457413c820846f231100962ef88308043004c2af854d0ab61554010802510de24bc9df8903126a136c48f41cd88d240fa012c013004a240c0e6886d099a21fa0e6c4cf10a90096009935d277e22a443b8939004a232c147894b0e0e06cc1c0836711ea39c447382f5087d0096009935d073e0e9425293c10c5e21dc49c88cb12961a643b38eee8043004c1cf83a50a621dc4252862f004a134c115935d1106218c45e85070de6008414781af06c24b5c42d40218d3218bc1bd81b3047e0e0442f835306ce1adc0108866804b004c1d2839f0ee21294317855f0a9a156c2aa886f09ba24d49ae89371186) (q (ReplayFast.packedGroup 6 0xacc71348858076040a3f3ceed1d861c462599220820f14ac29681071cae09446b046e98a5a14ac71d8e571dd917fe0e38ebc8a1f022468b44e78162177c2e387e6896b00e45c343db84e22d0a1ecc27b17c90f5e68581e484a30b0c7784107820e35dc15a8d42844b177c0c7c1af1135041e16182b31c7d04162ac850e8117063c045810507f20fc408382251ae60cb46f886e5034214b429783d1254a09a49ac88de844b041c0c7810507f2089439b805d038e1b940d083c91a1e09a46fb9359044e370a112c107031e04141fc86e5034214b42958225079e327465883d71be64bc40e38cd304d2139c259935916be094465543d787361cdc04386d30dc214ac2978ce90d1615ac33d83d919a63c1c78f89d5196e185c271880d0fd60f5c1ed8c4a87b314b429585fe844b041c0c7810507f21cdc04582251be62c04978802d03ea01441cd85290a5e10d406480730e421c4c8f08cf323e20f6412787111ce603949ac8e0104a23732112c1070e6e022c294852f044a275445b856f086a032425a45ff89ce31d225ac05100d634f4017807323f21ca425987fd1de20f7633d8834844b063c082808b005a03f439b80510736140c36985290a5a1b8429581290d1622843f087c7095219ec2cc8f1f10f238fc39080e30e261c441ec8cf2820f063c08283f107ee1cdc04588cb1d420cb41e48ce51d864f9c7078205044a3c34083856b0cf63bb441a8f070ff627543938878844b3394296852b23c64bc44ea8eed283204a42598a7a831f14ac2978e4511920f9a082c737011614a42978105119e3a2c76c83ff0ada344c21a832d019233346fd8205044e37242d99359049e17445b9857b00ba3b7402884891af504160c788d10e6e022c4658ed9065a0f246668eab1bf617fc1028104831f1cdc045818f044a3b642ff8dfa831f063c1e78ccc831f1cdc0458201031e08962be85d0831f04141e48eaa820b1cdc76c85690209022e37286d301161842082c0510e6e021c2ce87f50ff61c4c39381c510f2238c765408b811614bc29584b507ce140c0c781971bf60414745843107ba089468943dd8a5e14ac1f380471cee089c6e44105811612d4082439d809e014402e41058e6e15b4297852b07ce37ec04385fb03f600f42ce87fb0f2a0eac113848b09122c04082408b9daa10c41f883f90bf6237404583cf11c23422045c73711ca34f439b80870dd21b9436d86d30dc2239c6f88cb1008e0f242b7802f1cee165c6fb859d1b5e22141ee87f50ffa022c70a839d0e9a4d944718e0091cf1cdc37281a10dc2239c02e81c70b2e09a41e49359198636f42b782510e9d239e2a986e90dca1b6c36986e10766165c44288e71986011c73b82271955239e39b80870ade16743fe874d0ff61c9c3fa871311ce3a949b2823913aa057472f48e7808e39dc0288737038a21e44ea8d53044e3732472c737010e1ba437286db0da61b8467c8d73193a0f2410285971a1e22140288d2b0ad616743fa87fb0e261c9c0e288791a2e238e78389d491bb1cdc043801f07f212d42fd88dd19f235cc2be83cf0792159464e8d0f0c2608141eec39b0ade16741ee87f491bb0fc446e83cf11c300fc6f88e7711bf089c6de48dd8e6e007c46e805d038e12d4294852d100e083446f8b0109022f5c43694bf15f1237e294852d0dc2101c5eb48dd896a0ecc46dc3d111b315f42ea48d7962e18ec58a48d58862157600587f8896b15742d884b511a316cc6e482271bf512d62ae8503031e065c1fc84b51ae60f2468781071a2e3c1c0b341078a5214b42958106896b15742d985590a5214b429588d1086232cc1e4846511aa12d46fb81071c012356294852d0a56370c0838dcc896b1564295852d0aba23442188cb308ca0f3c92383c90e6e06842d992e10a5212d4758805d09ce09445af8a2109a62d9225ac5590a5614b465984650a5212d4669810789ce12cc08344b58a5614b465984650e6e17ec2818051040a235446b80fd10f212a43908df323c212d246bc9d502ba08b473648d58e6e08142b78dd50fea1c4c0e248d187e215742d98dbd044e37c22aec6d30ab9233e1fe83f71d1515762a4855d119b15642df48cb9196349c1fc8ed89197100c1fb8d1291931544295852f1d72492c1f488c9002a491492c88cb119a100c6878d2b1a2e15c42e18736919b140c693808901fa12a2465c8c90a06063c0cb84a302cd23264648ea108063422464c3fd07fe349a463d2ed13b12316288871a9187003492f447b88f211ec8b18d8f22f5230601f8bb8917f144478448bd917a287426e8b5a917b135c26c8a2691775244a468afd09b2284245cc27905162a8245bc4991ded19ae335811b098522d63c987910ffe1c547c848b3a4524c82458c40321c522be37885c526e922b67ca82b51f5122ae2e28b3a9153407c15a900a914f028c76f48a586a64c3a272c511174d007e0de801f09c9228e229810b094d22860c28765125901960328c54913f1bc431d83090d6a4ce4759489b850e2f9244ac13702cd223e04e85bd0441222e2ef82870b922f92442c1c71be64a52441caa526d9030e06180268e830d440d1825b259104fe37a85cb06c604fa335c4c119aa19ac15343b98e820ee2010c50b0bbe0082440c5170a72062435f487f8a2250ba43dc04901de126408745a38062500c02887a30e26) (ReplayFast.packedGroup 6 0x14c5e341ef80a62f3a0e4c0532511068e02991ae8343014c90c419780a64a520cac05317b10616029923081d7014c075417f80a61baa099c0530345041e17881fd19e22dba081cf571e9e0ffc78b40a180a6188c814408b94be132c52d40898112022c57c84d315e9022e26c8bfe8113281c50484cb1419021e42f868e80bb16cc10f888f0c15014e02e80a103de0e9c045817f0e6e021c0449415266e0f2c4ea8d8d0f221c540294089810e07bc1d3808b02fe1b4c294852d0dc2057c4ea843d02061a2c0ca408780ba0284259808b02fe021c4ea8089266e345a043c1ef00ba0284259850f02061cdc6c687930ffe021c11d82491c2a07bc02e8d8d0f221c543c987ff0ada028425984e31196508437441038e6e06146f94087811605fc68b94151e3e34ac2718cfc80a707bc1d3843d007615b40438053020e0cb42fd859b09aa040a02ec73700ba065c0998184832f0f34029418583de041c0f88d62826707bc1d3808b02fe0f2c2358184814317f42c880a10a5207bc29683a70da61b8439b81330e76143c75c8c57032e1a2c2558c7b01fa19ec0448d2a832f1cdc0f7808b02fe37cc250922113aa1c4c3c78d8c82671cdc0f7808b02fe14a42968133282a37cc76592210e261e3c2358d8d18ae12844ea41338e6e1b4c294852d0dc21a2c76e867b18f502862fe85910a5214b40cb87650e6e02840998d2117ad04ce0f7810703d2358a050c52d0a52065c09980530da614ac2978e4507ce15242ac80a1010616fc21a40a18a5e14ac0f7852d0a52065c1f3855107d2005439d8e451d5a1cdc37281a117ae47f40f180a103e6383c2008cf8832f1b4c37086930bfa1644083852d032e2e4c18f831b15662ddc2ff81070dca06842968269164e072405045ff8da61b840e38df30d15065e083852d146206a42958bb505e2014c04586e50db606840cb837b0e023c2429a83530fba1ec43e99343262a2c9c5c28269069a082474045fd820e14b42978ba08a1f07bc1d3808b02fe0f2c235843d282a143a2c8c1070a5a14ac1ea8bb483df16440f745c38ad6170a2c8c3cf00a507be0f786d30dc21a2c0f78ea5020e502439b41ef8a5a14a4475808b02fe07bc684815f1aa2041c39b8df3010e17fa0f7c08b02fe23ac2fe84a11aa216440f745ff976e12d22fec0890a5214b445085918e6e021c6f981070cee12d20c2d4151d61049638a8dd480a7014c092808b1c8205fa092c107011605fc23385910c5e17f4661803d1ac6049499b8cd30c2a061433b85290a5a1fc2092c4670c5e17f4661803d27521e5c65184ab086e1f6c09245fd88ce041c045817f093e12446518cd30072185407285fd088a12cca0f8737010e19ec2ff8d148bfb041c3e2873f241d1646233808b02fe33a424e8cc319d2041c6b187370bfe37ca029c05303dd0f2e045817f087a0f2c7528d7708d64cdc77843cb887a022c0bf848308da354499b8e9080a719dc08386d30dc21cdc345808700a617fc1cec02f1a290946394887883df041c294852d0f5506160838cc324ae33a2092c52d0a5632dc72b8cd2820f0e7408388f1030a1b4c294852d0dc21a2c4ea88a1058612ac1e48ec6820f23c40c2812503de041c128815d0a1d07be0f783cb0b220614045817f0da614a429686e10e6e1a2c0e288a119d2330c161849f194516461d994ac87970494045817f02c21e8c39f81ef030a0f2c6bb8ce901ca11bc094802d02010f2e16189d4873b238409241ef824a022c0bf816113aa061407e88f1079e1b4c370868b0a5214b40cac4ab114106160c283cb1be61cdc0f8856f024a022c0bf816111ca12742bf86570c420e7465b4185832a2394045817f282a04940b081850e6e37cc1e581ef1ae607c411d88ec83df15bc2c885fd193a04a4677925303dd17f62b784010dd233942fe81290ab5164668482491d410f2e2c883cb032a503c68443cb824a022c0bf87371be607c42b7808702c25054472887d093a15fc1e586770cae167c31087f51c5a232438987108b230e9c6f9873703e215bc0438195030a00e4045817f282a10f41d5878f0f221c4c38a86330b3a19dc2fd859126ae117c2a392f90fce092468b87111a1d16460ca88e519fa09241178e3b1b6615ec9e6419591ce04920c2c8e3024b2394045817f11e6061409282bf13aa02242c880ed02be33f2092c1251cf608f46f5412591e6022c0bf8b01032a0afc3108125165a127472f4125807a23cc2bd8df30e6e07c42b7808711e2239470e8e6d11be117c23c867702490616045817f030a32f415f8ca302be022464e418591ea1cdc4798df303ea021c472856f073a03f446f8b01030a167c3fa91e1039e0b1c1238cde830b14a42968184873b1cdc1ce80870a5214b44ea8879030a3afa47ac73711e637cc0fa839d011605fc23384a1093a275443c87290f2e0e5c15f8e5e91e723cc73f82bf1aee022c0bf808902be34aa479c2c111e507be017804f03de01d2479c2c311bd23c6045817f086e505499b810691df007411148e585620acc472473982521ce2476c737196237c4027856d19de494c43c48eb81163b140bf48e992d6259c268896e91cf022c0b1817e91cb237c471c9d511c3022c0b0817e91bf352c045817f0112057c68148dd85e62572468c12b20e9233e17a8bd49197021c6a6473980ea1ce408048c99aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39dc022903511d61d1c38a867b0b4124062ad85b30baa240c2bd85d30a96156c09e82390b1e024472187f30c1e17b41bc8cb31cee011488687eb068e05fc17082a68fd729b43f548b5a2820b0c817458f847208ec7e881fb0ba617ec2ad85b3047608e42ea857b0afa3f547e4858f1e26212e641867b10961e42422caad050e2ae23f9c1fb03f23d2a3f5cc7f1ac51cde33d8483116a320a2c7c03d047608e41e68fcb0cf6120c39b858e8ab708e4422813d044e42640fd85d30bda4bdc8f58cc50e9e424c0558e43008a3cac7ff9481211a15bc09484850ab633ec84b80f9210d1d3e02380aa8c63011c73b45a591864d4a1cdd34d0ab21544048821d1332083418c81e7002e1d847f341f79392020c551416f809e161c10280310ada1d3a09ec1f7047a089c11c813d02de0c641cd85a5041a0eec84d934d012215442ac821d03ce005c1538fe68b4b08f411382390776131614d909a87774a842e9439b827a07dc0b78319047608f411c88451fa64d4c00a839b041a342c0f3439b83ee04f40b7831f047208ec7e88083254208f411c823b1fa6211440b93cd0cf615ec7ea416f83ee08f41138239027a13140b783bb21363d348bb93ad111e52bc9a68091005e15bc8b694630b4a15442a48559043a0e6c4cc80c9036e035c1c887070fe641bc2c3804f16ce01cc39087290ca21fac3fe917b0c62167a3f9d2bb06590eeea5c83ba82df08ec11e8239108a3f4c7e88f1326a602543f9816f13311fce11c8845047a08ec7e99353002a00bc2b781fb0bf61fcc7bc8587009e1d3e3a7859d04e247023f9cd0b03c5131626280db0775131611d823d047221147e993532972230a1ddd2a1133107de3f981e9047a08e409e8901120a08341dd80c9085e13149ac8f4d22ee00bc2b781f7121a45a20fbd35901ae10c40e38009047a08e403386e103ee1a52262c3bb01ae037421784270862032448287f303d2089c11c90991e5615bc01784c5212a2436028858523f201cc39487fd0b3e3754143827309a22d1a262c1c70012089c11c81152822019c95282d905b6131434a808f01e604a401380451ffd0eee4e483bb26b252bc9a680911cee18442a8821d001637f48de43bb939210b42fd89050fe607a4113823921323cac2b7802f121a0eec84a490d8472089c79589c9196610943f99411254a0c7416c82db098a204c09489691ffe19ec022810f09364272482c7f303d2089c11c803f01b60f341e782091392204c2fd8e772132416c84a90930ade375401e88fc920308ec11e82391fa62404481c4310ba5240611c823b1fa22404789802f0fe608342b781e9139217ec21689031f960eee02885851baa1fd43fd87130e4e0eec0398285168a134c66d49038472211411e823b1fa64d4c04c85b3043e2724306860f03de1fcc09e81150b2a50442b2831d0af625a433d8fd4920315bc3f981e9047608e409e83cd079e020c1048fcb1f9227247bc88130b0a00f42fd859d11fb1fd43fd871321111fce48189728b9f00fc73b413d827a50dc2e782111209173e0418902827b2404108890100fa020411d823d123208e447e820b027a3f447e9890d0b661fcc1c687070b9e205c2bd867d1fa904f69a680910aa204f410e490d9392246411d823d047223f47e88fd30b66243448b4919a506241410880831392089c11c820b00b642646db88fd122a245e3418968922b1c0c93c84ad1227065c0f34911811e02aa487c0830421243608a890b9c3e1a442bd885e921315ec2ea4905920250dc481c431154504f608a802703ce04f414e86ee920325cc3f9899891fb08e447e48ff81da009a47ec227047a08ec846913f26b23ee2358c6ab0d62435a47cc57f092e52a247bc1b10272059a47ad1c3221523ce078812284eb265c13a89c691e30b0c81048eda0fe08c488148e78f66239a475c5770072393a473d399219523962eb84c291c7089c7b148e18f9a137a043c86d010d237e4f089e313ce270c2838f08919710f415348c98d3e13fa460d1d70c16395a43ec2bf0582407a425c7150b41210e08c80fa8fcf1c0c96047db83620cb2207c2f5081d1f4e26884dd14f51f1619c91d68c57018c02f813281f303e431587608ec708046b1473fa2d245dc86a81fb0476089c7e9909b01221cfc3fd8727079e1d0602391691e9a00bc028921c8e7f08ec7e980470afe07ec6ea8289079e3d341d8802f23f2125c25991708b1f15b42c293fd0506166a14cc2990566446c169858e853300ec1d5878f0ec6163c16382d30532446a39ec34502651cee9dd811908c91cde97193a88e2345eca69848f1ac5163e07e94250b1e154c02d820903be39e438894d305660c9c344911b0d1e065c3b08347001e4bec0424711a2ee1c441e791628e2312146b181fb21a91bae2eb810d18e51ba61b982db05b217fc04c81328dcb19a4a2946e181ba07f2029c0530e81019602980648db7014c5dc46d380a623022c6c0530b1918e602986388d1f014c90a467980a6524a2d6c0530b59189602994d08c47014ca6445ff80a6521a2fec0531cb5090602982408557014c15545bf80a619e22c8c0530e7914be0298944811f014c047452d80a6188a295c053236114a602991b48a1f014c91e44e380a6311221ec0530c490f2e0299376865b014c9c141fd80a6212a079c05301e507ce029884283e3) (ReplayFast.packedGroup 6 0x11564e3930d1399113e127811306f208641a0802702fe03ec22784550ce91bae97d86d123091a9635285648b1b0de42c692508ce347ec21a466da8ce0f422ffc9912099173e7b48f7107e63db22adcc1714ea0bec5f0425d81e6058c254423992ca277426e89d883df19c4336856482e707bc8e381730ba608e43d981ef269e0974a28423982e6084404081ef04ba471c497421b9c3223a20b9c5d304ba07bc9a780d907120c7c066817304120de41328269017a17fc10d81992416093c089808106620d9c3478223050e15442ac88630cea485c07d421b819a173c1324173841a07540f7831f019a369c06c838707124d3c12e85d303d2093c08983790472367490191c504b60a1c91786eb075e04dc10d869d02ce05cc24e856084370ebc1d691c5049e044c1bc80d90796156c013821b0aca0f2464846eba40603645e8875104a21a7440a855a847307bc18f80cd198a08340ea934f04ba1d3c06c81630a8a033466283d104720d9c0a5838706f2096c2ff8541026615648ff455b828e17f2143c653124a1582092c051072e35ec3c88289024907be0f7820b03a21bac2e987b304ba24120f7c25d03de3bcc480855b04124cc437585d301b2020414381610d3a03fc82b8f00850f093c08993bf050e1364780894304d221bc0c5936e9287093c08985f50be224c64368fcc8dd709742ad81ef0dd600fc98d93ae924732cc0558123011d16e62dc817e8dd709742ad803f0412505a0f7c25d0ba651640f78d9d0dd61a0c3d946eb819a156c104826901b2482c0f7825d28b2093c089890109b61374780828710c61daa0f7c0cd0ab609740f7455b84ba174c10681d103a6156c90191c504b6372c48091c5049e044c1bc80d902521a740a3816102a64efc09985fd050e136478094470dd5205649183d08ab7036412e820d03a2074c6e58163102a156c9df86310471156e06c816302960de49df83d1196610d406283bf0ab520560ab80d8850f2054143893084bb020c12e49418566444212ec20d03a607440ea821106f2036412e93b5244e033466292fb0bfe06dc05c824f02260de41b388610a82156433a4855846a28bc3aec4dd175d097610685d312821d7412e86d903a602e406c80dd06d233fc05480a710a905ce33d812902e5250605c8ddf1282036497d834904220bc410681d303a207a41bc8325128a10bc1278113198a011c01380d925f60d2405c837901ba1b840a580f302c604cc63b80f10792250a4a2c6870d1205fa4a1c0d9008e058c33b80c909520ec42b389431bc629f45338051106a1fec393802f00e5250e06c835312862e645e688bf1789250e06c8353050e2e545cb8a2d173a06a44c54941841a074c66280b9049e044c1bc83d101ba109c43092a4927f123c2469190927b4cbc132493b8b66159249cc37904b6246c9c78133126f0074091493584763f1a498c289138d24be06693ae925b089c848492b844e08ec3bb49298a8a10d219bc33724e9245e10c8916924f269426889a6924b249449389dd051231aa493c927051234c45d8492793ae268a492d1cd124a27e41448c96922f093c08983790446175c48b49258c7a47345e682891359248e1df843492430f2c0a981470ab5247e1a0817e923b031421a491b867e02649c74917867e04ca373c9170d0619fc8bc46d58daa1b9c3084919a6364f4a48bd1410cf644f21eec5ad0ba90dc61b883d082df0f74139816e8ddf0244377821c921b164c8e9490596f624041438289135e0bd44d0490192020a1c93e490192c20a2453047eba00240141f890028e8f071c004843d05c21d0e2d685648e8344dc89c83f122751cfea0883d08e23079409b86f9905e04ca2c7c01710cd15560c9818b02d11316853843b03c911ee2f68cc5120111e666a847588ea0a141408ae315ce134456f447593961be413f8a7088b705640a681328527268c1408ab084a312140948cef0aaa1e5c002825084734b7c21a41ef998a38f20d0c4250ba504f615d940081b308f411c822703de426c11d8fd3012204f4127917703f60364998906f034202e41348077019a16dc33b829323c21fd431942938dbe04549f991f105263d340269169007e116c01341a183de08f411c80d920de04f48bb8227213608ec7e9824f0c62458c0d08f4d07bb05bc1448b72834308f411c81ef04763f4c11384c481b3068411e8239044e07bc84d813d22ee07ec11d8fd30122036423a916322ee15bc1e491690e821cfc394917b0ffa0f7223ac25b22ee07ec1bc80dd08ea1b840a2862a88eb40dc2c7947f05760acc89f911b05a611763108299854a0a9c078832c81b3097412d91770ade07ec0488379022a00fc02d886701b203840fe80f3206e45c414c9163026e17340b494d308f6117214cc4791ac60a6415d913e834308f411c81ef04763f4c113909b0c62458c09e825b22ee07ec1bc8cb3034240dc2c7847528fd163e3889036834306840a8806303f911d615d82b3227e11d488d455b824604ca0f7c55b0b1e024488685d30b6608e409e824f1c861fcc4808747256232cc73b8045121207bc83691611e92459481a93f30e8623aa0f7c5b31212481411c87f30b66175430785ed032607bc1bc85470fd60d1c0bf82a70ce649441e8490188621d3a3a3c55b0b66174c2c789090472024472187f3120245848b285fb0862)) (q (ReplayFast.packedGroup 6 0x77426292a4925f11d414182e525821c0c056884482e705cc13f82811399237623a80b91bbd11d606c828305ca4b040a580910e121c0c36785ed015a390c46e843102ae11d4134880710ce066497e447585060b9496087090e0602b41bc825b0266048423a48dd815a0a0c17292c10e060ca4384843119e22374a5d4283925e02b441280b90506377c0d882e506f203641e78947049e044c03f9447105d251e1968133250a250e0a780f6925f02b41728283104a02e46ef83cf1b3a1d4406c8427240203dc0b081fb0d3a520419087b2850702447218091015a2094054824f022606c41bc80b901b2052c099882f125e0a0c0568825017209a449cc32126350a0e04880ad104a02a4127811303620de405c80d9029604cc2eb882f02ba0b9431588f305060c8467892a3127225062e48e1092732504818492f815a209404880a9049e044c0d88379017203640a58133105e0d24a3d862b091610bc387484586520c043d9428f81b20d4c4978aad13fa2aa411a92b1038e0a3a141c84504fe0a0c5cc42e581b202b417285d31a1617b448d837903660d9c628938f265e4aec49c493f93fa4d1455b4939817a04ca49ac9570512283a492d44f01b2514419389352226057479142e581b2246c05683690682174c68582e5124a09fc14081c11341249605680d912360da41a085d31a160b942d98924925f2ab41428974924b174c21680ad2976249438188dc924b02b4a5d85ed06f205fc49286730a1e2f5a492c0ad049e044c190890b11b90b962f68379017206c495881330c560794172860f02fd2376425900890cf03641a981732976212c4bd89251599212e142947713951fae17d8aca8917065c0f2417395d20a144c440cb93060a2458940ad82e6032c2f680ad25c2518c8f581c70e16062c9d98337091648ec3f58227047624aca048f8e8cd748a433547eb82e6032c96f85ed015a4b8405e94631aea0364245824f0226218c0b08ef7044e08ec7c48f8d07e23e1a245c0d902e617b40569463019647ac0e3870b25c2062c9d98c51066e082421681d1017a4bdc96f85fb03d2058c0ae874f195a32cc1b382a3095e10f41b6875d14ce38146f1884b0252391a22cc3ab0f2e1d341138d63056623ac845443d887a089c22c909f091a428a22cc48b091e42b221ec2270fd50c0e1138d6321410a86150848d091608f48cc42a1847a24fc8d540ad815a0da406c427d9826141460a41d5849e044c02583d10956485c13e40ad82e6032c97080bd015a3ca40568173019647ac0e885ed27a610ea056c0d902e6032c8f581d103aa10f4a12806b25c202f40c58193015a4bdc2f6824f02260d4c216808110ce0a84055817b14561c0c36586990d220d448df8b2d02ce146c2818459050a0c0c467cb97119e297a22cc45508b20c1c46e46998dae4b1446d443d8b8205cc06591eb03a2075497080bd0332062c0c992f725be17b4127811306f203641a9842d04220bc449788db06a203e41928703128a4b0c21e88cb1aea19646598d2302ce140c34c8285294224e44958b96927306b46d18c1d09a62972497c21102e6032c8f581d103aa15ec2be83d104fa4dac19248db8b5e159635085648b1f002c2c742c9859219bc2b24239a80a1682065c1730bda08e4a3180d901960d9c99740cb82e608e438588db0a8e032c9a79425118f06cc6284765939a27146d189c688b326844ad82fb133d113e2ac82228473032c0b985ed03d2093c08980d9010610b4040823925824f4c1e683cf084a1b3c73b92010ea20da419c821910ce20ec45087650436042c05185cf047a358c1598fb48473032c040807d02e617b41bc80d90b66246c463836906720d0422c820b03aa074411c85d508ae152c2bd860f02fe1a442558675097a113a11cc459041607442d980cb02e610b404185d50af61a44515823888b3032c0b985ed010203641b4821910ce0ce4463891b085a020c035824f02260d4c178820926624814056818b033203ec721946d02ce140c22c921708a61a641428303172e309c60580a307aa3ec41598f6c8607028c18186f329391a6622a83351e1227cc09f89e888ab27344e289c70d32115222cc50301b20d4c28f8459125e0a14045c08b127124be48b8f0912d6276426789e2922f24bc4e048c78b66032c040807d06f20364463820b03a2096c1b48153122e2482463c0cb0102020c0b985ed049e044c06c82f104124814997886f0332218c19c80ef02c24f1446386cf0e06266a463c0d9085a0d4c1e684c311be24e414288c7117e277a49ccc11182a134c52c48df81b20d4c46f82850117022c26c84cf183d237e46f84cf099625aa497c9c709b22582492c1ad261d24161a0836891b7362c960437197222ecc45f8bae8197084410681d303a2071c0b985ed0bf607a41bc80d9085a236ca31870b063e0e1c48d8425066e10c41b88349068245cc6c584570d1e24e4006801d0ace49b4065851b26e1032e087816709de20e41b689010eba378c5338e050196212c1288f728ebb1d7411a490193be268c4ee89b11dfe26e21b8c91b06f2096c099870b0bda05fc22b837091b708340e8821102e6236c19248e987a2109495248db8bda4f4c2d9842512124dac95288da88af15f46c5423981b20d4c22b8285047223a44b584db13e123a62868f0888ab115440ac1a912c1) (q (ReplayFast.packedGroup 6 0x116470283028503052c315427f8ba609fc03f81b706e6014c06c8281014e052c0ae821d0506201c0d1871d05db04a4172d473141d0a0e31581de850301fc1b380d884ff014c39f820c849f06c40b341c9832e14a203fc07f0392174c8e24243905e05ca0eac1c700120b6c18e80cd02fd0726029807f01b205742e981a30e3a04a434a41a3847a38da056cce7031602b20b9c0dd01ae04ca03fc05313920364551807f084e10bc1bb820d04222fb416d831d06d21c3c48f407f80a62a8c1068053139201fc6738e611bbe06c4056d4890aa214a203fc05315460834029934d0aa203640a58d871392079c03184e280a702b403f83cd00a605cc2f6842d23d64bdc9708287031606640e481a318a224342638d0b252e49045eb828104350726029817325c202f4794807e834702b40b985ed085a014c97b827f23d6093c08980d9034607240ee836903aa0cac0bd858b050a0a0480441d58e061a6428741c9815a01fc029817323d6342c94b41a380a605cc97080bd00fe4bdc71e417380a601fc0b981a3015a07249eb91c5007e021402d92c68393014c03f81730ba647f405e81a31c7a47120d1d2fb1d9e06dc37580cd0bea4904a12417380fe014c056824f02260de406c882501724bec767807b0db201dc121826680ff014c056837900fe05cc0d185ed085a1c2ca3191eb25ee4b840e381dd0316490462882db066e16b40bf88d90d2e072491d828303823d040ea824f0226218c7a0428381b20d4c1728283050226b499e89a68393068c2f681730e160de402991eb00fe4b840c58c5105b605fc34b80d92482518c0e3833705a64bdc21680ad06a605740e482e51bc6299c1028a13141a4dec4ab42e592b60a044fe41c982e6068c2f6946301b2014c97b816325c2064c05e92df1aea01fc1bc870b23d6062c62882db0b5a17540bf836724da13ec0ae869711b249040e3833705a610b405681c91bc6299c10284af052710f45fe41c981b20d4c11a81c908960a0c140892685072adca21930d1579072621e8292834705cc03f946f019a014c0b992fb0ba64b7c06c81c9238905ce03f8053015a03641a982830bda10b497b827f034619a4381850f0d2e05cc1b4930d245a06bc0d68454834702b4141842d00a64bdc13f81a302e614442e591c501b2058c11390aa83df07bc0bf41a3815a0a0c02992e10332062c0c9807f23d603641958369053e33fc170860f03450a7e36b833d05d509fea5d827f0502271a141c07f00a602b4127811301b2209497d86d900ee090e4248369053e33fa03fc053015a01fc8e2824300a602b414191c4851f0de413291fd00be122a141cce127ae47d2065c05f03c901fe056805300fe032c2f69463048747ac970805f07ad032e06c80ad00a601fc06592df0393058c49440cb86f206dc913814b0b7d01fe02980ad00fe20948f592e100be07942a3855101961c0c97341958d9a0d42065c0ad00fe209402991eb25c2017c0f2817306020ca42a98547085a33c4a5d828f0ca2212c496863b15cd01fe02980ad06f2036405c8ecf04ce018c271814b1bbd014e05680cb05060b940ca946f019a518c1438053019a518c06c89f5010a003401f8367289e088c6c28cb90c761582029c0cd079a036405c81b700fe09a426286e9230a1b340298a4f292d014e0ee824f02260de419c8219067e20bc029419581b202b4065828303660d9c0e482e5048611e438392c105da0a1c0ca8085245e010c02087d50ea2121434e42ed8be2230c111419581b202b414180cb03660d9c0e482e5048611e438392c1050e0214006917303290a1e00a858e84870364056828301960b940d98367039236741e6824f02260de405c807b00fe10bc09b813304061c1c82a8243276209a400e86df00ee3f3409188490c3e1302121d297091624342a3855324de45cc345801d0cae0f94091420381b20d4c19387b304061a0c56b8a11163a2c5434d812d26190726127811306f202440a585410da607242a885b7017211d413441eb83d6090c83b4195832a1c42065c28305ca032ca3780cd28c60a0c065946f015a0a0c176922713ea033406582e501b236749018205126a513c143830f0f660e24338922f086919c699880c50dd1032e1728283015a0bb491384790e0e4b04127811301b236749018205126a0d9c94281290d3a05842a287b701960f2426c87d510c619c23dbc3d123a21c46998843488f30334a319451064e1eca176c28301b20d2417684790e0e490418d87b70a1d11e623c80d905060b9406694630e22058c2a2891c8e2302b423c828305ca0334a3189f505da036413484c50dd233c449a84dd01951ba61c386e8898b06e437492d488f30de41278113015a024405c8283036e0bb4a6680cd04d244bc0ee847581521c42176c0d906920a0c17280ad06f20bb4998847508f2030412f94630c621314383866d8cda05fa262cd8513ea03641b3944f0a8218ec2ac8cb9054a249223cc2ed01224ec4141447585da024414180b927610bb606c8283015a0de412d815706ce052c2a081330aa25122141c0ad05ca0a0c960870308ea0bb442283cd0e1211e4218828285db24bc14182e525821c0c36785ed015a1314134819905d913161728283084a17b4497912f11ba11d496087090e0602b406c8d9d240608144338339098a0f2423c44c587a2) (ReplayFast.packedGroup 6 0x49608e80a5006a007c03f805301b2020403e81250daa10b438193d3079e0f3443986df0db201dc22a883d26363f34256861f0c420c7c260836919fe04dc101888f0a02147c07b4125823a01fc02991c703ed0476052803500a6033408e899928c625ca08ec0cd014a0494a31842d0239049603f80a5006a014c0fb8337102e0494181830f11ce03640b7823d044e423a0b7c09106ce0872092c07f00a607dc01a881707ae036418c824306063bfc1b38272814b00d402985d3024a1c0c0b889732536049403f85d300a600d40b8897306e60f3c33b85fb01b20e1c0e185a508f2163c0b7856d0b421fec3ca823b08ce0eac01480a500761b6c0a388e2847710b4044936b03ab15ec31c865682e3174c0928703085a183403f83cf1a1600d400f805301b2020403e84ad03ce05c41058369102609fc178813706ea1a640bf89450cce08ec67f84d9119648a407684ab03a908ee06c836906ea4d4c2d99489003a2484091813302b6017425788df03a9080e0ab892283ab0754142826f132907561ed8916824b174c216860f024a4a6c08e41258ba6183c066842d006a036408e8373070e068c0928053291e01fc06c80cd064e070c1a185b30be1070e0a586d2824b03342e9860f085a04741b981a300a601fc1e785fb006a07a40408319024a075423c83432476163c11a85a1090615ac3fd879503860eaa0eac0d90b6641aa092c0d906a64d640b1943f02ba12bc1b3843d120209c41508b5b16722d7477f8b30823b00d4029812480f715ec66540358862240c03f8083079a01ec02981f7023a19dca6681df03aa07ac6ce82e5079e2f443a8823d047600d47be8fe311fa18ca08ec07f00a607dc481808301b207542178281230a1b3c8e28d9d06ce0474101428180fe0f3498c949683ab036c03f41a38a5649d20b7c1fb08f1049622c827e80ff05bc02981a300fe1c0c092801f10e6184436c85e7050207540f1880708aa113421682ec88ab179c49841d5841a08440ea81e68503002c00a822109d105be02981a300fe0494066946312d210b422a827e824b05bc2bd805303460a044b9812500fe1c2c1b985d50c1a16bc4a2929a88af25dc17a895685db0bb41388aa109b227ea176d4bd12ad05be22b807f00a6068c1408973024a0bb468581e10cee17ec403816f08f216843fd87fd0f2a1d34a3c923b1536190423a88d90ab2089c11d81c31c921ddc32c8f8088eb163c3a98cec82df0a0402981a312e604941768d0b03c2201c03f936b085a109430686770e160dcc2fd80d902c632cc656836702ba0aac54d8a671bc616843fd879502de15642d7930908ca12a4044416f8baa23642a58e05095e05bc7fb839688af01fc092805303460a044b984250c1a1c2c1b980d926a616cc22b84c5002a19b2149c015126d049603f805303460a044b98373024a18e493a412580fe014c0d1828112e61c2c94d807f00a6068c1408973019a523c385837301b20e1c092845711b20d0c2d785b10b5a058c923874f26120574254808d011e12f40504125850201fc02981a312e61c2ca478373153611d414986711b1617542d682db05ae201c328828100a6068c54d80d902ba04942bc8e048ce30a4c02981a3050225cc23a8a9b01b20e1c066807f0e16523c1b985670a9217c409281c10ca348ec31d9478824b0a0402981a3153601fc4b980cd084a1c2c1b980d902c605746568cb306ce14bc7028a671bc629f4102843d024917c648d9489098a04cc16e817e8527014c0d1828112e611d406c838700fe342c216842506e62ccc4038293123601941e385b325b640b2149c053291e03641a1816302ba32b42578293087a281a23ac281064d0d0e23c867b24750a06108807f08ea1834685870b06e6014c06c838706320c7c1a1817f0be2115c46c83c9041a156465c852903ce19d40c88281098611e491d88b70cf624ac11a45f5917a2d5a2f8c4750632342c029820d0b7f4ae40f343439a1616bc2ea820d0a520d0c09d926c8b1f089c11d8f86898b0d0410f4479844e08ec7c74475842208340d1801f00a603641b48d0b08ea15f422b85d511b6156467f876105a6326223ac05303460844106807f085a09fc1e89411063a11664b4845589ba204a13fcb45050a2d020d1c43100ff014c03f8455034609fa150cb2f05421a6c590445580fe03641b3805303462664181824307ae471c40b8eff04e709cc4de8271167909ce1448273131d068e03f85d301b20d9c0d981a306e6014c0eb82412389090e9c6824287af5104144827313390e6e2a38528866f4fec144827312b10c0ea3293f4848726d41388b34834701fc02981a3048609fe13f899885db1c1c372424380fe068c1b980d904fe0bb405380a90296090a176c11310ae09cc44b427f863208420d1c07f06e6014c06c827f008e068c00f8999029608341089411070e0e2429482810392151c49183b106ce0f9493741a381b201fc0db837300a6052c1b380a702ba08742e981a30e3a0c0c9da8283100e0bb2181c0d902ba014c053807f06ce08742e9871d034604a41818273152a2a4c5298a371dfe2912181ca15144e285c5148eff14310a865948a15267a2cba13fc07f04fe014c4cc81e9041a08441cd831f01b205741b983870502079c67085470aa619440d1871d005a2f4406c8cb302c60d9c15182a1047a)))) (q (q (ReplayFast.packedGroup 6 0x495c32486170b8e42f2369c4c70982046c5444699a1ae403c24790ce8b4b223c5f542ff8b4a21cc5e982ff14b119b6824848308fe437a2c4d0450b12121c882452d9266432433d90cc80673e6c01990108603003c94c4287895e12ac28b846483e310c446181f1050e0c0438594632582094a180c431050e10940f89201079e10b41e688c306021c0c96082530c210c06195875506020c3447844b5a0360acc85d4289a1ca43dc1fa8fa8850f07c42d9860d0c1e10c42129201079e0f34461801f0bf64d4c6c1938f050e0214007802900820a2433b890b0da625342af8699128a232c01a84b50f6e389225acb711b2a14b4133905f096a4042296c53f0b0e19b2144c60d03e2360c30781a308620f3c0f884252402230c3069353050e02140208289006a14b47128933057608d2144c4310c1a230c0f89353050e0214020800f1b0616cc30783cf085a0f341938cd512960b6c484828902fd099e2b68e9b075507c65f582670e0607c494d82450862099c38181f10d2619a430692790dc6007c4858691079e291c6809229237e253c0ad84a683e307c412247238d0e16b443641f184ce10c41e78425118635d430686d3129a0c841b987030cee163c1c3894f03e200d45b884bd1b2a38943db803b0e4612d47ba41f1828e07c24a7c8cb0726003c36d494d8e064f8c02d848b121a16bc484868a8da71c0c1bb946f0cd21b4c3b3472387ea43dc5ee90b684cf099c4a688c70e452536193826784ce252e21883cd19aa10b401a821b17ae028c62f452da18a3e5c1fa90c285130c0c45042678862109446182671aea2faa133c05b27c60a24133818b064e3144391428980b614b44a5870b28c60a2491f818b23fa078c2a38281032d0a2629694630e164f8c16d82d30b5a242401a83cf17060a224a5c3cd19aa0f3c216832b006a05ec5eb81ff1b290a2621883cd19aa0b1c02d808500524ab41e7842d16e2086c05184bd045e3e541448fa89293431c7cb83ff2185251e0c481648ac3158447a48ed806a23b2370c0d70dc10e76100839c827f142c09f40138866004a43bc43310ed24ae0d3892a914700d49124455806a477212dc5e908a902b612d80ac84f3146c451417d84f205f2437d3d510dd250e01a8b508ee700d44db4655806a1952126c035049918a63148772926f0464989493589da12442a483ed003a152c2314931810201f4041801f004d0e0e01a8382832f071c0cb492f8b2605fa144c2b724a904c61448130925b16c490f492b8bc229520bcc36302f124a61488f24874b09e41d2422f9ffa08bc7b244b58b0e12d247bc30d11ed249e15f82c12065031e0638132924b438c1248f9a924700d480e891f84923d923fcc03f0ff2021248dc4ab095e146c2324917a1ca0b0c80849019202297c5cb830b15c52456182830b14c924064808307060a2832480ca3506222ada47ecc330a263052175c2eb296220ba47bcafd15ba0c5450348f199aa2f5a471cae3162a0c5450648df89aa31f242ed4b110b90ea652e8a4b14be286c1d48a56919f233c46f8a3505e6290a46fc2fb060e2de207ac0f5026516962d28a0691bb2b3c57b8aeb153e0ea457c487386220be451f46718ce229923f5c7eb1425219e5628b17156e2c5477f8ad290c30fe4081484b98d22fe41ab8c14908b1bd4948881a907350441064825904a3c5c1f98f1a904b10041fa8f5886470dcc1914303860612ba40bc5110a1a306a409c5110a1a30fa3edc31529150b26164817e8fab1c0c43947b781fa23c23d9c9a905451dde2f68c048ee70cf4152409b81360fa23a8c62b03c51c7605380a9004d1c468dc90c10576403a374c7db06d113be277851e8dcb047c05246d5a522472a369c5ad12111a9e0e381e1032f00240cb46a5a05a2ccc26446a191ee0da234ed24912851a5637a86b526724e1a338cae905fe2f6a336cff520be23ec832458f8af634b42c746519b462b822f8c2a71a01169656e82fb1581089e1138ae28b2f2c2450984d3162d163e14089448acb053c2574107820e3d12189caab155e2adc54c83a915690c3611f8313060a0c345314313862608d21cac66f0b2d0c5e1ca851e86270c5c1898a2c8a5b17b45df44e99f5208bc84244c5a1ca0ad485a44bd806a3e6c117907c80e300bc038447981d603cc25544758aa20f1a22cd0c1048e432a21ec43d1d09113601a8cf50492383221ec3fb22b90d0e1bb834287b727f4501830914210f5e55e8a13061e2c721a1c1210e7a484a119c23313650cde86982011e650c0e3b984aa843f47a410f42eda01e0b0c86b42e5806a08b46d6426d806a08b483c424585ca091401a826c84ff360c13f42e5806a4df2150c035218209147cb4285806a42fc7cc824921a90a062d785d48247199c091427f806a36b41178cf484e715b42b490e284e3042c4298dde84df19cc19242439f2a092485e423d8132481a11dc0990445089e50184d315bd080e51189bf16d507de417832683d70d4435086a4838712ac41c836c830b024c21041718a5614b4255416fa90a484a092c1850ac9047642f868a81b3082c02d820b1c3e1b8c48a40a5814e218203fc5bb098901de2eb813280a71a9ca15403580fe014c06c8035003e029408e8125133225cc1e686d50e06518c21688730dbe01dc22a883d177e4c6c7e6861f070e13040e181eb0111) (ReplayFast.packedGroup 6 0x2c4c49f8b1710ce01ec1b285c706ce44fa096c087066625b4096893e8667021c01a852d162904b62e9812d163a171c4a442f7962a0c3c506426784ce284417b89fe84cf0c3c13342d1941a2c4c5718aed06be069c445412d89ba283c509863b0b8e456208bc9471419021e3488107010e2af455b89fd09b2134c5588ab30d964c7c3338ab90e0e52d42e38aad077e0d8c1128aae810f041c08b84310d96387c38185970cd20d94043830b08ae24b41688a0c810f041c34881170d96165c1b280890c9a10c400f8e1f0cca1c0c0438669006a49e498d812d044e0cd41be87850ede13945628b0326aa4f6c14a8ad319fe16cc308412d820e045c365859706ca10c4381812d141a255c168c1ad11e24c32096c107022e1b2c2cb836508621c0ca21812d09a64c3434d88d0825b041c36585970862260c09685cb01463d1c89f8fc502520574818412d8862041c34886cb0112007c70f86650cc600d49cb927b0942128c1b8815d0e81045e08386910c5e25640968707022e4c7c3268088825b04b45068a0f1406284c1c187830f0e203c40288b0825b0c2c0968307044e2b945718ae909b20d942e38add25ea194208bc0350d2218bc383946f263e1a4c447888d125a165c504865b10be283c4ff83650de2149408b836f0746280434d82971b22202c3c689fb0bbe209c4108a050ede1dd406282d10666071c109877092b3041c4a5c5d31282252601a90ca928f00d43178b1315c62c5c2e3835f034e1a541d0c6c516750c2e18583a08037006c302492d85ea2b142698ac29187280c4618a1291e31a6c1d18a0091a30e8c56848c3806a48dc3c1880f02f122c61b286550d8a1e32447c88f05ea4eaa447cac70b8e2b2a3fcc0f50551116601a84588fe346e4860422b86c231a20e6d04f045612040e64711909e30ea0aacc7d099e2a420a4c04102aa052436d470d981a2d2c61589ab17e10cee16a833b0265192616082b122450d5e1ab8bfa8c2f31a49268c5c8bff296c2688a628b9f06444a3415b82b6053c09944f382ba0452042c08501b613ca2afc157029604ca07ac0f101e913ce3fc808487db03ac08743e18e0a194a1edc6690d150e864ff82f314050dc68a283a112960fc47df430b86162afa182c5cf0bfe0fec200903c8487185c6014085806a02144618427079e090a180c2af09990bfe2d284cc855f16d41f342a78b8a31a2042c3cf01090a266758559150102160428427048725d40f8410599720faa071c3db201a0b0c8664085803e0c041e780e306e6041402092ad27f202140d9805900ae07cc196814702924a0c1c886cf0e0e0c9c1778a3302e3475c2524105879e04144ba817104861334144946d0b490a263019296848705c41808105108225d40718373079a0f3c00f82430e0e133494d864d0c961a1c3bd85b50bde21b44a2855f27c253746b484f312cd0a1e2da83ec84870c9c1214267847e0bd4564424384864adc15682350d0636720b8c3cf12ea0414071830106e605c414386770e0e3f344658266850f0dcc0b8870712d105c6193852d046a0f6c454871105460ce40bd410582e2038ca378653020a0f3466a80e328de0f3c14384230a8a145c1f484cc850f1fc45eb4171879e04141e68cd501c651bc0b888a1084607c6266920117d505c608283cd19aa038c1e78373060207c425782890e1a0a1c28b81710efa1332144c43507c21332082c0e328de07c403d83cd19aa038ca3783cf060207c408288a1084635d471282891d1a3652082c92d020a38944b78288820b041414341dd83ba3e6c45890de83bb07741fe83ff1f4d077688184011f45038e4ba80e30082021402b8059255a2562071c97512ee0dc4348931b24f20f3c07187050d26143c3328705003e0a9c326808717d616f426640e392ea0dc41e683cf03e2038c0ee82a7a56e192417f41dd99aa4adc044808b274a0c14188866081c725d44bb83710d220f3c180864b11e207741538beb1a92119c5e8851b129224944918243055e038c46841dd86e223c44ba89770d22192c32681f1086a2fac44792a703ba4cc24a9cbeb06720a121b8c97512ee0c8433483cd19aa0ddc1e7830103e223c41b8832106ee108c3bd895286e30bc421a841906e21a242da83ed245a4a145f5437196e20f8449190bf0ac20b0c1b843e1a43e12ac2ac83e108c923c64ba83cf099b23c42664977879e0cac18692b692eb07c42e9497388fa121480c496f85861eaa4b6d429141d0fbe54484ed0926007452383ee92d750f4257452b8a56195a4b4cfcd119622a22dcc4ed258514ae2fc852a8b6b16d42dc496789ee129a4b1c54907d5010e0219082806700cc01d80371ec90f6e15d82bd203d0c3618683db0fb6258c57349658a1e122a4b0ca5709a630224aed0b7056a43da4adc0ed160d25665f5828519b2054c19649558b7616dc4a249539f9a1c143488e0712a3143c190494fa0360b0c884494d86ee19a42d647238d121c8a454c7b71151252e8a28fba92671b1498848fb8d0604ac50841ef86ee07ba17cc31105f22922478c8f126923e9a478c3f311e11dee3bd83eb07d21a8c4a2426784ce3672478c3fb1f351fae3f5867090e74b7c94294dc8eab3a9c6f68dce8c93249424289228c2f185c53f8a8c8c2f133ca41426796e2248c2b0892511f614fc49189250076248c2b0892504ce)) (q (ReplayFast.packedGroup 6 0x1eb63d68828912f144428289ec8fab23844504477a1f211dc882450d8a1a2ebc2898bc88a1b14342888bb280eb1c9c002807481f704dc07d422f806a08ba313c0351249139e37884e6876748041d943c18cde0f022dbc367250d11362d7862684ff09fc22640ad832602b22abc5570fa9097e2db825e837f06fc47f41bd837a24ea1dcc01f0862225a1ccc39907711a760a5869c8e8f06fc3a3486b86c2227a34ac57b10d5060601a81808aef0d8434a427d8aee09f24b4c4d912ad259e09b816a929324c4108435986be0d641b28bf291e3043408580268f1b23c4832425f84be5222284c5090f1a2eba42ac2c510a9212642491fc924f252411a48b58a0a2a2a15dc2bb124e22d24acc1ad13410af6042810685770aec15c82bd2071252639683151429251e07a82a287830f04260493fa22e0ad48b7492d854a0ddc16b85ac8e1b4744a6e870c839318a41c981c892373d0c0b348fb82523c42478c2c31fe923861e48cd491bf47947d248d1a1a619ec86b48c385ae0cf40bf489986ea0a8a158c2c105622262041c083010922ce10480848e1f0e2438744c5922e196426248a7894a1ecc232437182a20dc2446c2d714da1eaa101c203139e2234513486191660a92081c88f020621841f88f14911f07e441947b3937612ba130cc9f0d1e09843d9475d86e60c64294820c86db1d741b64839863220e223cc4791235223626884dd143d11ce86e90e508e6437a39dc5531cae1cea437c20d063a5042433d0e104023cd2063c62b05b2031a42fc1d10419085e10b81ce904f064c0c581648e7f083418e873e9043083418e85289017083419547f196660f423f5c33123f91f5e88082011e710bbe4ad82ee8e1b2ccc0ef8c0500be1082166cfad0f6a0fd416682b5222d0ea638d870d09ba0ea2061c0bf01850aae07a82aa8f87178408442cd859a3f523ddc00d16e9189e3138f7a86af0d5c63647b5a22a0ad48b245778a1a3992275c5790aee15bc8cb443f89d610fa3d2d21118ed1e362828bac8ee3177c61f42c98d9e0b22115c22b18291da690688a0887f10fc8c9846b234d1b7e8c78fed07ea468227dc13b09f50b2636b86df05911426286850917791d064f284348e6b1cd43eb45f9854a17e4347473d895648a4536473585820ac4898472f838e00240ac814d0c561b52396cb2316960c3c50d46eb82a2244236ac159029a19e2340d2711eaa100c78a45018d3e1402338c015271d19460328133012a009a31dc0ed0a5d18265718361162d141ea3380151ae9135e37a86d488af50b428f4415a1ae435435590d087cb10047a84185811a06121d1c18b10c6059a1b7c36f15d20d7c55e438d87460f941c68a5e87cb0c3c1838c3086170c2c1f283ff080245521f2cfc507fa3f0a1d9d3811c623a8a1d7c8f30e790e8e11a8b97062a28d21c6c309151d0e0e1ae836317dd0dc6085814500ca009a1b7c36506c62ab2107c20f010d0d0e5418a9109a22a5a185d14b2292100c7dd42ffa94a261a17cc5ed10dd0b1611a84d709b628d2150c44b09720aba043c2a1010d094633882f90fd5021e04382510d22041c96a888705fe0c2c16288e68617363c9df42ff810e094438286932636221c217803507a2108ca3391d10016005400b886f01560bfa162c30b0f85094612882a18666021a128c251006a041c4738d9d0d060b12136c3f121e9094601a8251010e10b40ae81071282441c86588fb20390946043842f010e49ac128830d05410946043926b061a041c01a90c121923cc4136856f01221d3c8618251201a011473b4333885a174a17bd1d515750b468dc87f1057a435a162ca11025e08fa14ac9fb141a229c5024267a49a2a0a11fcf3d04923c420b7c7930cf6238208bc8df1929021e0438117086205bc212823f020e00d449f8957141a28140518abb0e5a203ca3e8a1284970704128423f820e28420b7c117010e05bc186823f06e61c2c5eb893f04ce19cc6648121241a484c2f691d702fe0a7c1c6416f820e092c26a84dd006a045c218801f010e2f5c45d94431306109457680a301620344397872b0e621dbc3d8878702de0b1420a86c10bb2518c14a42c587660f4466a83ad075e2b141f2939d1616362495e416f89ba045c2188983084a2bb4058944301a21cc43c3860f219205bc3408295870a2b8a125c107010e045c2188987162a510c01a842515e2028c05880d10e621e1c91b8ae70e1605be93d838d02ba3e5a096c5c92195045e0838035010e2f5c45d893f022e0c3413382f713ca3324909816f19aa4bd4a4a896d05520ecc12582c5142228144ab86830f49045e043893f11762f5c08b89e51992484c0b78cd525ea525415483b3025a0b444b68295140628141af81af11150a560d484dd15ce2c3c58e835f131504b65eb9213052a092c096896d0dfa0b145028a0b12ae177c0d680b1197e141c50942c58dfa06a426e8af1161e261c2ef80b1197e141c58e412d962a04b4506424b836e02e41a186ea825b2c4c57685df0dee00d44c194430b5202c43da87bb0f621da439a88012456034484086090252092c33d82c4822f021c45d812d0666045c4b6862f00f60dbc4614117822e24fa199c087066625b4096893f117601ec1b78a11142627fc1b285c71dfe44fc1b38a0086df137458e85c71e8e04a481884a10a224552199c12d010e) (q (ReplayFast.packedGroup 6 0x2c4c2e28b16812f040c0b8815b02320b5c69c895b04660b349e5832505aa051c0b081530266129418089312602025c46043018466040c08c82d702e205840a982cd064a0b5469c81470266007c0ae83d100ca23c404b80f682e3046416b823302c20d9c0b842d7823208cc180842502c21ecc2528103059a007c192815d068e04340a3815305ae0f3466a84650ab20f9c07b42d7a796392c1bb83d105ae12ec3288d00868f040c1808e4b023208cc21281612612480468043018466040c166811928c6057406681dd003e12542c0862c846704640818233008a39dc3b9423382060a120adc7670655046625584af0602119c1a3815b0aba040c1668425064a0cac1bb93cb02320484980885f0da9056e257834702060b342558301084a119c192832b27960464090832506ee08cc0ad841b05f108ce17c9201046504660f48425085a17ec16b82090f5600d408c43478a3612ba180c347060102860508a9d08c90d1e257870b0607058c95f430182061c2c1b98425060600d49e583008663388c193430392d60be601a84cc85bb0cd40f78a5e85af0f4472b88e90e76526a166d3cb080d07c601a81f0854b07ec7a9419b9eaa3d3c1fd8f148207012c2e9407d8af215bc870405d846a0ac433d82a48097017402581030412007c1e6860f0c1a0e540cd807d13a50ac66b190e0854b358c872407d806a007c02e8103079a183c306804b04120e540cd842d01020dcc0d1942300fa215411488a90f764f94472422999aa19aa03ec04b02060dcc0d1805d19aa08240f4850d00fa131445492bf02ba058445683ff0bc501f62338373034613ac9b080a300fa473c95f932f02ba3e9469484bc80fb119c03e419ba6d6414c333857b097e066c3a1411989d6245c08c87fb0f2a07b208cc78d23be253a03ed1cf054a11c202ec5d30096046418f83332846040c035842500ba2cb4703822900fa00d45b8422985e2185c04583630dea00d445f871113b101f659687bb252635d4699843e80bb1834307804b02320c7c18e8103010201f410481e9003e119c158805d0b1e0dd41148d6306b200d46f342b1803e4fbc2758e070a1a0ac468085b305ae0bbc16642d79242218ca4442cd88ce00d423842b189d6007c16682b10e790b3600f8467006a11c4158c13711e20d34149932f059904662e983332846040c025808100fa0824307860d084a0ac4450927505ba0c641b487ab0232042c0b082f90662229a08cc11905ae0bbe01a88a885bb49d46858675064a14341b9817f05ba05743d5893d04350b7625784ab239e1132158c8a124ea18343078209003e16341bb82ef05621b5c16b82dd097204dc1a683ba8563082493a831905de0ddc0bf82b105aa18ec1a382cd89720912158c7ab0562229c252942d09ee1cd4277835907e224fa158c15f0c861eac15882cc85df223408cc37702fe0c0c08c82ee8b1b4a8419242e585ca379a2b2c8a908e114262848b910e362eba286c95b033913be32487b486f346ec45441038206174a150c81711f909be288863883df06b440a41038096007c08181ef2846227c596936a83df0f443818d0b113e41ec391837910dd03ee00f80fb004d067644c88ca8207012ca1181ef07a20ccc307860d24ea040c106889f28260c941638673241a048442f82d302fe13bc0ce87bb09724a7ca6593530c160da4122419d806a0674454850c8207012c306860f07a207bc081820d113e504c137817e8207508c93a804b07a2109430786dd113e040c25284af054212ec25c88428207012c1e89423041a019c44f86dd08ce49d421281ef03d20c948dd82c7241a048442f84950daa3c3c01a88a91ac6040a283cd631e6912e602286ea88e3358c8088ba3216907be025870b006a0ccc30683d103de11c43dd92bf02ba532c0b0883288e3508c93a8b71041a0db445491cf1a6d07be1e8870b284649d41b9889f03de11c425284b908961aa2238c161254107be1b984af0956473c25c844d02fd012ea1181ef0af6195c02581ef003e4fc402ecd0b0e45014e02e8052862f122423890fe83df174c9f88085084a1834216804b26d61c0c68583d11c0e1d9c20388e90a0e0f1c0f7801500c215749a98245070e019409d80a1062e210a132d2e1019609921ddd32f048907be2c6826882071b7c872404b8656007c0259275197207bc03d404b8ba60eec1998327010a0e241c38373003e109430683d11a16012c0ae8161239e051c03283c70242388c09988630205012e04283d10c1a10941dd8333064e0e241c394231a161594025888f1966473c154803511522152447c60d084a0214081c8bb1a160f44403924f2572078c8e481028097342ca118389070e0dcc0b18d3f239e01940258e23078d15961b9856500ca0f1c33992f50d5316b40bf91cf0d511b7e8088b3f2169040e36f8103111e256236fc50d0dbd24f601a80a31159210e01a88328663017402982d72459012e49e814f02c24aec3158d370096056c0f2890d066205fc226884292df2eec2698bc892db10b445049599ebe0ad479f493b8a4214942938c4283f307e47ad492f808a043a492c211041601f40cb81e691ff0f3c108489f91d2083231cc505185918263048ab6864725645cb41ef8c3a15ec307860d0c7207bc191489783c23014937892e9053225c4f4850b13e51b7e41981fb0dbd) (ReplayFast.packedGroup 6 0xd4296405387020de40e4857b0d22183c30684310afa153c2a58547010a082c46381c700b600244788425079a01740ae815302c20da425282e103a2335414f805301410b8651581e7043205ea02ec46706f202140f4869105be00d402e42df806a0b420e4c3810af615f40e4429f84160b8416f817f053e0e26463836883930de404281e9006a1a4407181c8870310c42be804a86f3084404340978862025a091c50f02450dce91583d50e561ec498e42fd87aa4c72120c5df1155085659d87890e661ee495580d0837f0bf4a01410f810a021a05bc5b120e101de0878115071206dc04283910e0e085403b80b5016e02e442981bf01de090203bc1b706e6037c053814500ed08560db810f07221c1c9348085022a0e2410a885301be0f144504215836e043c1c8870724d2042c450410f804605840ae810f042a042c1bc854511410de604281b7063608cc4034215810a06dc0ae80df00460e2410a410f810a06dc0ae80df016e02d491381d700460e24087821590ae214a087c1bf01de0de2011c389036e021408780df03ae489c05a80b7037e0854077802306f31a94a254215810a06dc06f84310efe214a011c023042a14c41d78088821f057408742418d4a0c9a087c389036e0dcc12080eb0786043a120c115042a14c41c481b7016a02dc05c8853037e03bc1c8870707020c9a10ac3790a8a06dc10a8b150e0e0e4404283730862473c0ae82410ba62faa10acab7112202141c481b706e619dc193839b1716043c3dd8f410ca63f9c0758ad3017208745508035042a42121c0c6a517ad0de60b081b707020e241bc920d063649a45eb438187020c9a1e2c15d078704541d7c085071206dc1cd810b064e214c38380df02ba0e421c4c041021a0e2403fc373276a194c03f4389808a04340208431036e0dcc2e983890e0e473c1208bea8713489c19383af071205841b392ed1c4622821d7c4310ba60a121cdc10b021a06dc1b9885301be051405386f8871f2fac4a988ef05450de624a93e485ff10c41bc82ff130d0de6218842d268d0bfe218842d13060bfc4bf801f0e06155c30885e7106e25a44be42ff85fe10c43818611003e10b44c1825b099625f217fc43109620bfa1a3c0f31511061e28b844b110214e436b818686030f14263416b82d63cea177c2db03c10b9e0af92ec858b3c441008fa48563172c16242718c562432120c1d701be02e412041eb974a438a0b5c1292035019e03f82e700ce06c4138406783d60b9c03f806710f6381c217816b093e4b2c69987bb084e258a0b5c1b11cc205aa0f5c07f03d606c41738271989e1cfa0f5c06703620b9c627807f276a012470381eb07622e2c08785491a0252241e541eb9c0e0e3c024827080e701cc945883481ef0ac451a81a7172d01fe481830100ce051c0b082e70362313c6ef82ef00fe1d742a8937f01ed01fe1778581041a06ec03381b1028e0b9c0eb842f189e10c419291bb05b607641b4870f00fe07aa177c06705de06c40a382e7085e313c3ea8346868b088410e85bb1da50c06173828485df0b9c0eb8e6100ce08340dd84e31bbe02d447842e982fe0b6c48942e785ce045403380d701ba0514075871d0c560832173c15d00cd0b561e1844c80ff01fc174817e858b172461b42b1835206bc51640679206019a12ec2d504b90a66816812104bb0d1409940f589ba4e4a056c4312715019e0f4820d03760a640db93b3015a20e403380b9189e0ac412e80f50e3909761e48a6d04b90ac60568299036e20e405c8319276607a41c483c904ba0bbc8e7894684bb00d40e4cb7100b902b614c8319036e08340e480df015a2faa0e4c3d1053206dc0e483910d9a1b3c93480d706324ecc10681bb008e0974536894706024e0212ec773012220ec3d541c985320c640db820d03d203241c482e704ba072417782b084bb035c0dd804702960b1431583b104ba1c72158c03505610b9e10681d301ae0a640db93b3085e0b9a19cc22911e50b9e0dd80a50e3a097445042b196e20ac42838d6305ce4362162c547029614a214cc42f06f20bc419c82c5063a381c7e680dd01ae08340dd842708ca08340dd843101920f44023829903a64bec09b830101aa0d3453685030736172401a91071e7a0b9c87742998ee60a6409c8b1e858b0ce410681e9064a46ec53680350f560b14470805c86030c044a382290c560eba1a4c6d906924bea19cc37901ba035c10681bb084e0ce4232c0670b2a02941e34339884e0de406e80d7041a06ec17883d1008e052c0b9862b13de0c947038fcd08ca4bec66292010672009c0b180f3261212a401a88a90b121422232c9ef104215442a9934d1ca234021bcc3790509113e05c86e886f30de418e820d03ae2fac05686e886f3083401a8379046a367433d8560889b175c034443f8862308221ec0b7017611d49bf43e7895e116c2eb847887771abc358910a860b440c35691048337066c094830487372e245e24395a382167a1bacbb10b8a2eca19cc339128d026604c895504450d1ea05839b0419066e412819a854b0a944334299a69a1bbc2ac8298868b02641a2844f0ff10c061a2894685bb4e9486581fb22ad026e27a809a85af10f472641f983f607e2166d3c5250a088c35184f884670dcc7309227050507be19a81ee82e30cd416e81a5138d056e6b190e28233))))) (q (q (q (ReplayFast.packedGroup 6 0x8941b187710b31089601a8ba7044a204a2ccc03506c629e418885c9167512d62178431008229d4188803504fb31944628c6c83a706bc0d38a7280ef0104089827d00ee00d425a8083121e166432481d301721074326c0a51bbd19261bd843125f60ddc32485fd06ea24146dc90d48c9307447f74599810602e42bf91b31bbd12d6041820c88f3222c61d437586be0d8c5d9436d8106019a13ec27d08622d640208a1d034e222c2138b4e84fb0104131c35f1649010602082630ca601de04184648083010413e8a9f053e01dc0208a9f0a82098c14f832705a62d6c2188b590b322c9401a84b484c7010413e93b5153e0704592404184fa06dc05c804104c606dc05c93b5010a037c38383910692490415ec39123b6052c14cc5f9091501061f68041008a037a131c27d14b20af432980b9036e020c1b6807f064e0dd4131803504ba0a643db919d17550dd621885d305a600d43db837502523cf21b6d2d506da00d407142bd8862194c23c82d50ba600d415e42d5976234c4635427d82262d0c13e842f182909f60d880b90106192413e8c4f0152029c05281d305a91926298808a84fb10c460b80b90b92020c52c81a90a6206c401a8427010e301c19085df02422da4099813b04f9165601a942e8237199c2fb9239077e537408d859528b5063638c802f031918a6169862888c72bac57d8add149a25f2004c00908c50e4e004839287cf00241f340f1801203c202ec00900b90fb600483ec88cb00242324471801211c2226c00908990b2600482c8850f002414342ab80120aaa033c00900cd0976004825c8677002419d429980120a621a3c009068d0ba600482e88133002404c46478012251a31dc009118518e600487508c57002444b437180120dc222dc00908b505260048148814b0024052455f8012157a2dac0090b690abe00482ae8c4b00243bd46238012259230ac0090e45075600481d4834700240d14173801205ca245c009091517f600489448507002414145f9801218aa1eec00907b9019600480648ba3002436d45bb80121a3a2d6c0090cf1169e00485ac8b2b00243124591801217f22c6c0090b2114be004852e811f00240474581801221c2079c00901e507ce00481f2828300240a040eb801203aa0bfc00902fd04ce004813287071afc225881086ab0e0c5fb8355181d0d6e86890cf07fa435210ac1ab0522177c058821506b515ce79e81272039049636b812485d7014c2ea429d801e0a74175452b801214aa03dc00900f508c680d823108f1159600489108a8307a404288068a53504490692a48a1f00d4807450d9206040a284c0530ba1141e60d85c5182d0e562b9856f220d0af62e4901c84ff17b489941cb83660c8203ac2c300e900260e58009038e0af41e7820d27e1072e13f809f03950af600481c7057a00240e3820e85cb013c018856d0b0e0e520e5c2e5039513e6016873889eb10c450742ff85fe2612275c417248512ce04b843487cf056404984ed1b2e118c20d855907cd11160948f3280e7014403943998b4e0e621c9c2d9050503c621882a3072617e40788870846308c431780530b0108c62bf84790cf615f480e83c9079e404c78e85850b860e7480b823111520bb43e28ffc851324d424883b1001a003c144425f8b82367412f83f3088a00d48704075807223aca0080750e95111627a8d8f088a00d48844445879e13e41e48445090e13d40af80350b9208c412384b302c618c484c44b3886205ac87d849114e9111622284b3006a43b2222c487058615cc0728615088a1ef42e5880d09d513e627a815f006a406a27ac25f07ee00d48804071a802001403844efa8ea3412275c46d0c8d097e01a90f2833f067c12f43e3809236d2138c6e304e10c0617286e083fb0b940fe41ef8cde0c0205fc0bf07c505c60b8853103dd12ae73b8377886212aa0efc1e50aa606ec2a3884903bd031e1bb80c689c720e41084371808a0dc2265c86f042102960d880a4898f04544b3426199520982262c559125912fe26d82348973193434844639b2e13b42ac841b08c6056407944ab80a64f32254c2070d0604bc94744a5807e50fa23cc035203d10566eb867b09d10eee02280aa860b10541dd830484db0ff413643a98a2222d21cdc39b07510b9601a8d8702ba0b92230c0351f460924881435d978a10c44d3423b845211820b2c541047605921acc35906ba2e741aa8b8c86bb0d741b18b8088ef011ca1f435182720d4212fc09504bd11d6282850b162d11ce281885b16190d4622e835088e3019c195446580ce08421a7c083010d0176099834f00ba05fa15dc2bb04690bbe36b86cf032e0bba226c55d0da90b2616484c0879700b425991f880f715ec74a94ab128a01ea1e2c129090a2212176c87d05d9012e21888d9009506f646d81bd0e8e0d42143c287003a188a1e1c41707a10ebe493872d06120c1c513439b8a0a1f4c9ad87c6866b0cd41c24317803e003c00b8cb311290aa618b8cb305510c5e48d816c85c3150417042e398b6159200cc32500320caa170c23d02cd0b7e239831708ed0af6105808485570454372915084bf45cc12f817e853f07a415e41c9879a0de2050c0831bbd017617182aa80a7174c1c081c90c1e15f42bd8053085a4a6c348805d06a6058401a852d0cda31bc60c84e518cd017634882df046a) (ReplayFast.packedGroup 6 0x12346c640fd81fa05240b781f3079e326a0f9c14902de347c100814902de03f468f865106aa34942b883c90cf6343441a91ef0c9105be07e83550ca2149c023816f03e6119c1e783b10792159c9d093b7281a08dc33d84871ae2357c6aa8009005e08048f6858500a2356431b839883e703f4236816f0ca24ba40f9847f091f0f246aa447f8ca236c43e8874d26c907ce328846d25d207cc07e83cf198d11b60b780fd1ad60f2475d8437079e337221bc5250a4204a43f68648851300d4704416f81fa0f3c0b7865103e608de21b846d051107ce1e480fc82df03f41e781f30e260f240b793c719b905be07e81f30e2608dc24c80470762152c94988e107920d5432886491d823aec29285211b3619ec0b7874b0f9e137c23f82c182be3ad211bc0fd079e14946688ee728060f2475741f386aa07cc775824702ba39aa0f9c7f50e8a03f41e7804706aa194424c83b10792159c2a5929311c207cc0b78f031d8219ec11b41f399ba331c974847f02be335a0b7c24702ba39d432c8da91c3503f632880fd02de4f642cd816f82de03f41aa82c10daa07cc24783fd09560fc476b44ab808a50fa247c0fd05821b540b781f3008a0d5477c83f3287e3b320f9c0fd058207cc328848f06aa12266b283fd1ae10b0607e83550ca2148c2908e9f1d261aac16087d90a290b061aa8e9f0292341c160815d26cd0b06328871306aa3a7c07e8e9307ee3a2435581f30a4e19247418417095e30fa0f9c16f01fa05241aa81f31a0e3a7c7498cc107ee129474441f38ca2120c244816f003e03f41aa86510d5e3be466b84ab1aca0fcc766809302ba05140a88e6f03e61ab4160810b176512ae07e865100760f3475a84ab1de91abe1aa865107fa00f436d448981fa1b520b7c0fd02de1abc24483550d6112260a48083193505be07e868f0912194424180310ca205bc1fe8ef4891300c41aa86511df2122436dc16f1e051ac606d86b08dab05241aa8d2507fa3462358ccd707fa338a357c1491a0e036c660468d8126024434640fd81fa1a3a354cd710b3f0fcc6ac40fd81fa1aa40af859f0cdb00c401d8ca08b3f1944241816f19da1e4c3e6859f19421944241803b02de33721f3c5270a4a148427087c90f9a1c4c3c9866c81fb1aa40af80fd0ca2120c1e68d5525d235aa07ec65109061aa406d801f007e0d5407e803b264a05bc7818ee707e60f9c76846a982921aa4683448f891e1494290936319051aa60a48651007a120c0b78d1e8d4b149c290893b089630ea347c0351bdd0156293852500a919e61fd84011d110a26293852505121e7c33c86a51d7519e629285210cf6366c26f92ef1d5d0a2629285210e2e1f3498b84df0cf63b9a102c2051bdd052633c83550ca2052474f83c9079e3b047818ce31b3615ac33d87130fea08de1008834829319e432885270a4a052411b8e99079e3aec66e8051076e1e7c38b87cd07f63b442cf828908ce11b423f940b1dce24d477a4289a62e3b9c14484031de9167e29285211ad65034972423787923a620a4c149079219e41fd8e891b3e08dc6dd41498ca219e433d85250a420524741859f09be1f243de83fb262e3aa4757828908063ad22cfc65108da11fc7578eb505120fec75441498cf615c429285211b3616143cf87130f9a1fd426f859f090e11b423f81e90d1e0f3c0418d4f02923a4a347c3d10402334443d8ca08cf3194401b868f06aa1004781459b890619421aac3550cde166c284c5b10a1219ae29385210862109421680a313a1166e2cd867907ea19aa347c48302dd166e2be86510792166c6ae868e8b370f242be85250a42166c75d867b0d52137c3e487990b56362c6e046a988ce121c77b8d548b370f3c29385250b36366c352c3b700a233722cdc57d0f3e1e7438987cd0f4e1fd42d5859b1b1637422cdc5850ad615f429285210cf6137c2cd8467090e17ec77b93cd1a691a3e29285211da23aa433d8d9b0f3e1f3426f8467090e3bdc6ac468d9b7616ac744467986aa341c3288e990cf60ccc290890302061a4405189f08cdf00d467b466d80020eda0b7c5250a4205ba335c0351bf113ee2ba8ced24ae1e4429f87f6895733b4246d21b1b3505be0b78cec86ef1c1434643558ba610b401a83770ca212346f492a1084a149c2918521188e38c41aa448d8a4e148c290816302ba380c69d848d084a32b449d8c471876112c27d427791722b8c13b8b4686ef194401a837701221d3c14d84ab1bde32bc70480451a76123c16187628ca300d470946498a4e149494645f58b923ada2c1c08505e2021a2a9c13906ce05a225ac1ab1e0911e6384861084c7154c2f841d383aa047203bc035143a074c03b8b43060e2c9203bc0770e0e074c178929a83a72d740e98b5704c62d0c0208995143a1bcc2888479153e01bc22a4479a38e01da0e9cb5d04c62d0c0e98041132a02c40dc8a1d00ee10b45ac86f10b8a420440493b30e66160c54f426384c6108c2168b4f08f22d62131cb5704c613945ae4479808208544ca4225a3660f4203bc077117a10b45ab41d388462d3a03bcb59143a17d40208995034a2d6c37b8423169e02c42ef8130808301dc02081d3044a0d7c5584225940e069c2188afb1116109c57541d3808212d421781d3044a31a41b1842708f1089602084b5085e17240e98427044916661b184e4844b)) (q (ReplayFast.packedGroup 6 0x40018055046e1c4c3c7803719a23b9c1cb82010b4500de0a481cf047603f430f81ef165a00dc001414980aa000c2428437029233720f7c055000619b411b87130f1e07bc2b682c9075507be02a81ee84770154001866d046e1c4c3c780fd08ce124c1d5856d03df35ac66e848d1de9073e07e81ef0021015614480031b361c4c3c78055000200440e78d5f03da081623e815f1dc1073e0018d9b0e261e3c0e7846703d9073e07e861f0006366c389878f00aa07b423e868500122cb41f9801126d23be202ac003090a05242bc81ed07ce1e3c09587131ca601544598da08007000c0088e991b361e743d3868d039e390c66041cf8006004474c8d9b039e057c6a787a30e5201441028878839f000c07e80011d1e004474981cf198212346a781ef808a4fa20e7c0031d32366c008879d0f4e1a3472140b781061292004c0111ab200246b24037802200240af86a880070f3c07e857f000200448f191b308ce125c6af843719a10006000801101fa00dc233846908de000c8f1815f1d2500de00080370f7e1e6c05b80370f7e1e6c1e78236816f366c74c40378002149c2918525255e039c2218441000a038429f8613077a1e8c3cf871f0f9a03f4292852109be00dc05b8d4f1a8235ac1e786831942351c4208761058e05be0e78d2e816f03f42518e21237e0b2c6e94037802224bc001c01101fa19146a740018a4e148c292846b0002110c22080030475000629385250f7e1c5c3cd8793076a0edc29d8000802302dc197816f0cde004401b85270a46149423581ef0886110411dc0050a7a10441db41ef80220cbc0b780b708d619bc01b85270a4a1efc38b879b0f2638ac1da40b7865e05bc07e824f03de08ec29b82cf016e00446af848502923b9a197c0fd049e07bc11d8537059e0044337842d0ba60cbc2008eea865f08ec21685d3016e0044337832f080235c2197c23b085a174c1e680110cde4bfc2008ce282df03f412781ef047614dc16780b70cde004401b8d551d5e12140b78eba859f13b420d834683df07bc12742c9890a11f46b2424f8cde00441fa84011dae0ccc11dc24f0592068411d424f8476068405b80110cde093c9ca84011ae23b049ca85210a461494638850301fa18bc36386c30a3e32242338493241a516c359814917c6321c40c8a84849f08ec21282cf0a3608ec21285030a42105c2769393016e00441d380fd0c5e1b2436386c30a4235c47608e7d02923194634860124c61aca11dc0b700220e9c33785270a461484623832f0802093c276851b187608ec73e8d70849f149c2908523188e04ec05b866f049e1402197c5230a42149c62380b7002219bc1fa83991ab2146c2428c3a816f004433780fd0a4e148405b838307c20fd420083991dae38d42bd8e2902c2115c73383ff17ea362c1978dc687c302dc1f080fc87ff02dc21282ce87c312841ccc0110cde0fd41ff8ecc870702dc21682cf802219bc1fa84010ba63b5a153c3e125d902de05b81ef84760b220c3c1870d9e07ba11dc5090cdd02de11d80fd085603f4008866f080202dc3378011006e3bac71c8f0301ce11ac96e81f28477004433780fd0a4a14848df8dd3059608ec2158e351716003415384170846132462b840108d63baa153c3eb0a923b2211dc0fd237e374c1658b8b001a0a9c11d94cb05930044337840107fe3be2153c5230a4a14849e282a7082e108c16442cb81fa149c29185250a42128424d93c5241a11fa164c4c918e10a9e29385230a4a483462041ef8d9a0e0a008c01108da10942e98e9f0cde0044164840508da10940f783bf01fa148c29086790da6199c153851b1912171464242a7880a11b4212852105960a9c63242cb8cde00441658d4f05921014236842703de007c1df85230a420b3c64384db150907be00882c908da109c00f866f059603f47498c73247207bc30d83f91d124e5c1cc446d880a19bc23685018cd610d2236c2cb0022148420285271a9e020c53481291981101616580110a4e148c211842d06663a7c2028c490b8a3132164c0110a4e148c29282c908da108c28c8c4088db1494290893b084a31f42e993f718f10b2600882cb1d260b240b6842d084606d42e9869d02cd101628c813b036a059a167c0fd08de3a3c30f84ed0cf23a7c2bd8ca50bde0b3c829401185960044281840518e6149c2918525036a059c09d83c908464bb49e78c40880b0f242818c7301fa15fc16484c320a65132164c50302da0d4c33786c90a4614942908c71127604ec2018425084e059c63c89e3036624a460f401181fa15fc28a849d21060f2400680110a9611b41e982c9080a108c28c83e8880b0b2c07e862f0d8e1b0c29285210a0231f41a986b70f5a1012164c2c928b62df2202c5250a4224ec20284250b8a31e2280c66f0a4a14842e78de10986028c4f1446d81fa149c29185250a02193c5be861d059234cc691846c8a03149c291852528b61404236851e8a0303f409d86030a01152e47c80fc8a2b00d470144aba5fe3aba246c481086d11fe638846d88463102165c66f059611261e4868e8733100c74f42cb81fa0b2c1aad1e31d050b2e1aa8e991b361e743d380fd05963a241248e9f016f19ac05b42cb81fa16ac1fd8dbb05963a7a1aad1e301f908de6cd864919b9039e30c80e7089107ce2b683aa82df15b499f92ae8293) (q (ReplayFast.packedGroup 6 0x51c7038298800f1a2c7e68e07000d033e38680cf25be034e0f08283298e1a9a067c5bd047a0d0414c40cd8dae0af4177403385e2231c01980cd019e0bc41b48359006a435c869867d05a208d2067c0e1019a00cc2c182f1118e04049e59335075e033c01a84310b1602bc17887a1085a0e3429680a3046a018401a870106be3692067c1c700660bc446380e1020200d4218858b0b064f2c99a83af042201ac06985d9019e2072080c13901c2160c307860d08620bc410581d9003e508c02981bc81c30bc446380331455033617888c7006628ac066858304160844a3081c7075e3954069c4310b1602bc03580351c96184423c86ed02e20e34069872b0e621d6c3f1878704aa14d4109850317d6250c01f943f23964c2413740cd8bda0bc44638033075e10c42c58583019a1764057820b0422071c0358259019f1d7c39980a3019d00ce218801f049e00cc2ac82f1121500ce1278431003e0bc40198551121500ce12782f10d22014c32b82f11c3e19a436b87030b06249417888c7049e10c400f8e1f0cd21a44233890b0b664e5c36b81d5000619dc2c181e90bf621dc0c9818b104e059c2f8849d01c200d40198e251b2a04ac0808a410b41075612787030b0610c400f82f103aa084434984b90cca198c06c886300250756178869103aa093e1788918847f2fac2af877284775354509831515d108de0d88429022a1c740b6810d098d088e27b8286843f151c2a48836840b19541b292631b3107f63ab90e283df09dc13a898280eb15ac1008074807319ec01c82c311d634543a4853f0ffe385a0f1c1df0a8107362888b0a80b3073400181e303f9015e02c805683c70814381800303c61f9c256821f063e4f4c7e683cf02c607ba10fc0031231081600187e727a652bc3b941ef886232cc0f741fda7a610c400f8fcd04b607f20f1c1e3039a10c400f85e70bd23f34436808503fb0f442bf822483df21040fe41c992e612048084177a4fe0caa090c3c9039210941e681cd086215740818121132623a4a31880a824310c42ae81ef0656372c1928177041a048439781fd040a04e48de81570b590816a0383690ee507f672580350c2252bc67f8d0106b20d6a0f7c70b081a473c2718330839b10942188703039a0114001801f02a2051403281ef03320fb412d81e38e06078a0f7c431258216b20e6c1cd00061c0c0f6c431003e096c30841cd839a10c465941cd91aa0f24001870308620f34212842d28ce073c2038603078e184472592c109962ccc40381cd127248340908e2328e2113430541cda542473c0b1930928e2073446e41e3800618420e7c5b509d5072e10f8222834310c400f8369024a34020cbc19d0c7614ba02bc0570abd060e01a823e82ef46ec405416f84ba11720a4c6811e4103f60cb81e281df10c400f883c81cf41440078dbe81874074123850e80c32cdc2ff84d309ba308a02ad0bd05664072000c0010fdd00de5f5815d0ee50046808901507e64072004c5f90419001e353859303ca19c41474005806a13a2001c0030862007c0038005079e491c6858615010d00162188103000e0214001860d0af610c42ae85d50b5e0012003c00300120f3c0034009886232cc3068003000e00fc14d87eb02060362003c60d042224242d785fc800b1c0c1088623041d000e001843102061a42001c431196615743068703079e011c2be847b0d220a0434583db05d208340e581230ac900061448005000600040948035195d00060018001090a00ec29285210f9607ca000c0030002004407e84491d06011c1e79051198e125c25540038002000c003848f1a9d001e00381510021001e001801101fa001c048815d23c636ec1168e5c800f001c008804501fa149c290815d02be04541b893e907da0f247478e93083e11a41538c3a800f00041aa80fc8007000c0038037036a0154008804501fa126c30f92930012007c0778cbb004d015600880fd0936187c94980010126023c25d815f1d6a0fc47544037802201540a8803680ab004407e849b0c3e4a4c004801f01de35fc0228001011a030c01386a500c211f416040378022051400880fd0936187c94980010266047c25d81fd02ba37041168e62801303bc02284f3028a054438e8853023e04ca003c0030002004407e8d55000e037406b80f3085e002423382c91b7e51c427884bb02e5002621386a52729001e00180fd000e0ccc6b880370a06124c0044037800e0ccc2444007800e32841d385270a4200dc6b881031a8e04bc0d08a68806f00046aa9395000600dc49d86a5089611f4004c3f3001100de0008d55082e167a003c001079a3552001c001000635541e680031ad6000c650866d1abe11ac01b8007025e351a003c0fd0a4614941cb878f23c21ef422180e701c2350442082c705a605ba001c003002203f429385230a4a3b9c235815f03da05143c787990f7a110c22080e7000e03842a18e3302ba0f7c6e987a523523b4201bc5250a4211ac27085230a4a1f243e687bd0f26110429e83aa8007000c002c001079a00d46fa4003802203f429185250006334423581ed0f1e1ef422180e701c200dc65a40038006001201bc92f1ba60b2c42040058ada00c41d587910e2a1e3c3de86c90a4605dc0c186c30a4a080401a8dff08861104002853f1af604c42ce4003802211ac10240018a4a) (ReplayFast.packedGroup 6 0x21ac26b86050c6a18fc25b41038096142c06a93c1106203c4570818704aa280c26a8ade81e303c49e082550206050c0a88981030e51aa0a8c1a70b8a4f0412a821505222cec362886b08462aba0a1c5c512ae0a344fe81ab074221aa081cb0d030e3ba2078d3c10619012e06a898900964f0412a86bb15d208ec06281431635031610a842315e5012e07d813b0a0603540788abd0366262458b81ad08a2012c58d8103028a0d9c01a85d312822b6412790bd01464ca421a8297154e03142fb8217159505160d9813b10ca00240b4410381e2252c5098abd0366114417883d705ea158c5658367049e5362025c0d51312140c07d80f10146284c55e8b1700960164080404b806a06cc09d84510b6e059c127810d115a174424d84a309fa021c0ee86a3009503c60788b1b14262c5c2cb84dd25ea095419086ca81e32624a5b8ae90b2e112c97a866704a252cc10a8af281ab10bc07080fb01aa227458b8a1309ba165c12a844b194e0f04366821f0d3d035621780fb01c2140c288843116261bc450681190276051401a85d3156e0d9406a825511ae03c42188b130de2181c2ef842715d903c6401880f02061ad434b84fc81ab04ec01a81b10e0e4154011831b01aa02f40788054828b10c45898a0d15c60dbc0d3842711162bb2081c44b0a65040626e825481b707a40f140c783f62f9a01bc681051100260a88145006e0024081820901b604044f781d1011e108c063410182be036c9df81f70649036e0fb8037020605440a285f9041200240ae8115008a040447883ed051e036c192891d0996079c2a3822481b705440a281030bf2057408a8101008a23c401b831d01b50a3e0a88145020617e40ae81150202011447881f700b20a3a080c1f7006e040c0a881450bf20824004808f020227bc14c805906490a66048843525be0efc09a823c83ef00dc081800902ba057c0a8854525420c641c886d103ee3314a08823c851f036c1924103851e00241e7810302ba0a6404887728533390c147c20d006d07de00483ba81b74f943b44009806e057408a814502a20114053817301b603a40048026806f057408a8145008a00dc1478173105e07dc14c829d800e0c8214cc02306410a3e01b83ba82ef15144234037812205dc02c803682ef05440bb8091006f174c01b417782ba05da144cf1907ca3d72143cc651876382c60a40d981b2084210fc54f043d0496366812483eb07d4172426983220e4a0c4c18904d1047637f811c81cf125c0734283803a0a720f0c43103c109ee298839a84ef2e0c17141bd837606f20b2c2e102c9048e091817e81b3004c06c4275806a375a134c1990555099613d87c284c34e6c7f8425584aa2c542168b19163a10bc4c380a314220694273842315e109764998be484ab095457380350b322c7212acb1d04aa0d9411a42558a22095458c825d25b2261a12ec5cb04ba00d4218935084bb0d4c1b38ad7163a1bcc2e5851127a220ac3f28a110352096212ac255118d096e288895e84b31bcc41142558862261c0d68b1d04aa1c2c8e792bf114a2b5a12ac431130e06b458e86f30a2214d43f4878b05e22b9c9ef8234849f35b4154423f9a161a5211ec185086908ce3ed8a97061228ea10bc26905b204ca0f2cc65052230520f0c5ed0bd62a720efc46720a21622006c433001a331444a41d98b863e72078c0f10172191a0eac1292039074e01a90d2839b1b9c34882ba827b04ac09e40758252121c03a41a183e619ec6ec419d842e0e5a0c9c12107a1051e0a381530265062e2168a75182e062c178855b062a221c635418b884610b40c5835307660d5a0c5c423085a30f421789db01620f4c0c587890f72104c3609332831710b421789db03560dec780837c830f145c0c3416d8d4205b208ec6fb0dea325a07ec0fd0a81040604789ef052503ee23a81cd16210386a5f8b170a262be2069c3cf1065033e2a283248027004c218801f0e064b044858381023a034c685886c8027034c9e085ed0e064b0400185c10862007c2a885490ab2169c2d885b3129a004c96f82650316033c43193b30a36209c0198353006a05c4281866701c203ec1be87890f5e040405189f3267627a2080cf9708121a1c1d384b281f7302c4e38c2701460f547cf40e182e22e9c3b294a112c21bcc05182f681a71c0c96080030bda10c406985510a9215642d9894d002609940c593b301c2040c77b83b1104e003c0ce81a081c31c0c96080d3148e1a42069c431003e1c0c485838103a5033e0c983a2819b0a0c09d862a819716c417540c1806a403205ec1b30aa501ee1938086800f07a40428807109a07a40428707053e0e1c069807b000e1b6414c814b244e09fa003c07b03d21c1c426829f070e02f40698085000e4b0421a8233069202e4066817e800f163c703800705320cfc147407b83d201ec0428035085a174c2fa8be8817b034c8e880cf10e501ee0f48085010e21341b3884d070e07a401a870704c2038445480d303d221341c3870704c247440dd807b0326066406080b9019602f414c926f0c06146c0b38101004e114c07d410183d2021402383d080f7040403185f901324b8403d823e8203122c0f281df0aa249bc301851b05c103860f48707109a0e1c8e881bb028e0a642fc82710506079493780e10c064e24431859081c307a442683870e0e)))) (q (q (ReplayFast.packedGroup 6 0x2ebc63482b51161017e0d9805f06f6296403180ef002e038409f851106f629642698c5d03d21c1c059931e827f01bc37e845481c3005c1bd8a59034a06cc09f83532766005c57f80e125b104fe2b1831f15622bfc2e3836525b2368c281814515ed03be03191c715f21c1c94d80b386360a72031c37b14b2005c0dc806313be06949d98aff006a01bc211882d187e0dcc631406380c6005c1bd8a59034a06e405184e72766108c5cf81c115d5018e0dc805fa38e4904003897c802f29d40598c1717620c1c02f8c6518da018c4ed81a5002e1c14543813f18c1005e0598c1700c63c0400b405f8a6203bc0d9943100be4904060829d021d017ea18805f048503be60b80ef1761005e6358a75062a018c4ed943914ea31ac26a8c59084630f40588333002e030437d837b096a1db404f806b03161334470843a81e3144422a40b3806a36e42e980b3018207045d840b383664ecc16a86532215018e217803500c6240c53a804118ca06a46368db9084e1bcc2888535187a440c3ee85e50166147c3ad818104ae2fec109872480c729d460b8bb1060e018a077c98d18d9018e01a8c6d085e2314632405f863e511200bc9db05160c4413e831113b60a2c0d58c6d0dea0e143c4873313b6005c2118c3c802f0a2c0d5806f2455000e00180f11b15000ea1181490ba610c4001850d0afa0a0407780170aba183c1748e68802f508c68581430ba614342be80ef050217540a48003006a091430783cf0b4e083416d82e9002e018c02f87610be2051c18f814e829314340a4800302a20f3c6e541518ba6000c0a4857d0bda0c64950870b06ce068c6c58d0b2846175426283c923fa11ec2d38035033219d4261887b029f22a420a82348293004c2e941438ba610c400f92750c2a2cb2078c57d0a19000e2e98003006a183c2fd80850a1a0f240a1800122023ce4875802f0ade454c6ea80a30ffa3e8c3a68119001203c491141438a82050c14e832682870b6c0a140038c1a183c001832b0642253417540038c1e0c0c00185410c1e4afc0d9814f04e2050e2d382ea8007000c12a850d006a183c0d1857d1b161052001c5fb0005042e0fc87d6820300d42e3857281e30bb445480e30ba610c4306860f1966065a066c0052486077204ac095013a1082044c9730392437a03ec30b025604bc0a44005873e09b40fe40038182050c1b381510006004c96940038182050c1b38389018204040a181510112119c00180350e0619dc18d808500fa0334001822f04ea18342c78039000903360d9836701e200d4085810d02c203348f584a311b222dc21293bd0002178c189407d8ea612f413a807d047103363bb87eb01990226044936b148e24220a8c14301820ee40a8805917d505461b381b30e0649042ab81cb0a9223320a1d2a10181040621680c081e3050c2dd40c181e22bec5078b1b1572136c26c825516261c14060835306c24afc57240c19636283c0788afb02a22b1c55c82f509b22c4c07f84db04aa1c1432080c115ca040428c8b0d11062b54211833306ce2bbc1d9850f07aa0b9c8b791e305ad04060608ae5141e03c457d84d90a8a2c4a060ca0f01e22bec0a88ac715720bd426c8b1301fe136c12a837b064203049df850302c204020a8c0f115f6283c0b381510e0a283c58d8ab9030e2b949c38783101e05a40788afb0c824efc5438472830f05440dc924101e250d45074169963603c457d8ab9141e0d4c1b08ae51df6059a080cb1b141e03c457d8101130a069440d84d916261e0c407913b0a322c3442d862f06ee133c58240f181e205465898b1b0de604044c281ad1282000405182590fbe1fa43ac880f0f160544126937910a24f441098b0d15ca1c9456a415196360d9455c40f18202261450781a50a3a151457293c116361d5409f80f082032c6c0a88ae509ea04041a9836715aa1a6c217933d162504060a88ae5036e13d4934839116261c1c080416789b609520a8c34f006a0bc42178b1300021c6a005c00b002a076c42e414385460784323413b90e60872081c52d1acd03568d6869104a903162f083d8817b28b426e8b968097142c42d40018a06035400080e1009602f42898989036a10b458d8ff915d2095411d80c4817b012c00080e101aa140c56e897d277e23dc2168afb042a108c575404b80024ffc07040018a0600042a280010096144406a850301f604ec55b84510366040c05e8167006a093c2e588a900aa04662e980031ca9040e2288983003e042c081800902ba4a0a081cab7027616dc9b980350b96028c456823f1f4d000628180d50096144408180fb02322b8c37a860900021a5c3629309194e0f4c5eb8ae31306061c78587890f7210949798aec8003040c02585110c12035408c8ae30dea0dac4c181ab02a2078c0c38f0b0f121e0439987b90002196c0b484d703de2a846c083f92686050a0f7c62f0e0617b4703817e82d31bd4288816883c7012c08180d50a2203ec0a8860915c61bd41b5898303560954471881b0f02000432f865d158a4bd458141518206012c2888609156e035407d811915c6260c0d5815111ae238c42285c11c96329c5eb41518a2205420b4c4031b2605a20c3c01303dd05460a8816980262a820a8c5e502871094576411995c61bd44c181ab112604645898291156e18247858be50f0e1b142ed85dd100a) (q (ReplayFast.packedGroup 6 0x18c288910280c710c401182b1006a10bc61b8a65294206a42138c0f0bbe2da4031826e808300d402582f1085e1c6c46284390a06141403d804106be0dd45e18063016501061788439086201fc0208265002d01fe178871b0a0a240c08f8503118a012c03281092086176403f8063084e313203fc0690106109c1e8813124024a9421e826a80c7008c0314065804610bc218806480f7008c21784311b721724032c123191a018e33386bf089606249e28368809710bc03d80350106008c23886530c5e0c9419582f1085e10c4031806500fe0d8c08e837f0f06203c0bc86b50096321434b8ca70fc101fe17889030106008c238862f06560c94329806300ca00d465c8069085e10c45cb8c2f084e302c2ef82050a060332032c03500462314032911d006a23140328511004610c426e8a61040a01f6213811280cb14440118431046a298c61a836503520814362825a80c700d4011842f00fa019461c871b00c6323a03ec035004610bc2188c9318662f241af826502122db4038c5d902210196011842f09ba00d4532871b0752018e97a8116804700d4041842f1206008c04c807b1e79008e0418379004601a404183d100fa018c04180d7084e01a41e88433036e052c032807080fb020c03483d1084e008c0db80d7013204541c886d100c6369c038c0a7276219349524063836e008c038807f00c602644818069010610c42718327006a2ccc4a082c721c6441c0ce906280e30574004838a8047018c0348083244e01c41e8837909c6008a038c1b7010601c406f8e6103ae0264481806900fa0be405a81b70b02041203ec1b70106037c05a81d71cc216044818069038600d42668d4503b901c60db808301be02d40eb8e610b02489c04c890300d201c40cd83eb07d232e4099820f00fa13b42944133836e020c06f80b503ae39842c083e900c60264034842f00ce25ac45d407f88ce018c04c890300d2020c218807f0ca600d44a081ea821700c41d54071810601a41e840638266150414f81e901320c9c16c8427120601a42178083086200d45f482a507e601c41fe8063021501c6038825e826715040f480690106489c3f84099a76a06dc920808300d20f448e88541276a19dc4818069010610c406480351282026208fc0690a06001200dc0350b92006a08dc4312865044e2ef8a5681db10c400b88d3008102960d780c50a2228a204cd1071e7a418c0fa90e280f3441c79e90ef0236438a034c08300f201a42324079813201e403483c9120610bc04180a50106031c19380d4813301e403484271206047c0998099085e020c0638a0315c62b6c00081a90bbe00d45b44099920601e407688e1079204cc04180c70132044c444892b10b104ce0418431018e0302076c90300d201e4348811f05e2020c06380ec826310bc09181311676069c0d78a908263177c2f08b54824710c460040ed884e10bc21880c1044e165c01a80010e3628340768aec823f1a4404180c7004600d407ad10b220e00e480e40a599aa031c5eb407980f210bc03dc431015a03d46b3407980d21a441b680790862250203cc5410792029403d9053010606ec03c407b814a23840f4808300f5045e1a193a3022d03be30b815509b2099a052c0ad085e10c49c985c90b96048a04cd05300f3047c0cc80a503ad01c61008f3680d300d4099857f084e240c04180692366075c14284310ca604c4913844e80d304cc8f183c9084e240c04180c9093a125c034807100f2031c79e9107203a43f41e590ee80f310bc041843101924e4c05685f502d613742b48d670c96516c03c8f1d202600bc100807280f31a24343842f010604a479c82b31e5e01e40b68369241206c406b833b067a0d4203cc38706364ed400380ef10c203ea038d0d50a1e1114056406988ce04cc8f183c9120610bc041843101920d4c14280d701ba01a41c886cf0e0e52d43f087730b9205bc06180c71e7a0154094839500e101a6481813306a60a1406e80d70792020c4a1849d23c602440b7823729ca0d142e68069065a076c03c8099065104ce041837882631a24295412389a63202063c0c71ec1046e018807281df0abc2da83eb0526050204dc64301360fa43be841b0266005400e812281db069c12040e983aa3cf2070ca9518da136464940d184220952059c96f147502c60d3825c815f2e5c1ae80c5165101de4918129030501860b8821b0406018413d8a2502fa0342031c435013605ca012cbaf004a017c4258bf914e6018c03b815d001224bc07680e9081e1de45ef407780be27640128c691096005c2e280a306d2174c7e94063975e017c60a89d903ca00945fc8c691096005c1b483070a9a1e1c40287810eea1a6c0d5850f00c60adc9c28213115e090403b92df1875018e2e28576804b005c02f8c150dfe27640d5802500ee17840578130804b005c02f8c1513b229cc5d78307004a085461d4025a5be00945d7821903822be40e8831d126e2522012c01700be305437f89d903ca29cc5d78307066a1e0c3ac802504260d7c9c980a3049900960318c5714e6017c60a8baf060e08ac012942702360efc0c8811f06720652012c01700be305437f89d903ca0cd43c487b90cee0a1c61d80250162213c2d485690f8206fa031ca7317be005c02f8c150dfe27640f28baf060e0cd43c388050f06203c3c2876f26aa) (ReplayFast.packedGroup 6 0x1bcc07840b180164b02055c00b1c9502a63f98336814b00d4061409f84020632018cf9b1f2e3ea47ce8f110aea04bc028810b00623442046c5f702690226381800b03d90196005840c80bf199c0524057810a015c2e08367036600d48e38beb1972194c9428165093a133202bc5c1006a05848f181dc808300d4012c0250242016400681630012064c04281e90082194c13b822912d900960128041801200340b184af094e055c00180050126010402b83c30c4a32e4066404184f2106c0794025801a058c004808906a6000c00b80051656010452386530d121a1c2fe805f09d64efc0128697044602fc260825b01dd01060018163001a002404480050082015c6dc80c701e9015e02b80aa8083058c0ab80c0801b0f3c0ab814b008208342fc81e902c6002402381df000602c405680b5011a27bc00691b30c8a151c07a81e725c236e2006c04102ae011c05a89ef02c600349e080ce801b01040ab8047016a27bc058820d0792055c05a80ad0152052c2fc81630012000c03280d928c60034725826303cd0196064883e8083052c0b1800900060374020809f01960f2406980b11282036407a91030db2019407d40cb8296055c2a085f90a82011c05880ad016a023416c80da813f058c0bb404181ba058c004804703be0d4c04f80030082151421180cb1b72031a020c3c902c6002402381df0c8a46cc118854701ba052c0ab800300f2034ca6e80410c7204a42a08a0681bb000c725842d008e058c0ab80af0162034c05a9309011a4b84134854101f623b2020ce871e7900060008040804b0004012405f8002017a06cc0010479035e000874081a7000423b40cb8002118a064c00104fd031600082fe8183000418b40bf800205c205dc001064502e60008828816b00042b2401f803e2392058c0010e9d02be0008630815b000473b40ab803e21a2054c0011965029e00f85f2814b007c41d40a1803e18b204ec0010155026600089ac811700044d04027803e009a041c00112e1020600089de80ff00044c4407d800227e203dc00113ed01e6000843480e300044f940698002279a033c0011399007e000801e80c702740314065a72213fa031c2cd1a9101862b781ff02790176000943e80b7002c72580fc80a7002c9e5404b82721daa020d43f000900de2bc824b078900ce01983cf084a002c2188035006e12943d44037801636ac0bd40238afe117a010c5d300171094029860f0c1a0084218801f0006008c1ee86d7006e0a6c71e815902c6057c0a683031a16023402e81190016073201bc0530006362c019817a8047008404280cb006a008400180d90416034c199808100b6071c02983cf0c1e1834218801f0006027c14d8cad1966508c1758d0b0fd6231c01981370b4e23242df8673037a00d403040218006021c001821080170d4c1ac81250699000648184310002008401a85f5219610c401085f5004610bc07b80350002240c034808300162e745e48bcd147608cc18882fb157a2dfc334881f006e2cbc2f080c5025e13640598b6906a61a041ba807f046d00de481808301724c0ca4f804b0ae5002e21880210bea008c01a8001120610bc0418037017201041b184e51202233c1c68a35178a19a4981800b293e0404025c30101bd01060108023006a10c42fa8037120610bc0418b97173228b428881b1189e04040af9102806f008c21780f70862032401b8b9717322c8c28885e10b2900de1b184e5015d008601a80011206008401b85cb219500de01080010046240c21880370562432a01bc021085e10c401b8c930e36046c07085030a0a019201bc0210002240c0964021804610bc2188021122a00dc18382f306be02b45098a91152a29245d3818f00e2029201bc023122a10bc21882b118662ba461b8a6503520bd45ed803709a62da4612807b25ea09ba01bc431186e17642f0811116990086011842f0862008418380411202233c61780370bb217840888b46806f00841838431004610bc0208c2f0de20e3446786691202000440f890706ca172c9328607184e200c40786bd182a0004011890300d2020c28d823706d20a0c38e812f006d0106010830706ca172c011842f086214440d484d9261a368c07686c50b2a2dec61492f5087d00860008023085e10c40108a6100fa297c28882050c5e19fc3488a6280430d942e58001004610bc21886f509ca2404467838d10ea19a440f8a8d00421954932889b1012200c54281750f72203c35e8a730a3608dc1b4860b05060f4c38e930702da29a44788419082e02fa010c5d90bc2044451140018002020c0eb8023120601a414281f101761ba2000c035120610c421780212726012c03490e30af2020c79e80dd01ae19dc0649107018e01e4000831d00ce11743448687217a073c002816302be030c094848519f50006011842f086218245718a0d162e000405880c0804301042188023056200d4481842f00420a84881802300820084217808b009601fc031407b983613645324063806a008c217808b0a3e240c034808303ae16e4266402180c6146c031843100460104158834b006a10bc03d94a1087e109c4b085df0c0e21fc40481a90042297203dc035120601a403d84cd00ff035c0b180a9014e116c08a85d680f7240c6a4807b02c61dca03dc41b0141018e218802300820ac401a804b1206))) (q (ReplayFast.packedGroup 6 0x7400688df003e0f3c788401f9f52080403a802f1eca012424f8b8b079222b48f68f9c801f00648f1800d123e006424e90830052010c006801d003e003c12485691e220b140948ccf251d003e00c800d23ce0064841800f07f60f248748a8921cd007e0058019093a11bc6dc400d9b1e003200ec2491f49006600c80470b820f3c1bc80ad00a100662e0801904c23e8c1fb8f9f003a478c7b28285079e3c441628481025233ec5f58ddb1f29007600c8fa307ee3e7c1e48f9d0b8209841e78f1111be16141ce8beb050a376c45640198b82100c230400d8016013c0018009008e00341d882310082004c02a8db8801b013c00183cf07920024020801f0032108c0268047001a3f340c2805f016500361d6804f00060f3c1e480090082007c00c8423008e0034248801d022d007e01c80a4803b029c0c2801e801b0064211804f009a000c009800d0016007200cc00b009e010400483c9079e011c03c9269036a01649e0851d0aaa5394214808f0032009a02cc00b009e010403c9269008e000c00483cf00260bc41d882310072014c02ac013090e0152029c00b002e30fc2838215010100e600980530072015612390d680731ab4054803880a7442435681d2801b013c001800d0609013e1e786910a5a041c068404b8016359a01dcfa103b23e92012c00b0042009401a801300764f046b3403b806a14b40058025004200d4009803b05620d7c027804b00822342025c03500962342027c0210076002401a801304922fac1429209115900ee01080350026172c0058021006a004c2e4807b00160094010803500264b540038d6724d2010405188de804b002c01d8035004a0084009939305e201e4026862700a6013c1df8229080222b2029c00b0042189c00982b107fa1c6a027c00b2726172c0038d6709a21724640400780160c6c18f800712810136020800905d90096005804d007600d401280150042004c1e488f517d64e6c33d8d671f9a025409d89531152127c24c85e300c60fdc4ae404d807600d401082ed00120a1201dc035001600840098691020500de01080128067038c176803321ca000c009840100823ea2019c2ed01c6000c00688f4805b1114287401d846a198426e8bc8802b002c03c40138026438c00a83cf1e79004e00a8f3d003a00b4885801308d64fac87e40138026432c016910b003a441c16e8d2905720ab486a90bd02ba008a009c3a7003a0024009402d807a005479e8483005a418c04281e9220e161c0d0402d8906005479e88b321960b746b7402392a6374a00ac06b018e007400a91e30046002410880d480473e9c00e801523c6442c1ca802f00d6031c883867b079243bc0518072803b008c00e80151e7900ae4a98d36804700ac80e801d1e7a00b48838395018e00dc01982c3057e015488590d50c42008c2bf865711f219dc23390fd09de4a3c07290ef09f20134027906305a618a4952808d0bf900ce01b801d220e3cf404f8032806f0074074402b803a3cf400a802b00670f24877402ba20e407400e8f3d2196049c01684a9040e336c68e82730e42442c3899403038a12c407390fc803b0f3c80e808503d2438c24280f5203a02140f4801d2902432a00ec08503d2407401d83a70412441c0ad906303e60afc02a879121aa1c543198677197201044a9838f06320da200ad0e3002a00dc80e4015802600540af8004802b011402e401383ba0584142400b80660074055800b0da21c2c032400b885a014c055817f0bd602c400980350056002c2fd8beb0426094c00a805b018a0a540588053015605fc2f38059001600ac1428beb25b6094c03b91e30f7612641d680a080b3002c01a80590056133200ec03300390196009832b0e062544195405980b200ac0058bea80b31094900402b805600ce009808480570164009801d0656007402092a0803b021c009c02b003a004c0058931012200cc028c0410ee5007600e802b1c86004a015c02b11fe00ac0098041001602bc3b9402b8326004e212808b11fe00ac00983cf10be0194192402b80de07a400585fb012e00d404480511e7a3e9c01583c921de15bc6ea87f50ff61c4c39381c519b643f443d807680a302d4044803500de01442c291e700de16141e483fb21cd01460378569011200d404b81e90bf616741e487f50ff61c4c39382491e223e740e280511f4221e443d8f64816b002c2d24089812e00d405b8425016a10b400583d1041a14a404481dc816f00d400584cc816b084404bc3cf001610940f8408b801607c2044c42509da0fbc04b851e80df01bc045800b032602dc044406f811602d409083cf00dd022e212800b006a022c900825f220d02d601982108117002c451408984be00d4883406f8082074c1e8800b015e034c12f822d215d012e025836880db0efc9c4401b8036102c044806d172201bc9e0807880df006c2058089046a030403780bd00da2e44516922f0d9a030c63b406f80da2e4400d840b0112146c060406d945a01b426c8b9680db006c2058089018214649df84bf1459006e5c780c9084600d45168677173a022c0448b9901762e5c05a851110fe01bc036801b0bba3452064cb8f08460322044c42d172e28b4065808909b22e42065c42d01934a045cb40c388962942060c08b17322e545c785df05fa1ec44008655173902fe183871a816b) (q (ReplayFast.packedGroup 5 0x1dcc0488e43000e00140008035003e1164941829f042208ec0018a12800f000401a8013048e00b40034005800200d4002800905da0032004c00b00021dcc0488022800b002c0008773006a004c00780110012057c22c9283060a001405782de800b00d40028c1b062a000a008c00f006a004c00892a9005500460008773015e002a007c0010ee6002c00880af001d0046005804527c9003e01a80130056000401a8013048e1a62006c02f00250006006800b079e00fc000400d801601041bc4001806a058c000400b80420a14006800b0c4e00d40098249001e11f42428fa302c2248a007c0350026092408781e911ce2fac00789230056005c26680110942367c0184011806a004c0158017094212541e6803b0ac1003e09585cb000d00360058627006a004c006801d12461214124800f010a00640f48f950566358a006c00d0016189c2b080110c4e060c6ce82010e6d00462b08483006a00f4009808503d2367433d84fb004a00aa006c0350b96004a005c0350019001653c85c70015000e010801300960bc435c8003000a004401b94a08023001417886b917b60bd400282f10d72006a002c005060e0bec5bf812f05e20c441838003002200dc2cb40118cd2000c349932b005202cc59787a10bc2071c1d24005800601c403e800509b20202002c00500ce000c04c8071017e134c0348667002a01b405c40058366471c3839241247e0a7403f4003806a00342118021006a000c28e800503ba033404985490022008e086809c802314740088978800700840118011000600e40138a65010600cc5374039806a004c001803909b6014a01cc003061e0c5400d40238022000c03e80231872314c019c233042900463828a87036a14e4211809b00424f040018035002200340198a79151629bc24292ea8067004c0958053090a03fc5d490db07aa2f0a008c705150e06d429c84230136008401a800d099a057c00840078b92009a001c03525aa000c00980070d7600d496a8003002649a4329802b005e012c31e939f0065005e00681dc8017002c00b40378016035a017c00b0be900ae0058db88053002c5e6402780162a52011c00b192d007e004801d8006008c5f5828502a600743dd8cbb0ca6291c8b986890d0e17f4110819f16c64ec4075858d041a0f8ca60841c803b000c1428161006a128c0ee401980060a144a9805706d1003e7d28f11003e006400787290f2e0e5c00e401f890a00760068f9a80333e9478888fb00323e84162844719f63e5c07c8f94803303947d28f1111f60b14030807519f63e5c7d480211f2a1884015400f8a824b447ba400d806e003c00c800d0492) (ReplayFast.packedGroup 0 0x21006a004c2e580010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37559 : (runProg 6 (evenMask 217) (s37559,get4 s37559 0) p37559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h38 h44 h76 h78 h82 h86 h88 h90 h100 h102 h104 h108 h116 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,Z7072,(R u1 Z3 1)⟩,⟨(R u18 Z986 18),(R Z4925 u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u38 Z1943 38),Z5702,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2880 u40 40),(R Z6380 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4118 u76 76) u126 126),(R (R Z7408 u88 88) u116 116),(R u100 Z183 100)⟩,⟨(R u22 Z1194 22),(R Z5045 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u44 Z2149 44),(R Z5861 u126 126),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3088 44),Z6534,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R Z481 u14 14),Z4528,(R (R Z7561 u88 88) u116 116),(R Z481 u14 14)⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨(R u63 Z3274 63),(R Z6702 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4779,Z7740,(R u15 Z738 15)⟩,⟨Z1629,(R Z5521 u90 90),Z1629,Z1629⟩,⟨(R (R Z2593 u82 82) u116 116),Z6244,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3614,Z6933,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,Z7096,(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R Z4961 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,Z5740,Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z6411,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4316 u90 90),Z7451,(R u38 Z251 38)⟩,⟨Z1280,Z5218,Z1280,Z1280⟩,⟨Z2181,Z5959,Z2181,Z2181⟩,⟨(R u127 Z3163 127),Z6564,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4656,Z7591,(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5419 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6092 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,Z6744,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z755 79),(R Z4815 u90 90),(R Z7812 u116 116),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5560 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2672 u36 36),(R Z6283 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3649,(R Z6953 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,Z7133,(R u65 Z63 65)⟩,⟨(R u22 Z1091 22),(R Z4985 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2104,Z5823,Z2104,Z2104⟩,⟨Z2984,Z6450,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z343 79),(R Z4396 u90 90),(R Z7501 u88 88),(R u79 Z343 79)⟩,⟨(R u18 Z1306 18),Z5240,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2236 u108 108),Z5991,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3234 63),Z6595,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4710,Z7642,(R u79 Z659 79)⟩,⟨Z1482,Z5456,Z1482,Z1482⟩,⟨(R u49 Z2516 49),Z6119,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3465,Z6816,Z3465,Z3465⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z4852,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R u100 Z1799 100),(R Z5579 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,Z6315,Z2753,Z2753⟩,⟨Z3703,Z6976,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4066 u76 76) u90 90),(R (R Z7317 u88 88) u116 116),(R u65 Z127 65)⟩,⟨Z1174,(R Z5009 u76 76),Z1174,Z1174⟩,⟨Z2133,Z5844,Z2133,Z2133⟩,⟨(R u63 Z3037 63),Z6498,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,Z4444,(R (R Z7528 u88 88) u116 116),Z406⟩,⟨Z1382,Z5263,Z1382,Z1382⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6022,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3258 127),Z6659,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4740 u76 76),(R Z7694 u116 116),(R u78 Z716 78)⟩,⟨Z1513,Z5495,Z1513,Z1513⟩,⟨(R u113 Z2538 113),Z6148,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3547,(R Z6881 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z965,Z4889,Z965,Z965⟩,⟨Z1911,Z5635,Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z6350 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3760,Z7001,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3831,Z7081,(R (R u1 Z18 1) u17 17)⟩,⟨Z1004,(R Z4931 u76 76),Z1004,Z1004⟩,⟨(R (R u38 Z1950 38) u40 40),Z5726,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z2884 u40 40),(R (R Z6391 u88 88) u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z4202,Z7421,(R u1 Z201 1)⟩,⟨(R u22 Z1198 22),(R Z5049 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2153,(R Z5865 u126 126),Z2153,Z2153⟩,⟨Z3110,Z6539,Z3110,Z3110⟩⟩,⟨⟨(R Z485 u14 14),Z4540,(R (R Z7565 u88 88) u116 116),(R Z485 u14 14)⟩,⟨Z1407,(R Z5302 u126 126),Z1407,Z1407⟩,⟨(R u38 Z2353 38),Z6064,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3298 127),(R Z6708 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4783 u126 126),Z7755,(R u79 Z743 79)⟩,⟨Z1645,(R Z5529 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2606 49),Z6252,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3618,Z6938,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R Z7104 u116 116),Z35⟩,⟨(R u22 Z1078 22),(R (R Z4965 u76 76) u126 126),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u104 Z2064 104),Z5744,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2956 113),Z6419,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4328,Z7477,(R u78 Z284 78)⟩,⟨(R Z1286 u90 90),(R Z5222 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2185 u108 108),Z5970,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3175 u126 126),Z6571,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4672 u126 126),Z7606,(R u44 Z580 44)⟩,⟨(R Z1445 u76 76),(R Z5427 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6098,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,Z6777,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z765 15),(R Z4823 u90 90),Z7842,(R u15 Z765 15)⟩,⟨(R u38 Z1729 38),(R (R Z5565 u90 90) u126 126),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2707 49),Z6290,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3671,(R Z6958 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,Z7144,(R u65 Z70 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z4990 u76 76) u126 126),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2109,Z5829,Z2109,Z2109⟩,⟨Z2991,Z6462,Z2991,Z2991⟩⟩,⟨⟨Z353,(R Z4406 u90 90),(R (R Z7509 u88 88) u116 116),Z353⟩,⟨Z1362,Z5245,Z1362,Z1362⟩,⟨Z2241,Z5996,Z2241,Z2241⟩,⟨(R u63 Z3244 63),Z6606,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4718 u126 126),Z7648,(R u78 Z704 78)⟩,⟨Z1494,Z5461,Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6126,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,Z6829,Z3493,Z3493⟩⟩,⟨⟨Z922,Z4856,Z922,Z922⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5583 u90 90) u126 126),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u38 (R u22 Z2769 22) 38),Z6320,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,⟨Z3725,Z6982,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z139,(R Z4080 u76 76),Z7324,Z139⟩,⟨(R Z1180 u88 88),(R Z5032 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),(R Z5849 u126 126),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3051 127),Z6510,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4458,(R Z7533 u88 88),(R u65 Z434 65)⟩,⟨Z1389,(R Z5267 u126 126),Z1389,Z1389⟩,⟨Z2305,Z6028,Z2305,Z2305⟩,⟨(R u127 Z3262 127),(R Z6664 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4746 u76 76),Z7703,(R u78 Z720 78)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),Z5503,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2542 49),(R Z6158 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3566,Z6891,Z3566,Z3566⟩⟩,⟨⟨Z970,Z4894,Z970,Z970⟩,⟨(R Z1919 u102 102),(R Z5649 u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6359 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3764,Z7014,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R Z7085 u88 88),(R u65 Z22 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4935 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R Z1999 u40 40),Z5732,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6398 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z226 65),Z4238,Z7433,(R u65 Z226 65)⟩,⟨Z1202,(R (R Z5053 u76 76) u126 126),Z1202,Z1202⟩,⟨Z2167,Z5869,Z2167,Z2167⟩,⟨(R (R Z3121 u108 108) u116 116),Z6548,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z512,(R Z4552 u126 126),Z7576,Z512⟩,⟨Z1411,(R Z5306 u126 126),Z1411,Z1411⟩,⟨(R u38 Z2362 38),Z6070,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3317,(R Z6717 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),Z4802,Z7764,(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R Z5535 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2634 113),Z6260,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,Z6944,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7116,(R u1 Z39 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z4973 u76 76) u90 90),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5748,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2969,(R Z6438 u116 116),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z309 15),Z4356,Z7488,(R u15 Z309 15)⟩,⟨(R u18 Z1293 18),(R Z5228 u90 90),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2189,(R Z5976 u88 88),Z2189,Z2189⟩,⟨Z3197,Z6580,Z3197,Z3197⟩⟩,⟨⟨Z618,Z4684,Z7629,Z618⟩,⟨Z1464,Z5436,Z1464,Z1464⟩,⟨Z2454,Z6108,Z2454,Z2454⟩,⟨Z3395,(R Z6794 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4831,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1763 u102 102),(R Z5569 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2732 113),Z6298,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3680,Z6963,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4036,Z7161,(R u1 Z92 1)⟩,⟨Z1130,(R Z4998 u76 76),Z1130,Z1130⟩,⟨Z2115,Z5833,Z2115,Z2115⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z6482 u116 116),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4414 u90 90),(R Z7518 u88 88),(R Z377 u40 40)⟩,⟨Z1367,Z5252,Z1367,Z1367⟩,⟨(R u44 Z2248 44),Z6007,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3250 127),(R Z6619 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4728 u126 126),Z7663,(R u78 Z708 78)⟩,⟨Z1499,Z5484,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6132,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,Z6844,Z3500,Z3500⟩⟩,⟨⟨Z948,Z4879,Z948,Z948⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5596,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6339 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3732,(R Z6989 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z162,(R Z4100 u76 76),Z7356,Z162⟩,⟨(R u22 Z1185 22),(R Z5036 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2141,Z5853,Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z6520,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4472,(R Z7542 u88 88),(R u65 Z446 65)⟩,⟨Z1394,Z5290,Z1394,Z1394⟩,⟨Z2328,Z6040,Z2328,Z2328⟩,⟨(R u63 Z3266 63),Z6672,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4750 u76 76) u126 126),Z7721,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5507 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6163,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,Z6899,Z3578,Z3578⟩⟩,⟨⟨(R u18 Z974 18),Z4899,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u38 Z1929 38),Z5661,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2847 127),(R Z6364 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3773,(R Z7034 u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R Z7091 u88 88),(R u65 Z26 65)⟩,⟨Z1063,(R Z4954 u76 76),Z1063,Z1063⟩,⟨(R u104 Z2006 104),Z5736,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),Z6406,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4244,(R Z7441 u116 116),(R u65 Z237 65)⟩,⟨(R Z1259 u17 17),(R Z5208 u90 90),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R Z6559 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4640,Z7584,(R u79 Z550 79)⟩,⟨Z1425,Z5310,Z1425,Z1425⟩,⟨(R u78 Z2378 78),Z6087,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3325,Z6727,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),Z4810,Z7768,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5539 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,Z6272,Z2665,Z2665⟩,⟨Z3642,(R Z6948 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3886,Z7127,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u22 (R u18 Z1087 18) 22),(R (R Z4977 u76 76) u90 90),(R u22 (R u18 Z1087 18) 22),(R u22 (R u18 Z1087 18) 22)⟩,⟨Z2084,(R Z5752 u126 126),Z2084,Z2084⟩,⟨Z2977,Z6443,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),(R Z4366 u126 126),(R Z7497 u88 88),(R u79 Z334 79)⟩,⟨(R u18 Z1299 18),(R Z5232 u90 90),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2229,Z5982,Z2229,Z2229⟩,⟨Z3201,(R Z6590 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4696,Z7635,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1478,Z5447,Z1478,Z1478⟩,⟨(R Z2503 u108 108),(R Z6114 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3413,(R Z6802 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z794 79),Z4842,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1788 u36 36),(R Z5575 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),Z6310,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3686,Z6971,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4054 u76 76),Z7172,(R u65 Z116 65)⟩,⟨Z1154,(R Z5005 u76 76),Z1154,Z1154⟩,⟨Z2122,Z5840,Z2122,Z2122⟩,⟨(R (R Z3017 u90 90) u126 126),Z6492,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨Z390,Z4422,(R Z7522 u88 88),Z390⟩,⟨Z1375,(R Z5257 u126 126),Z1375,Z1375⟩,⟨(R u44 Z2255 44),Z6016,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3254 127),Z6624,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z712 78),(R Z4736 u76 76),Z7687,(R u78 Z712 78)⟩,⟨(R u22 Z1505 22),Z5491,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2534 113),Z6139,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3528,Z6861,Z3528,Z3528⟩⟩,⟨⟨Z952,Z4885,Z952,Z952⟩,⟨(R u38 Z1875 38),Z5606,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2806,Z6344,Z2806,Z2806⟩,⟨Z3742,Z6993,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z173,(R Z4110 u76 76),(R Z7399 u88 88),Z173⟩,⟨Z1190,(R (R Z5041 u76 76) u126 126),Z1190,Z1190⟩,⟨Z2145,Z5857,Z2145,Z2145⟩,⟨Z3080,Z6526,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z452 65),Z4506,(R Z7553 u88 88),(R u65 Z452 65)⟩,⟨Z1399,Z5294,Z1399,Z1399⟩,⟨Z2342,(R Z6048 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3270 63),Z6695,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4772,(R Z7731 u116 116),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5517 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6236,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3593,Z6921,Z3593,Z3593⟩⟩,⟨⟨(R u18 Z982 18),(R Z4903 u126 126),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u38 Z1933 38),Z5689,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2855,(R Z6371 u88 88),Z2855,Z2855⟩,⟨Z3797,Z7062,Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,Z7074,(R u1 Z5 1)⟩,⟨Z988,(R Z4926 u76 76),Z988,Z988⟩,⟨(R u38 Z1944 38),Z5703,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2881,(R Z6387 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4120 u76 76) u126 126),(R Z7409 u88 88),(R u100 Z186 100)⟩,⟨(R u22 Z1195 22),(R (R Z5046 u76 76) u126 126),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u44 Z2150 44),(R Z5862 u126 126),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3091 44),Z6535,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z482 u14 14),Z4532,(R Z7562 u88 88),(R Z482 u14 14)⟩,⟨Z1404,Z5299,Z1404,Z1404⟩,⟨Z2348,Z6060,Z2348,Z2348⟩,⟨(R u127 Z3295 127),(R Z6703 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4780,Z7742,(R u15 Z739 15)⟩,⟨Z1630,(R Z5525 u90 90),Z1630,Z1630⟩,⟨Z2594,Z6246,Z2594,Z2594⟩,⟨Z3615,Z6934,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,Z7097,(R u65 Z31 65)⟩,⟨(R Z1074 u86 86),(R Z4962 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5741,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2952 113),Z6412,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z4318,Z7452,(R u38 (R u22 Z263 22) 38)⟩,⟨(R Z1282 u90 90),Z5219,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2182,Z5960,Z2182,Z2182⟩,⟨(R u127 Z3164 127),Z6566,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4660,Z7596,(R Z562 u76 76)⟩,⟨(R Z1442 u90 90),(R Z5420 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6094,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,Z6747,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z757 79),(R Z4819 u90 90),Z7813,(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5561 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2673 u36 36),(R Z6284 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3651,(R Z6955 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3994 u90 90),Z7135,(R u65 Z65 65)⟩,⟨(R u22 Z1092 22),(R Z4987 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2105,Z5824,Z2105,Z2105⟩,⟨Z2986,Z6456,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z344 79),(R Z4400 u90 90),(R Z7502 u88 88),(R u79 Z344 79)⟩,⟨(R u18 Z1308 18),Z5241,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2237 u108 108),Z5992,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3235 63),Z6596,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4712,Z7643,(R u79 Z660 79)⟩,⟨Z1483,Z5457,Z1483,Z1483⟩,⟨(R u49 Z2518 49),Z6120,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,Z6817,Z3467,Z3467⟩⟩,⟨⟨(R u22 (R u18 Z881 18) 22),Z4853,(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨(R u100 Z1800 100),(R (R Z5580 u90 90) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2755,Z6316,Z2755,Z2755⟩,⟨Z3704,Z6978,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4068 u76 76) u90 90),(R Z7318 u88 88),(R u65 Z128 65)⟩,⟨(R Z1176 u88 88),(R Z5010 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,(R Z5846 u126 126),Z2134,Z2134⟩,⟨(R u127 Z3045 127),Z6499,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4448,(R Z7529 u88 88),(R u1 Z414 1)⟩,⟨Z1383,Z5264,Z1383,Z1383⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6023,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3259 127),Z6660,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4743 u76 76),Z7695,(R u78 Z717 78)⟩,⟨(R u22 Z1515 22),Z5497,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2539 113),Z6154,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3553,Z6886,Z3553,Z3553⟩⟩,⟨⟨Z966,Z4890,Z966,Z966⟩,⟨Z1912,Z5643,Z1912,Z1912⟩,⟨(R u63 Z2820 63),(R Z6354 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3761,Z7007,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R Z7082 u88 88),(R u65 Z19 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4932 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1977,Z5728,Z1977,Z1977⟩,⟨(R Z2885 u40 40),(R (R Z6392 u88 88) u116 116),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4212,Z7422,(R u1 Z213 1)⟩,⟨Z1199,(R (R Z5050 u76 76) u126 126),Z1199,Z1199⟩,⟨Z2154,Z5866,Z2154,Z2154⟩,⟨(R (R Z3118 u108 108) u116 116),Z6540,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z492 78),Z4544,(R Z7566 u88 88),(R u78 Z492 78)⟩,⟨Z1408,Z5303,Z1408,Z1408⟩,⟨(R u38 Z2356 38),Z6066,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3299 127),Z6710,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4799 u90 90),Z7757,(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),(R Z5530 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2610 49),Z6254,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,Z6940,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7105,(R u1 Z36 1)⟩,⟨(R u22 Z1080 22),(R (R Z4966 u76 76) u90 90),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u104 Z2065 104),Z5745,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2958 113),Z6426,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4346,Z7484,(R (R Z296 u86 86) u102 102)⟩,⟨Z1287,(R Z5223 u90 90),Z1287,Z1287⟩,⟨(R Z2186 u108 108),Z5972,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3194,Z6572,Z3194,Z3194⟩⟩,⟨⟨(R u44 Z581 44),Z4676,Z7611,(R u44 Z581 44)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5428 u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6100,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,Z6782,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z766 15),(R Z4824 u90 90),Z7851,(R u15 Z766 15)⟩,⟨(R Z1736 u36 36),(R Z5566 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,Z6959,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4008,Z7146,(R Z87 u82 82)⟩,⟨(R u22 Z1096 22),(R Z4991 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2110,Z5830,Z2110,Z2110⟩,⟨Z2994,Z6470,Z2994,Z2994⟩⟩,⟨⟨Z365,(R Z4408 u90 90),(R Z7510 u88 88),Z365⟩,⟨Z1363,(R Z5246 u126 126),Z1363,Z1363⟩,⟨(R u44 Z2243 44),Z5998,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3247 63),Z6608,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4720 u126 126),Z7650,(R u78 Z705 78)⟩,⟨Z1495,Z5462,Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6128,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,(R Z6836 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z935,Z4857,Z935,Z935⟩,⟨(R u100 Z1848 100),(R Z5584 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z6326,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,⟨Z3726,Z6983,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z141,(R Z4092 u76 76),Z7341,Z141⟩,⟨Z1181,(R Z5033 u76 76),Z1181,Z1181⟩,⟨(R u44 Z2138 44),Z5850,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3056 127),Z6511,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4464,(R Z7535 u88 88),(R u65 Z437 65)⟩,⟨Z1390,Z5285,Z1390,Z1390⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z6667,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4747 u76 76),Z7706,(R u78 Z721 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5504,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6159 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,Z6892,Z3572,Z3572⟩⟩,⟨⟨(R u18 Z971 18),Z4896,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R Z1920 u102 102),Z5650,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6360 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3765,Z7025,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R Z7086 u88 88),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4936 u76 76) u126 126),Z1023,Z1023⟩,⟨(R Z2001 u40 40),Z5733,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,(R Z6399 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),Z4239,Z7434,(R u65 Z227 65)⟩,⟨Z1207,(R Z5054 u76 76),Z1207,Z1207⟩,⟨Z2168,(R Z5870 u126 126),Z2168,Z2168⟩,⟨(R (R Z3122 u108 108) u116 116),Z6555,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4624,Z7577,(R u15 Z518 15)⟩,⟨Z1412,Z5307,Z1412,Z1412⟩,⟨(R u38 Z2365 38),Z6072,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3318,Z6720,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),Z4805,Z7765,(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),(R Z5536 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2635 113),Z6262,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3637,Z6945,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7117,(R u1 Z40 1)⟩,⟨(R u22 Z1084 22),(R (R Z4974 u76 76) u90 90),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2076 104),(R Z5749 u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2971,(R Z6439 u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z320 15),Z4358,(R Z7490 u88 88),(R u15 Z320 15)⟩,⟨(R u18 Z1296 18),(R Z5229 u90 90),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2191 44),Z5978,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3198,Z6586,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),Z4686,(R Z7631 u116 116),(R u15 Z634 15)⟩,⟨Z1469,Z5439,Z1469,Z1469⟩,⟨(R u44 Z2467 44),Z6110,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3397,(R Z6795 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4834,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1765,(R (R Z5571 u90 90) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6300,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3682,Z6965,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4042,Z7162,(R u1 Z101 1)⟩,⟨Z1135,(R Z4999 u76 76),Z1135,Z1135⟩,⟨Z2116,(R Z5837 u126 126),Z2116,Z2116⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z6483 u116 116),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4416 u90 90),(R (R Z7519 u88 88) u116 116),(R Z378 u40 40)⟩,⟨Z1369,Z5254,Z1369,Z1369⟩,⟨(R u44 Z2249 44),Z6008,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3251 127),(R Z6620 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4730 u126 126),Z7665,(R u78 Z709 78)⟩,⟨Z1500,Z5486,Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6134,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3501,(R Z6845 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z949,Z4881,Z949,Z949⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),(R Z6340 u116 116),(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,⟨Z3733,Z6990,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4104 u76 76),Z7361,(R Z164 u36 36)⟩,⟨(R u22 Z1186 22),(R Z5038 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2142,Z5854,Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z6522 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4492,(R (R Z7543 u88 88) u116 116),(R u65 Z447 65)⟩,⟨Z1395,(R Z5291 u126 126),Z1395,Z1395⟩,⟨Z2329,Z6042,Z2329,Z2329⟩,⟨(R u63 Z3267 63),(R Z6690 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4769,Z7728,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5508 u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6164,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3579,Z6900,Z3579,Z3579⟩⟩,⟨⟨Z977,(R Z4900 u126 126),Z977,Z977⟩,⟨(R u38 Z1930 38),(R Z5662 u126 126),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2849 127),(R Z6366 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3774,Z7036,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R (R Z7092 u88 88) u116 116),(R u65 Z27 65)⟩,⟨Z1065,(R Z4955 u76 76),Z1065,Z1065⟩,⟨(R u104 Z2007 104),(R Z5737 u126 126),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2940 113),Z6407,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4248,Z7442,(R u65 Z238 65)⟩,⟨(R Z1260 u17 17),Z5210,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2172,Z5955,Z2172,Z2172⟩,⟨(R u63 Z3128 63),(R Z6560 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4644,Z7586,(R u79 Z551 79)⟩,⟨Z1427,(R Z5311 u126 126),Z1427,Z1427⟩,⟨(R u78 Z2381 78),Z6088,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3326,Z6729,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),Z4811,Z7774,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5540 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),Z6278,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3644,(R Z6949 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3974 u76 76),Z7128,(R u1 Z44 1)⟩,⟨(R u22 (R u18 Z1088 18) 22),(R (R (R Z4978 u76 76) u90 90) u126 126),(R u22 (R u18 Z1088 18) 22),(R u22 (R u18 Z1088 18) 22)⟩,⟨Z2095,Z5819,Z2095,Z2095⟩,⟨Z2978,Z6444,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),(R Z4374 u90 90),(R (R Z7498 u88 88) u116 116),(R u79 Z335 79)⟩,⟨(R u18 Z1302 18),(R Z5233 u90 90),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2230,Z5986,Z2230,Z2230⟩,⟨Z3202,(R Z6591 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4700,Z7639,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1479,Z5450,Z1479,Z1479⟩,⟨(R u49 Z2509 49),(R Z6115 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R (R Z6803 u88 88) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4845,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5576 u90 90) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),Z6311,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3688,Z6972,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4056 u76 76),Z7296,(R u65 Z117 65)⟩,⟨Z1167,(R Z5006 u76 76),Z1167,Z1167⟩,⟨Z2125,Z5841,Z2125,Z2125⟩,⟨Z3018,Z6494,Z3018,Z3018⟩⟩,⟨⟨(R u104 Z392 104),Z4424,(R Z7523 u88 88),(R u104 Z392 104)⟩,⟨Z1376,Z5260,Z1376,Z1376⟩,⟨(R u44 Z2258 44),(R Z6018 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3255 127),Z6626,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4737 u76 76) u90 90),Z7688,(R u78 Z713 78)⟩,⟨Z1507,Z5492,Z1507,Z1507⟩,⟨(R u113 Z2535 113),Z6140,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,(R Z6878 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z960,Z4886,Z960,Z960⟩,⟨(R u38 Z1879 38),(R Z5607 u126 126),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2808 63),Z6346,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3756,Z6995,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4112 u76 76),(R Z7400 u88 88),(R u100 Z174 100)⟩,⟨Z1191,(R Z5042 u76 76),Z1191,Z1191⟩,⟨Z2146,Z5858,Z2146,Z2146⟩,⟨(R u44 Z3085 44),Z6528,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z455,Z4508,(R (R Z7554 u88 88) u116 116),Z455⟩,⟨Z1400,Z5295,Z1400,Z1400⟩,⟨Z2343,Z6050,Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z6696,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4773,Z7732,(R u15 Z732 15)⟩,⟨Z1606,(R Z5518 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2572 113),(R Z6238 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3595,(R Z6929 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u18 Z983 18),(R Z4922 u76 76),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u38 Z1934 38),Z5690,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2859,(R Z6372 u88 88),Z2859,Z2859⟩,⟨Z3799,Z7067,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7078,(R u1 Z9 1)⟩,⟨Z989,(R Z4929 u76 76),Z989,Z989⟩,⟨(R (R u38 Z1945 38) u40 40),Z5705,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2882 u40 40),(R Z6388 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R Z188 u76 76),Z4194,(R Z7410 u88 88),(R Z188 u76 76)⟩,⟨(R u22 Z1196 22),(R Z5047 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u44 Z2151 44),Z5863,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3093,Z6536,Z3093,Z3093⟩⟩,⟨⟨Z483,Z4536,(R Z7563 u88 88),Z483⟩,⟨Z1405,Z5300,Z1405,Z1405⟩,⟨(R u38 Z2350 38),Z6062,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3296 127),(R Z6704 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4781,Z7744,(R u15 Z741 15)⟩,⟨Z1631,(R Z5526 u90 90),Z1631,Z1631⟩,⟨(R u49 Z2597 49),Z6248,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,Z6935,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7098,(R u65 Z32 65)⟩,⟨Z1075,(R Z4963 u76 76),Z1075,Z1075⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5742 u126 126),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2953 113),Z6414,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 (R u22 Z266 22) 38),Z4322,Z7459,(R u38 (R u22 Z266 22) 38)⟩,⟨(R Z1283 u90 90),Z5220,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2183 u108 108),Z5966,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3165 127),Z6568,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4664,Z7597,(R u44 Z578 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5424 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6095,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3355,(R Z6765 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z763 15),(R Z4820 u90 90),Z7817,(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5563 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6286,Z2700,Z2700⟩,⟨Z3661,(R (R Z6956 u88 88) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3996 u90 90),Z7136,(R u65 Z66 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4988 u76 76),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2107,Z5826,Z2107,Z2107⟩,⟨Z2989,Z6458,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),(R Z4402 u90 90),(R Z7504 u88 88),(R u79 Z346 79)⟩,⟨Z1311,Z5243,Z1311,Z1311⟩,⟨(R Z2238 u108 108),Z5994,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),Z6598,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u78 Z702 78),Z4714,Z7644,(R u78 Z702 78)⟩,⟨Z1490,Z5459,Z1490,Z1490⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6122,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3488,(R Z6826 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4854,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1808,(R Z5581 u90 90),Z1808,Z1808⟩,⟨(R u38 Z2767 38),Z6318,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3706,Z6980,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4072 u76 76),(R Z7319 u88 88),(R u65 Z129 65)⟩,⟨(R Z1177 u88 88),(R (R Z5011 u76 76) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5847,Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6500,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4452,(R Z7530 u88 88),(R u1 Z415 1)⟩,⟨Z1387,Z5265,Z1387,Z1387⟩,⟨Z2295,Z6024,Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R Z6662 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 Z718 78),(R Z4744 u76 76),Z7696,(R u78 Z718 78)⟩,⟨(R u22 Z1518 22),Z5499,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2540 113),Z6155,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,(R Z6887 u88 88),Z3560,Z3560⟩⟩,⟨⟨Z967,Z4892,Z967,Z967⟩,⟨Z1917,Z5647,Z1917,Z1917⟩,⟨(R u63 Z2826 63),(R Z6356 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3762,Z7010,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R Z7083 u88 88),(R u65 Z20 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4933 u76 76),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1989,Z5730,Z1989,Z1989⟩,⟨(R u104 Z2888 104),(R Z6394 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z221 65),Z4230,Z7423,(R u65 Z221 65)⟩,⟨Z1200,(R Z5051 u76 76),Z1200,Z1200⟩,⟨Z2155,(R Z5867 u126 126),Z2155,Z2155⟩,⟨(R Z3119 u116 116),Z6546,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z503 78),Z4548,Z7567,(R u78 Z503 78)⟩,⟨Z1409,Z5304,Z1409,Z1409⟩,⟨(R u38 Z2359 38),Z6067,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3300 127),Z6712,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4800,Z7758,(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),(R (R Z5531 u90 90) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2632 113),Z6256,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,Z6942,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7106,(R u1 Z37 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R (R Z4968 u76 76) u90 90),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5746 u126 126),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2961,Z6428,Z2961,Z2961⟩⟩,⟨⟨Z300,Z4348,Z7485,Z300⟩,⟨(R u18 Z1290 18),(R Z5224 u90 90),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2187,(R Z5974 u88 88),Z2187,Z2187⟩,⟨Z3195,Z6578,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z584 44),Z4678,Z7622,(R u44 Z584 44)⟩,⟨Z1447,(R Z5429 u90 90),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6106,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3393,Z6791,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4825 u90 90) u126 126),(R Z7852 u116 116),(R u15 Z767 15)⟩,⟨(R u100 Z1752 100),(R Z5567 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2727 113),(R Z6294 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3675,Z6960,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z88,Z4028,Z7150,Z88⟩,⟨(R u22 Z1100 22),(R Z4995 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2112,(R Z5831 u126 126),Z2112,Z2112⟩,⟨Z3005,Z6472,Z3005,Z3005⟩⟩,⟨⟨(R Z375 u40 40),(R Z4410 u90 90),(R Z7511 u88 88),(R Z375 u40 40)⟩,⟨Z1364,Z5247,Z1364,Z1364⟩,⟨(R u44 Z2245 44),Z6000,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3248 127),Z6615,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 Z706 78),Z4722,Z7652,(R u78 Z706 78)⟩,⟨Z1496,(R Z5463 u126 126),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6130,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,Z6837,Z3496,Z3496⟩⟩,⟨⟨(R Z940 u17 17),(R Z4858 u126 126),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5585 u90 90) u126 126),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6328,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3729,Z6984,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z152,(R Z4096 u76 76),Z7343,Z152⟩,⟨(R u22 Z1183 22),(R Z5034 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u44 Z2139 44),(R Z5851 u126 126),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3057 127),Z6512,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4466 u126 126),(R (R Z7536 u88 88) u116 116),(R u65 Z440 65)⟩,⟨Z1392,Z5288,Z1392,Z1392⟩,⟨Z2326,Z6032,Z2326,Z2326⟩,⟨Z3264,Z6668,Z3264,Z3264⟩⟩,⟨⟨(R u78 Z722 78),(R Z4748 u76 76),Z7710,(R u78 Z722 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5505 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6160 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3574,Z6893,Z3574,Z3574⟩⟩,⟨⟨(R u18 Z972 18),(R Z4897 u126 126),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1922 u102 102),(R Z5652 u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6362 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3767,(R Z7031 u116 116),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7087 u88 88),(R u65 Z24 65)⟩,⟨(R u22 Z1025 22),(R (R Z4952 u76 76) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2002 u40 40),Z5734,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6400 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4240,Z7435,(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5055 u76 76) u126 126),Z1235,Z1235⟩,⟨Z2169,(R Z5871 u126 126),Z2169,Z2169⟩,⟨(R (R Z3123 u108 108) u116 116),Z6556,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4628,Z7578,(R u15 Z524 15)⟩,⟨Z1413,Z5308,Z1413,Z1413⟩,⟨(R Z2371 u14 14),Z6078,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3320,Z6721,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),Z4806,(R Z7766 u116 116),(R u79 Z749 79)⟩,⟨Z1659,(R Z5537 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z6264,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3639,(R Z6946 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3884,Z7118,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u22 Z1085 22),(R (R Z4975 u76 76) u90 90),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5750,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2972,(R Z6440 u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z328 79),Z4362,(R Z7491 u88 88),(R u79 Z328 79)⟩,⟨(R u18 Z1297 18),(R Z5230 u90 90),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2197 44),Z5979,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3199,Z6587,Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4688,Z7632,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1470,Z5440,Z1470,Z1470⟩,⟨(R Z2478 u40 40),Z6111,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3399,(R Z6796 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4835,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1786 u36 36),(R Z5572 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z6302,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3683,Z6969,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,Z7168,(R u1 Z104 1)⟩,⟨Z1150,(R Z5000 u76 76),Z1150,Z1150⟩,⟨Z2119,Z5838,Z2119,Z2119⟩,⟨(R Z3015 u90 90),Z6486,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4418 u90 90) u126 126),(R Z7520 u88 88),(R Z379 u40 40)⟩,⟨Z1370,Z5255,Z1370,Z1370⟩,⟨(R u44 Z2252 44),Z6014,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3252 127),Z6622,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4732 u126 126),Z7683,(R u78 Z710 78)⟩,⟨(R u22 Z1502 22),(R Z5487 u126 126),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2532 113),Z6135,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3505,Z6846,Z3505,Z3505⟩⟩,⟨⟨Z950,Z4883,Z950,Z950⟩,⟨(R u38 Z1873 38),Z5604,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z6342,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,⟨Z3735,Z6991,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4106 u76 76),Z7387,(R Z165 u36 36)⟩,⟨Z1187,(R Z5039 u76 76),Z1187,Z1187⟩,⟨Z2143,Z5855,Z2143,Z2143⟩,⟨Z3068,(R Z6523 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),Z4500,(R Z7544 u88 88),(R u65 Z449 65)⟩,⟨Z1397,Z5292,Z1397,Z1397⟩,⟨Z2330,(R Z6046 u88 88),Z2330,Z2330⟩,⟨(R u63 Z3268 63),(R Z6691 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4770 u90 90),Z7729,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5510 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6166,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3589,(R Z6918 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z980,Z4901,Z980,Z980⟩,⟨(R u38 Z1931 38),Z5683,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2850 127),(R Z6367 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3793,(R Z7054 u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R Z7093 u88 88),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R Z4959 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2009 104),Z5738,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2943 113),Z6408,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4250 u126 126),Z7443,(R u65 Z239 65)⟩,⟨Z1273,Z5211,Z1273,Z1273⟩,⟨Z2179,Z5956,Z2179,Z2179⟩,⟨(R u63 Z3140 63),Z6562,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4648 u126 126),Z7587,(R u79 Z555 79)⟩,⟨Z1429,(R Z5312 u126 126),Z1429,Z1429⟩,⟨(R u78 Z2387 78),(R Z6090 u116 116),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3327,(R Z6734 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z753 79),(R Z4812 u126 126),(R Z7805 u116 116),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5541 u90 90) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u36 36),Z6280,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3645,(R Z6950 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z3976 u76 76),Z7129,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 (R u18 Z1089 18) 22),(R Z4980 u76 76),(R u22 (R u18 Z1089 18) 22),(R u22 (R u18 Z1089 18) 22)⟩,⟨Z2096,Z5820,Z2096,Z2096⟩,⟨Z2981,Z6446,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),(R Z4380 u90 90),(R Z7499 u88 88),(R u79 Z340 79)⟩,⟨(R u18 Z1303 18),(R (R Z5234 u90 90) u126 126),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2231,Z5988,Z2231,Z2231⟩,⟨Z3203,(R Z6592 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),Z4704,(R Z7640 u116 116),(R u79 Z656 79)⟩,⟨Z1480,Z5451,Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R Z6116 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,(R Z6804 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4846,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,(R Z5577 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2745 113),Z6312,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,Z6973,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4062 u76 76),(R Z7309 u88 88),(R u65 Z118 65)⟩,⟨Z1168,(R Z5007 u76 76),Z1168,Z1168⟩,⟨Z2130,(R Z5842 u126 126),Z2130,Z2130⟩,⟨(R u63 Z3024 63),Z6495,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4428,(R Z7525 u88 88),(R u104 Z394 104)⟩,⟨Z1377,Z5261,Z1377,Z1377⟩,⟨(R u44 Z2261 44),(R Z6019 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3256 127),Z6628,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4738 u76 76),Z7689,(R u78 Z714 78)⟩,⟨(R u22 Z1509 22),(R Z5493 u126 126),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2536 113),Z6146,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3540,Z6879,Z3540,Z3540⟩⟩,⟨⟨Z961,Z4887,Z961,Z961⟩,⟨Z1885,Z5628,Z1885,Z1885⟩,⟨(R u63 Z2811 63),Z6347,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3758,Z6997,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4114 u76 76),(R Z7401 u88 88),(R u100 Z177 100)⟩,⟨Z1192,(R Z5043 u76 76),Z1192,Z1192⟩,⟨(R u44 Z2147 44),(R Z5859 u126 126),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3086,Z6530,Z3086,Z3086⟩⟩,⟨⟨Z459,(R Z4510 u126 126),(R Z7555 u88 88),Z459⟩,⟨Z1401,Z5296,Z1401,Z1401⟩,⟨Z2344,Z6052,Z2344,Z2344⟩,⟨(R u63 Z3272 63),Z6698,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4777,Z7733,(R u15 Z734 15)⟩,⟨Z1627,(R Z5519 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2573 113),(R Z6240 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3596,Z6930,Z3596,Z3596⟩⟩,⟨⟨(R u18 Z984 18),(R (R Z4923 u76 76) u90 90),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u38 Z1941 38),Z5694,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2860,(R Z6378 u88 88),Z2860,Z2860⟩,⟨Z3800,(R Z7068 u88 88),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7080,(R u1 Z12 1)⟩,⟨Z990,(R Z4930 u76 76),Z990,Z990⟩,⟨(R (R u38 Z1948 38) u40 40),Z5725,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2883 u40 40),(R (R Z6390 u88 88) u116 116),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4200 u90 90),Z7412,(R u1 Z200 1)⟩,⟨(R u22 Z1197 22),(R Z5048 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u44 Z2152 44),Z5864,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3101,Z6538,Z3101,Z3101⟩⟩,⟨⟨(R Z484 u14 14),Z4538,(R (R Z7564 u88 88) u116 116),(R Z484 u14 14)⟩,⟨Z1406,Z5301,Z1406,Z1406⟩,⟨Z2351,Z6063,Z2351,Z2351⟩,⟨(R u127 Z3297 127),(R Z6706 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4782,Z7746,(R u79 Z742 79)⟩,⟨Z1644,(R Z5528 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2598 49),Z6250,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,Z6936,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7101,(R u65 Z34 65)⟩,⟨(R u22 (R u18 Z1077 18) 22),(R Z4964 u76 76),(R u22 (R u18 Z1077 18) 22),(R u22 (R u18 Z1077 18) 22)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5743,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2955 113),Z6416,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4326,Z7466,(R u78 Z275 78)⟩,⟨(R Z1285 u90 90),(R Z5221 u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2184 u108 108),Z5968,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3166 127),Z6570,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,Z4668,Z7604,Z579⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5425 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6096,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,(R Z6776 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z764 15),(R Z4822 u90 90),Z7839,(R u15 Z764 15)⟩,⟨Z1712,(R Z5564 u90 90),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6288,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,(R Z6957 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,Z7137,(R u65 Z68 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z4989 u76 76),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2108,Z5828,Z2108,Z2108⟩,⟨Z2990,Z6460,Z2990,Z2990⟩⟩,⟨⟨Z349,(R Z4404 u90 90),(R Z7508 u88 88),Z349⟩,⟨Z1341,Z5244,Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z5995,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3239 63),Z6600,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u78 Z703 78),Z4716,Z7646,(R u78 Z703 78)⟩,⟨Z1491,Z5460,Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6123,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3489,Z6827,Z3489,Z3489⟩⟩,⟨⟨Z917,Z4855,Z917,Z917⟩,⟨Z1817,(R Z5582 u90 90),Z1817,Z1817⟩,⟨(R u22 Z2768 22),Z6319,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3724,Z6981,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u76 76),Z7322,(R u65 Z130 65)⟩,⟨(R Z1179 u88 88),(R Z5030 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z5848,Z2136,Z2136⟩,⟨(R u127 Z3050 127),Z6503,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4456,(R Z7531 u88 88),(R u1 Z426 1)⟩,⟨Z1388,Z5266,Z1388,Z1388⟩,⟨Z2300,Z6026,Z2300,Z2300⟩,⟨(R u127 Z3261 127),(R Z6663 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4745 u76 76),Z7697,(R u78 Z719 78)⟩,⟨(R u78 Z1529 78),Z5501,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2541,Z6156,Z2541,Z2541⟩,⟨Z3563,Z6888,Z3563,Z3563⟩⟩,⟨⟨Z969,(R Z4893 u126 126),Z969,Z969⟩,⟨(R Z1918 u102 102),Z5648,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6358 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3763,Z7012,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R Z7084 u88 88),(R u65 Z21 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4934 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R Z1998 u40 40),(R Z5731 u126 126),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2899 104),(R Z6396 u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z225 65),Z4232,Z7432,(R u65 Z225 65)⟩,⟨Z1201,(R Z5052 u76 76),Z1201,Z1201⟩,⟨Z2156,(R Z5868 u126 126),Z2156,Z2156⟩,⟨(R Z3120 u108 108),Z6547,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4550 u126 126),Z7568,(R (R Z509 u76 76) u90 90)⟩,⟨Z1410,Z5305,Z1410,Z1410⟩,⟨Z2360,Z6068,Z2360,Z2360⟩,⟨(R Z3316 u126 126),Z6713,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z746 79),Z4801,(R Z7763 u116 116),(R u79 Z746 79)⟩,⟨Z1655,(R Z5534 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2633 113),Z6258,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R Z6943 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3880,Z7107,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R (R Z4972 u76 76) u90 90),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5747,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2965,Z6436,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),Z4354,(R Z7486 u116 116),(R u15 Z308 15)⟩,⟨Z1291,(R Z5227 u90 90),Z1291,Z1291⟩,⟨(R Z2188 u108 108),(R Z5975 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3196,Z6579,Z3196,Z3196⟩⟩,⟨⟨(R u44 Z585 44),Z4680,Z7628,(R u44 Z585 44)⟩,⟨Z1452,(R (R Z5430 u90 90) u126 126),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6107,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3394,(R Z6793 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z768 15),Z4827,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1753 100),(R Z5568 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2731 113),(R Z6296 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3677,Z6962,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,Z7159,(R u1 Z91 1)⟩,⟨Z1129,(R Z4996 u76 76),Z1129,Z1129⟩,⟨Z2113,Z5832,Z2113,Z2113⟩,⟨(R Z3012 u126 126),Z6478,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4412 u90 90),(R Z7512 u88 88),(R Z376 u40 40)⟩,⟨Z1366,Z5251,Z1366,Z1366⟩,⟨(R u44 Z2246 44),Z6006,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3249 127),Z6616,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z707 78),Z4724,Z7661,(R u78 Z707 78)⟩,⟨Z1497,Z5481,Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z6131,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,Z6840,Z3498,Z3498⟩⟩,⟨⟨(R Z941 u17 17),Z4876,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5586 u90 90) u126 126),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2801 u86 86) u126 126),Z6336,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3730,Z6986,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z158,(R Z4098 u76 76),Z7351,Z158⟩,⟨(R u22 Z1184 22),(R (R Z5035 u76 76) u126 126),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u44 Z2140 44),(R Z5852 u126 126),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3061 127),Z6519,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4470,(R Z7537 u88 88),(R u65 Z441 65)⟩,⟨Z1393,Z5289,Z1393,Z1393⟩,⟨Z2327,Z6038,Z2327,Z2327⟩,⟨(R u63 Z3265 63),Z6670,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u78 Z723 78),(R Z4749 u76 76),Z7711,(R u78 Z723 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5506,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6162,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3575,Z6895,Z3575,Z3575⟩⟩,⟨⟨(R u18 Z973 18),Z4898,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1923,Z5655,Z1923,Z1923⟩,⟨(R u127 Z2846 127),(R Z6363 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3771,Z7032,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7089 u88 88),(R u65 Z25 65)⟩,⟨Z1037,(R Z4953 u76 76),Z1037,Z1037⟩,⟨(R u104 Z2004 104),Z5735,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),Z6402,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4242,Z7438,(R u65 Z233 65)⟩,⟨Z1236,(R (R Z5056 u76 76) u126 126),Z1236,Z1236⟩,⟨Z2170,(R Z5872 u126 126),Z2170,Z2170⟩,⟨Z3124,(R Z6558 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4636,Z7580,(R u15 Z531 15)⟩,⟨Z1414,(R Z5309 u126 126),Z1414,Z1414⟩,⟨Z2375,Z6080,Z2375,Z2375⟩,⟨Z3324,Z6723,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),Z4809,(R Z7767 u116 116),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5538 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2645 u116 116),Z6270,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3641,(R Z6947 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,Z7126,(R u1 Z42 1)⟩,⟨(R u22 Z1086 22),(R (R Z4976 u76 76) u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2083,(R Z5751 u126 126),Z2083,Z2083⟩,⟨Z2975,Z6442,Z2975,Z2975⟩⟩,⟨⟨(R u79 Z331 79),Z4364,(R Z7493 u88 88),(R u79 Z331 79)⟩,⟨Z1298,(R Z5231 u90 90),Z1298,Z1298⟩,⟨Z2215,Z5980,Z2215,Z2215⟩,⟨Z3200,Z6588,Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4692 u126 126),Z7633,(R u79 (R u78 Z646 78) 79)⟩,⟨Z1471,Z5441,Z1471,Z1471⟩,⟨(R u104 Z2495 104),Z6112,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3412,(R Z6798 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z792 79),Z4836,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1787 u36 36),(R Z5573 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),Z6306,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3684,Z6970,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4048 u126 126),(R Z7171 u116 116),(R u65 Z115 65)⟩,⟨Z1153,(R Z5004 u76 76),Z1153,Z1153⟩,⟨Z2121,Z5839,Z2121,Z2121⟩,⟨(R (R Z3016 u90 90) u126 126),Z6490,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4420 u90 90) u126 126),(R Z7521 u88 88),(R u104 Z383 104)⟩,⟨Z1371,Z5256,Z1371,Z1371⟩,⟨(R u44 Z2254 44),Z6015,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3253 127),Z6623,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4734 u76 76),(R Z7685 u116 116),(R u78 Z711 78)⟩,⟨Z1504,Z5490,Z1504,Z1504⟩,⟨(R u113 Z2533 113),Z6136,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3506,Z6859,Z3506,Z3506⟩⟩,⟨⟨Z951,Z4884,Z951,Z951⟩,⟨(R u38 Z1874 38),Z5605,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z6343,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,⟨Z3739,Z6992,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4108 u76 76),(R Z7395 u116 116),(R Z167 u36 36)⟩,⟨Z1188,(R Z5040 u76 76),Z1188,Z1188⟩,⟨Z2144,(R Z5856 u126 126),Z2144,Z2144⟩,⟨Z3071,(R Z6524 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4502,(R Z7545 u88 88),(R u65 Z450 65)⟩,⟨Z1398,Z5293,Z1398,Z1398⟩,⟨Z2338,(R Z6047 u88 88),Z2338,Z2338⟩,⟨(R u63 Z3269 63),(R Z6692 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4771,(R Z7730 u116 116),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5515 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6168,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3591,Z6919,Z3591,Z3591⟩⟩,⟨⟨(R u18 Z981 18),(R Z4902 u126 126),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u38 Z1932 38),(R Z5686 u126 126),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2852 127),(R Z6368 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3794,Z7058,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R Z7094 u88 88),(R u65 Z29 65)⟩,⟨(R Z1071 u86 86),(R Z4960 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2010 104),Z5739,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2946 113),Z6410,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,(R Z4314 u90 90),Z7449,Z247⟩,⟨Z1274,Z5215,Z1274,Z1274⟩,⟨Z2180,Z5958,Z2180,Z2180⟩,⟨(R u127 Z3162 127),Z6563,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4652,Z7588,(R u79 Z556 79)⟩,⟨Z1438,(R Z5418 u90 90),Z1438,Z1438⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6091 u116 116),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3328,Z6735,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z754 79),(R Z4813 u90 90),Z7806,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5559 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2671 u36 36),(R Z6282 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3647,(R Z6951 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3982,Z7131,(R u65 Z62 65)⟩,⟨(R u22 Z1090 22),(R Z4984 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2099,(R Z5822 u126 126),Z2099,Z2099⟩,⟨Z2983,Z6448,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z341 79),(R Z4392 u90 90),(R Z7500 u88 88),(R u79 Z341 79)⟩,⟨(R u18 Z1305 18),Z5236,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨(R u63 Z3233 63),Z6594,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4708 u126 126),Z7641,(R u79 Z658 79)⟩,⟨Z1481,Z5452,Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z6118,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z6814,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4847,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1796 100),(R Z5578 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2750,Z6314,Z2750,Z2750⟩,⟨Z3699,Z6974,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4064 u76 76),(R Z7310 u88 88),(R u65 Z126 65)⟩,⟨Z1171,(R Z5008 u76 76),Z1171,Z1171⟩,⟨Z2131,Z5843,Z2131,Z2131⟩,⟨(R u63 Z3025 63),Z6496,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4440,(R Z7527 u88 88),(R Z400 u88 88)⟩,⟨Z1381,Z5262,Z1381,Z1381⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6020 u116 116),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3257 127),Z6658,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4739 u76 76),Z7691,(R u78 Z715 78)⟩,⟨(R u22 Z1511 22),Z5494,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2537 113),Z6147,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3542,Z6880,Z3542,Z3542⟩⟩,⟨⟨Z964,(R Z4888 u126 126),Z964,Z964⟩,⟨Z1897,Z5634,Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6348,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3759,Z6999,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4116 u76 76),(R Z7407 u88 88),(R u100 Z180 100)⟩,⟨(R u22 Z1193 22),(R Z5044 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u44 Z2148 44),Z5860,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3087 44),Z6532,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z475,Z4524,(R Z7556 u88 88),Z475⟩,⟨Z1402,(R Z5297 u126 126),Z1402,Z1402⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨(R u63 Z3273 63),Z6700,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4778,Z7739,(R u15 Z737 15)⟩,⟨Z1628,(R (R Z5520 u90 90) u126 126),Z1628,Z1628⟩,⟨(R u113 Z2575 113),Z6242,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3613,(R Z6932 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u18 Z985 18),(R Z4924 u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u38 Z1942 38),Z5696,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2872,(R Z6379 u88 88),Z2872,Z2872⟩,⟨Z3823,Z7071,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37559 ok37559)
