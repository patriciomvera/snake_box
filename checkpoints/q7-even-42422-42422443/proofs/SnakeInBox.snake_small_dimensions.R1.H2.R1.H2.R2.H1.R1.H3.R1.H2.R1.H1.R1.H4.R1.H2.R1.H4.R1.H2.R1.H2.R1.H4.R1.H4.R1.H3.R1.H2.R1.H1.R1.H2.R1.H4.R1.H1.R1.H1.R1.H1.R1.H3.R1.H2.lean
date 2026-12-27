import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260777) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 6715371531134182948888) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 12819005460) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211051) (lf 1044925280483246116) (lf 7584211051) (lf 7584211051))) (node (node (lf 9597722763) (lf 963859940656201752) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 864776894657429532) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 655423) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 15570108476) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 95668451344430) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 1080956277599633448) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718491165) (lf 1004423677276291154) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056889) (lf 1062960569982206012) (lf 1056889) (lf 1056889))) (node (node (lf 15944730714125) (lf 1135026963804553306) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 954865383637680186) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 90169885884436) (lf 16577798375) (lf 16577798375)) (lf 3522871))) (node (node (node (lf 1335431) (lf 3228021) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 83570937135128) (lf 96218610196615) (lf 96218610196615)) (node (lf 999912930287337614) (lf 1004393987374891044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946257) (lf 765703200144965670) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 81000834017446539126980612) (lf 878307490923020316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 1004413779524010034) (lf 5839052823) (lf 5839052823)) (node (lf 2072701) (lf 127556905664586) (lf 2072701) (lf 2072701))) (node (node (lf 117108525703317) (lf 878307492936286266) (lf 117108525703317) (lf 117108525703317)) (node (lf 864792845495894168) (lf 963875879145439276) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 876645) (lf 8707529812508821061644) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 990899676335702084) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 8855139796094808195088) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 963883575726948428) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 108861583835156) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195205))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 864774696439644184) (lf 101716168335525) (lf 101716168335525)) (node (lf 63227757764691) (lf 1004396186532397094) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 11408998442) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 864783498371137576) (lf 9731956875) (lf 9731956875)) (node (lf 12349489316) (lf 9298113862040845713436) (lf 12349489316) (lf 12349489316)) (node (lf 8120868889) (lf 122608834625596) (lf 8120868889) (lf 8120868889)) (node (lf 1153060609606910172) (lf 97861904072754) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429659287) (lf 1080971125838446656) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026797) (lf 1080981565829988396) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 9395896332) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 1062977063193772136) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 819734305072136208) (lf 1269911) (lf 1269911)) (node (lf 15570878660) (lf 8855392031758801862734) (lf 15570878660) (lf 15570878660)) (node (lf 16040960235) (lf 7748515297854340235284) (lf 16040960235) (lf 16040960235)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 878287699444989976) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 927825094175735832) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241820755) (lf 122606955495466) (lf 6241820755) (lf 6241820755)) (node (lf 13724918087124272316500) (lf 129754318340146) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10805715085) (lf 117660831105068) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 837761897721184296) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 122608834707526) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 882806689819557944) (lf 2056439) (lf 2056439))) (node (node (lf 828750302635278484) (lf 1080977171206242382) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564859) (lf 864791192066850870) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 7748515293456293724172) (lf 7852564517) (lf 7852564517)) (lf 3260715)) (node (node (lf 270361) (lf 927820696129224720) (lf 270361) (lf 270361)) (node (lf 44535388921925) (lf 1004392886252634124) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 101166076067876) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)))) (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 7895963151853741735960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 860288693830090772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 8560172045895129923620) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 1080971123154092056) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 963856087935975452) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510330671253) (lf 14966997074) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615707) (lf 111063828348996) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046451145187346) (lf 864791194952532022) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524816023577) (lf 837769590141796396) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053717661) (lf 115461539659858) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056833) (lf 7785283644) (lf 1056833) (lf 1056833))) (node (node (lf 51131384569877) (lf 684626311150501904) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663171) (lf 927847081589702720) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 6567806583544469602324) (lf 16040911015) (lf 16040911015)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 7895990173451506008088) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465229) (lf 1004400584444756004) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323242064) (lf 107763280150566) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 702640716170477700) (lf 954870333855924252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 7822284264148849655836) (lf 12282388627) (lf 12282388627)) (node (lf 999917328870719638) (lf 122607492825138) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366109) (lf 14764703824) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537312389) (lf 981886984287633466) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 116553870311468) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 7453223273088327909388) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 945863681672626244) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489084556) (lf 8855193839290336739344) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504384708614) (lf 981901273039798348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 120956211920916) (lf 16175145191) (lf 16175145191)) (lf 3342661))) (node (node (node (lf 11074183301) (lf 756694357259911184) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 8855301930079440338968) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438002440724053245970) (lf 1004403883113906214) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 127554758180906) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 1134999476013858856) (lf 11745222795) (lf 11745222795)) (node (lf 12349374612) (lf 864783491727196200) (lf 12349374612) (lf 12349374612)) (node (lf 51133398278219) (lf 129757338239036) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105000063196) (lf 945853783786258482) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14429642887) (lf 1135014321366990912) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 131949449314348) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990819) (lf 9396191244) (lf 1990819) (lf 1990819)) (lf 3490079)) (node (node (lf 1237135) (lf 7600923328666862616592) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 1080977168320561230) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 882786898610257940) (lf 16040943819) (lf 16040943819)) (lf 3162451))) (node (node (node (lf 1384583) (lf 783715955561054232) (lf 1384583) (lf 1384583)) (node (lf 8633913991695749628042) (lf 954846691940007960) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 12819251250) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 111063023042616) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 13087211564) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 927833887450169384) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241869901) (lf 1062958376529264710) (lf 6241869901) (lf 6241869901)) (node (lf 2023663) (lf 990893079265935416) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 954863184614424630) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241445) (lf 891789697402585100) (lf 15638241445) (lf 15638241445)) (lf 3457325)) (node (node (lf 10805813401) (lf 8855401004873196158992) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688581) (lf 1004400582834143244) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824881924623630434348) (lf 111061680865316) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369314469) (lf 819738698689380376) (lf 15369314469) (lf 15369314469)) (node (lf 44535523139655) (lf 891817739512496148) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 891802893958037540) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 756694358065217564) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 1134992876326191132) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112082825364) (lf 15571083368) (lf 117112082825364) (lf 117112082825364)) (node (lf 16980599019) (lf 129755526299716) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657363) (lf 927848737836482614) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526455) (lf 864793387331960876) (lf 12953526455) (lf 12953526455)) (node (lf 138553297944732) (lf 127556167565416) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162371) (lf 7453376426261984362564) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 7822104113566684741648) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953868503918561476612) (lf 8855365002464456196160) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266164902) (lf 7748398204264028389396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 7600878297068635340824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465169) (lf 1004411579561197604) (lf 5436465169) (lf 5436465169)) (node (lf 141303419347177) (lf 127554489745446) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85771370446980) (lf 89620667629596) (lf 85771370446980) (lf 85771370446980)) (node (lf 102816619585683) (lf 954848888547278876) (lf 102816619585683) (lf 102816619585683)) (node (lf 712789) (lf 1004411580903374904) (lf 712789) (lf 712789)) (node (lf 114852675792889672658419804) (lf 127557442535506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7822122132367603810436) (lf 107215269232704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102816351084699) (lf 8053686316) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 93467883945996) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 1044942873474957380) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 79169937834000) (lf 270351) (lf 270351)) (node (lf 15503909063) (lf 981902372551442508) (lf 15503909063) (lf 15503909063)) (node (lf 16175145129) (lf 7231925398996240449556) (lf 16175145129) (lf 16175145129)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 4765048839) (lf 4765048839)) (node (lf 15637749925) (lf 954846689524023320) (lf 15637749925) (lf 15637749925)) (node (lf 118211795902611) (lf 1004418176765280294) (lf 118211795902611) (lf 118211795902611)) (node (lf 1126035163082014898) (lf 1062942977796210730) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13892968591) (lf 105564055535660) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258023) (lf 92367030157352) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765561280206010400794) (lf 945863679390810175) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1007727) (lf 909828284765143096) (lf 1007727) (lf 1007727))) (node (node (lf 3825410069) (lf 119859854393420) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311901) (lf 954858786567913518) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 8707691942095406694412) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 1826959) (lf 954842291477512208) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 963886876543598676) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 8707773011286746021908) (lf 15772246187) (lf 15772246187)) (lf 3342675))) (node (node (node (lf 1253521) (lf 837759151089598488) (lf 1253521) (lf 1253521)) (node (lf 33538124898317) (lf 9298122867041077215256) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852499029) (lf 1564732) (lf 7852499029) (lf 7852499029)) (node (lf 16577880247) (lf 129754720993336) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 819750800632234030) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 92367030419496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 1004418179181199434) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958079) (lf 891820483057057852) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 981902379597906006) (lf 14698127515) (lf 14698127515)) (node (lf 106115624272032) (lf 864793388137316410) (lf 106115624272032) (lf 106115624272032)) (node (lf 1062977070777794724) (lf 7748542315054057996300) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3162419)) (node (node (lf 12953329809) (lf 702645107706527768) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688525) (lf 945860934504169484) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091621) (lf 127554355527716) (lf 139104396091621) (lf 139104396091621)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 30239321546759) (lf 927825091356885016) (lf 30239321546759) (lf 30239321546759)) (node (lf 12322920481182758551566) (lf 1004423673115541524) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 945846089486581796) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 819744752848519196) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 819740902141902876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151175) (lf 1826932) (lf 5839151175) (lf 5839151175)) (node (lf 16846315707) (lf 127556637229126) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108525670547) (lf 107214598504502) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719513) (lf 102262634922028) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827023) (lf 6567707499954620760076) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 909834882237677636) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230797) (lf 6862891436130552741904) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369674949) (lf 963875881427320896) (lf 15369674949) (lf 15369674949)) (node (lf 66527500754985) (lf 97866467393556) (lf 66527500754985) (lf 66527500754985)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 7084387477402337886232) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843418129) (lf 1044940127917113380) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541484) (lf 91264834306086) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301739535) (lf 92369915838504) (lf 5301739535) (lf 5301739535)) (node (lf 12416606357) (lf 85769960652828) (lf 12416606357) (lf 12416606357)) (node (lf 712729) (lf 1062972119954849848) (lf 712729) (lf 712729)) (node (lf 114852565098911132447113276) (lf 14764900444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5838921751) (lf 963875884313002048) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 963886874261880876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 101164465455116) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 1062960569982255178) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 1134986279256424464) (lf 1319063) (lf 1319063)) (node (lf 15637995717) (lf 1135026961187029068) (lf 15637995717) (lf 15637995717)) (node (lf 7315742763) (lf 8707664924895688933396) (lf 7315742763) (lf 7315742763)) (lf 3375437))) (node (node (node (lf 1630343) (lf 1080953530431176720) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 83570937397272) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 12819185706) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 111062620389426) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389081661512728588) (lf 113260637044780) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730988573316399126) (lf 819747496258879528) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439131) (lf 1062972120760156228) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 7453367412465659838520) (lf 2105591) (lf 2105591))) (node (node (lf 12416393367) (lf 138551552344140) (lf 12416393367) (lf 12416393367)) (node (lf 516155) (lf 864791189114060854) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 990868890009960460) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 4362346525) (lf 1134986279256686608) (lf 4362346525) (lf 4362346525)) (node (lf 981897982089117834) (lf 1080981566367072342) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722712141) (lf 747687702123823140) (lf 62129722712141) (lf 62129722712141)) (lf 3391835))) (node (node (node (lf 1006739467) (lf 89620398833688) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723173) (lf 1134990677303558168) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852433429) (lf 13289119814) (lf 7852433429) (lf 7852433429)) (node (lf 1112522164304265398) (lf 13556596796) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12013723795) (lf 927837191689322542) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 954855488033030184) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 122609640030288) (lf 6241820701) (lf 6241820701)) (node (lf 8658067569) (lf 108857020432444) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 117660831383638) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 9298023806540972556346) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 990868890010124300) (lf 7047274567) (lf 7047274567)) (lf 3326259)) (node (node (lf 352291) (lf 7822122132363240767512) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 122604942688268) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554573168874) (lf 828752495416639524) (lf 138554573168874) (lf 138554573168874)) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 7084306412609045069848) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 14966489108) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 7305793448880598712356) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 963877532842246168) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 85767007600668) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785989) (lf 1564752) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131065) (lf 15838576700) (lf 8121131065) (lf 8121131065))) (node (node (lf 7748434236364146507923) (lf 107214061633582) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1134999473396580392) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766869) (lf 1062964973599031378) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034753) (lf 115454224498748) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537051025421) (lf 131952335061104) (lf 33537051025421) (lf 33537051025421)) (node (lf 680003) (lf 9298113878533520130106) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 91269397528596) (lf 15638257863) (lf 15638257863)) (lf 3326265))) (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 1134990677302935576) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998050958) (lf 1004396186398179364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695761) (lf 97867675353126) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 81000834017453136196747268) (lf 107212853313564) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11289920813158002606098) (lf 837755300651417628) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211661586583) (lf 122607492530226) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084829) (lf 129755928952906) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10268876933) (lf 102265520750650) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 105561169854508) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 90169349013516) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 1062957271447371844) (lf 3326221) (lf 3326221))) (node (node (lf 720662262378037388) (lf 9297861653864642740240) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834057990151) (lf 1080977167783411788) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757368004648) (lf 111060607123476) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 11342766245) (lf 7600923333064909127704) (lf 11342766245) (lf 11342766245)) (node (lf 63228026216531) (lf 12819152934) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 107763548586026) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 1080956280485314600) (lf 9731956871) (lf 9731956871)) (node (lf 12349489300) (lf 981870488727535644) (lf 12349489300) (lf 12349489300)) (node (lf 991257) (lf 122609103093820) (lf 991257) (lf 991257)) (node (lf 140754468946156) (lf 882803388868755506) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12282159251) (lf 105564055994432) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 117655797940268) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 120955675049996) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 1269903) (lf 7084387473004291375120) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 954876378753957966) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 8117450179329202356244) (lf 16846266603) (lf 16846266603)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 878294296514854936) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 7896161310237346398232) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5704933445) (lf 1004418177033715754) (lf 5704933445) (lf 5704933445)) (node (lf 13724936101522781798484) (lf 12348522552) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 87970662170764) (lf 119857706909740) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802102669479) (lf 864783492532666408) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 945864786217418822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 909828285167910968) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 1080977173353726030) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 9298023804341949300790) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 8117450174931155845132) (lf 6778560549) (lf 6778560549)) (lf 3326251)) (node (node (lf 4362346513) (lf 9298086833846011674640) (lf 4362346513) (lf 4362346513)) (node (lf 51132727140427) (lf 1004393985764278284) (lf 51132727140427) (lf 51132727140427)) (node (lf 110016824881924623630630988) (lf 11006345252) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3375457)))) (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 10773348921001831055364) (lf 8855193843688383250456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344237589254090412032012) (lf 1004403881905946644) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194347) (lf 882795694703280164) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 89620399194136) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 981870486713892892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960574963908) (lf 14765514844) (lf 120960574963908) (lf 120960574963908)) (node (lf 8389615675) (lf 13153992772) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981044251920580612) (lf 878307492667850806) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279021593) (lf 864791188308672556) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553297944788) (lf 122609640308818) (lf 138553297944788) (lf 138553297944788)) (node (lf 17249050865) (lf 115456506216508) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 6715299469142098378768) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 1080969471202000960) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 7231889370199221420052) (lf 16577781959) (lf 16577781959)) (lf 3522875))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 783709906099617816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434573) (lf 882810541331480612) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323209296) (lf 11140726822) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 702640716170477700) (lf 963877533110681628) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308953267) (lf 864776898415689756) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951382) (lf 105015708975160) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 15570108496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108525670533) (lf 1080966176089964602) (lf 117108525670533) (lf 117108525670533)) (node (lf 67623924949035) (lf 117653516156972) (lf 67623924949035) (lf 67623924949035)) (node (lf 876579) (lf 738667310071709708) (lf 876579) (lf 876579)) (node (lf 3391763) (lf 8707854102468317904964) (lf 3391763) (lf 3391763))) (node (node (lf 990878240020267148) (lf 756683910288834576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430101703) (lf 1080980466318344268) (lf 14430101703) (lf 14430101703)) (node (lf 132506789404841) (lf 127553281785876) (lf 132506789404841) (lf 132506789404841)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 89619861700624) (lf 13221666949) (lf 13221666949)) (node (lf 15637749927) (lf 864774699392434200) (lf 15637749927) (lf 15637749927)) (node (lf 102158438020455122562727954) (lf 1004410480183771174) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 129753781469226) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 95668450738220) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 92364077367336) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 14966227004) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754468831452) (lf 990889780731052082) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 14429905047) (lf 113262784528460) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 1135039055815114796) (lf 68723570860061) (lf 68723570860061)) (node (lf 1597603) (lf 7231952416195958210572) (lf 1597603) (lf 1597603)) (lf 3522847)) (node (node (lf 1564823) (lf 864770301345923088) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 9298239990318203011150) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 8560181044298291658772) (lf 16040943787) (lf 16040943787)) (lf 3195219))) (node (node (node (lf 1187973) (lf 878297595049787416) (lf 1187973) (lf 1187973)) (node (lf 33538124898341) (lf 9298113859841822457880) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 14966734898) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 12348686392) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 138549404860460) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418967) (lf 954855485617045544) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369947) (lf 1062972120894373958) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 1062950674377605176) (lf 2023647) (lf 2023647))) (node (node (lf 10537361555) (lf 963886881576763476) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 981884782378696758) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 7748524300655548481548) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 10805813393) (lf 963849493148254224) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710789) (lf 860288693293219852) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 11006509092) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 1026913085091496068) (lf 837753097467297816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 61028197556295) (lf 1004411578487455764) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 7748542328248197529636) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 89620667007004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 783712102170083356) (lf 131403384971407) (lf 131403384971407)) (node (lf 990909030104334484) (lf 15839256684) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599003) (lf 13154287684) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876947) (lf 1080963977066709046) (lf 10268876947) (lf 10268876947)) (node (lf 12416639145) (lf 102259682132012) (lf 12416639145) (lf 12416639145)) (node (lf 138553297895580) (lf 129757338304620) (lf 138553297895580) (lf 138553297895580)) (node (lf 3187075) (lf 7748524331441874059332) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 7895891089861657165840) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512599404548) (lf 927847084408291392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 8117333085738890510356) (lf 1908841) (lf 1908841)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 7822239225953552613400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434513) (lf 1004413778584485924) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 129753513033766) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85771571798148) (lf 107212853674012) (lf 85771571798148) (lf 85771571798148)) (node (lf 133603213598867) (lf 963856087936237596) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120885333) (lf 945860937456959544) (lf 8120885333) (lf 8120885333)) (node (lf 114852675792889672658419772) (lf 14093811794) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237015) (lf 927847087293972544) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 138546787221548) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 7305676342096147333132) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 8707773038774536716358) (lf 3293461) (lf 3293461))) (node (node (lf 221199) (lf 927820693310373904) (lf 221199) (lf 221199)) (node (lf 14430036103) (lf 1080981565829988428) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461608) (lf 7453286327881157722132) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342663))) (node (node (node (lf 1171591) (lf 878307490117713936) (lf 1171591) (lf 1171591)) (node (lf 15637881001) (lf 963853888912982040) (lf 15637881001) (lf 15637881001)) (node (lf 133605361361107) (lf 1004423674323501094) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867123) (lf 101167015591986) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 107215269134380) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 1134999473395957800) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191374874) (lf 1004418178778546244) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 974959) (lf 101160438956088) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598996) (lf 131954482479180) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570745373) (lf 9298113871936450363438) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 891789696731414540) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 8191210140627507527822) (lf 963849490866470928) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509461643) (lf 981901275053113428) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224444023324234301610) (lf 8707854076080038838292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211609))) (node (node (node (lf 1384593) (lf 878304192119652376) (lf 1384593) (lf 1384593)) (node (lf 59927477723179) (lf 981868289704280088) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241820693) (lf 1826876) (lf 6241820693) (lf 6241820693)) (node (lf 16577781975) (lf 12348981304) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 837765199141748782) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 8855364989270316662824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1004423676739420234) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 107757508788284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 1080981569252753494) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922744) (lf 7822284280641524072506) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 8117477196528920117260) (lf 1892455) (lf 1892455)) (lf 3227955)) (node (node (lf 864779649611399312) (lf 6715317487938654404632) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 59928551710733) (lf 1004418175020449804) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 129753378816036) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 954846689523761176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920481182758518798) (lf 1062954525352886292) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040714415) (lf 1044925281288912932) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217707533) (lf 878301993364799516) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 7084387479601361141788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667603) (lf 122607492366386) (lf 7986667603) (lf 7986667603)) (node (lf 16846250203) (lf 129755660517446) (lf 16846250203) (lf 16846250203))) (node (node (lf 14295408787) (lf 1135007172595253302) (lf 14295408787) (lf 14295408787)) (node (lf 12953526441) (lf 1135009369000722476) (lf 12953526441) (lf 12953526441)) (node (lf 761937) (lf 7231790286609372577804) (lf 761937) (lf 761937)) (node (lf 3293443) (lf 7748542345840383574084) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 7084252365015470014480) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295801989) (lf 1080969471739166784) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642281) (lf 101165002326036) (lf 66528037642281) (lf 66528037642281)) (lf 3522881))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 57728185999399) (lf 837753098675372056) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965201) (lf 1062954526426628132) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541480) (lf 1044926379994873894) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723147) (lf 819747502097350696) (lf 5301723147) (lf 5301723147)) (node (lf 12013838485) (lf 1134992876326453276) (lf 12013838485) (lf 12013838485)) (node (lf 8120885273) (lf 105015709433912) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792886373586534460) (lf 129757942218856) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893331) (lf 963877535526600768) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 1080980466318344236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 9395732492) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 8707809069770579001418) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 783705505100316688) (lf 1319055) (lf 1319055)) (node (lf 1630405) (lf 131949449314380) (lf 1630405) (lf 1630405)) (node (lf 7449960523) (lf 1062930883168141332) (lf 7449960523) (lf 7449960523)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 89619862323216) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 1134990677303197720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206032956583854226) (lf 14966669354) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582389332) (lf 11946033202) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1225023081257508878) (lf 113262784528428) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 101717107957927) (lf 7822239234749645635624) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 107764958265412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 882806687403638840) (lf 2105583) (lf 2105583))) (node (node (lf 10805780629) (lf 963883583041880142) (lf 10805780629) (lf 10805780629)) (node (lf 516151) (lf 7600923349557583544374) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 7305793435686459179020) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 270365) (lf 7822347307946563190800) (lf 270365) (lf 270365)) (node (lf 1053955576127045770) (lf 1135024762164019286) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930637) (lf 93469494558756) (lf 68727060930637) (lf 68727060930637)) (lf 3473755))) (node (node (node (lf 2885787659) (lf 107212584878104) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 756690502258327580) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045637) (lf 14966898758) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147449) (lf 655420) (lf 8121147449) (lf 8121147449))) (node (node (lf 14161207443) (lf 954858789453594670) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 8855401018067335692328) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369933) (lf 122610311200848) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 945864778902454332) (lf 1056893) (lf 1056893))) (node (node (lf 14698373275) (lf 1135024766928781398) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 1080966172667117626) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 1062926485121794060) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 417827) (lf 702645112806801432) (lf 417827) (lf 417827)) (node (lf 59929625501773) (lf 1004392886789505044) (lf 59929625501773) (lf 59929625501773)) (node (lf 138554371817700) (lf 882795691481989156) (lf 138554371817700) (lf 138554371817700)) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 756688305382555672) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 860285395295158292) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 7453367401470543560740) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 981891931351760920) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 927827290380140572) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785941) (lf 1826896) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121032761) (lf 950332) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 95662612267052) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733455517) (lf 1062972121699680338) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056881) (lf 120952453726268) (lf 1056881) (lf 1056881))) (node (node (lf 33537050976269) (lf 131954482544752) (lf 33537050976269) (lf 33537050976269)) (node (lf 1614019) (lf 9298140900131284402234) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 8560036929110215540756) (lf 15638257831) (lf 15638257831)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 783709903146827800) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998018190) (lf 12819136548) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242088) (lf 101166210285606) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 927831143905607708) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920815357025861650) (lf 9297996768450533867548) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116066455) (lf 1004423675128807474) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084797) (lf 13556940874) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 117108257235077) (lf 927843788759089210) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064487979) (lf 1135012667535654956) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 6789140486433576091660) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 8117513256112264724548) (lf 3457297) (lf 3457297))) (node (node (lf 8117288054694580748428) (lf 756683907336044560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504854511682) (lf 113257751363660) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044840) (lf 9932767252) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 734170311808974864) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 7822284261949826400280) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033618214931) (lf 14966636582) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 11409162282) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 92367030124579) (lf 11745239183) (lf 11745239183)) (node (lf 101167016476820) (lf 9298140883638609985564) (lf 101167016476820) (lf 101167016476820)) (node (lf 1549304248285167640) (lf 122609640030268) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 140754468946140) (lf 891810588123512882) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429642899) (lf 107215269593152) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 1135024762163740716) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 127552744914956) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 1564827) (lf 9297996761853464100880) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 8855401038958056620110) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 8560172037099036901396) (lf 15906726091) (lf 15906726091)) (lf 3539279))) (node (node (node (lf 1187975) (lf 89620398571544) (lf 1187975) (lf 1187975)) (node (lf 1053937981793255562) (lf 8043735262827291246616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852433491) (lf 1062972119015325738) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250566740) (lf 107764488110136) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1204243) (lf 131952334995500) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 7822284270745919422504) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1004418178912763974) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 8707773031077955321912) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 113262784872526) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 100063611813942) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 8707745985290935238668) (lf 15906709733) (lf 15906709733)) (lf 3375405)) (node (node (lf 270353) (lf 8855391997673941401616) (lf 270353) (lf 270353)) (node (lf 59928820162635) (lf 12818939916) (lf 59928820162635) (lf 59928820162635)) (node (lf 110016824881924623630630956) (lf 107763145932836) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 756688308335345688) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947084) (lf 122605479100436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 7453376408669798318116) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 107212585238552) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 1080949679992438812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990909030104334484) (lf 14967079004) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255135803) (lf 120959433146436) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046450943836164) (lf 100066497495094) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11511308769138242404376) (lf 100060658843692) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 121510666338460) (lf 1062972122370768988) (lf 121510666338460) (lf 121510666338460)) (node (lf 17249050817) (lf 1062970465587003452) (lf 17249050817) (lf 17249050817))) (node (node (lf 85835946946058649289785356) (lf 7084234350616960499728) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 105561169952832) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7453250299084138692628) (lf 16577781927) (lf 16577781927)) (lf 3178813))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 7084369463003828371480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523155985) (lf 1004410480049553444) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577380161132188991568) (lf 115459861659686) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 79174300680324) (lf 1080953531236483100) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 9298023790048298139676) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553853078) (lf 882810542673657912) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329235005) (lf 15838576720) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295474325) (lf 107214866939962) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665754) (lf 119852807847980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 7748371178268217606156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 990899677946413124) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489035404) (lf 837748699420786704) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503843527) (lf 116556286296140) (lf 15503843527) (lf 15503843527)) (node (lf 16175145189) (lf 129752305074196) (lf 16175145189) (lf 16175145189)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 819744752043212816) (lf 13221798021) (lf 13221798021)) (node (lf 12416524453) (lf 9298023787849274884120) (lf 12416524453) (lf 12416524453)) (node (lf 120410953392339) (lf 1004411579695415334) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 11409457194) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 100066497314860) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 954855485616783400) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 1004411581708681284) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056891) (lf 1044932977064804402) (lf 1056891) (lf 1056891))) (node (node (lf 7896026202252887867526) (lf 116561319460940) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738221912093) (lf 138546787581996) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 7453313345080875483148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 1826967) (lf 9298023783451228373008) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 1135020364117508174) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 8117477200926966628372) (lf 16846250187) (lf 16846250187)) (lf 3277139))) (node (node (node (lf 1253509) (lf 819744752580083736) (lf 1253509) (lf 1253509)) (node (lf 24741897609229) (lf 8855401009271242670104) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 12819300408) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 115461069619256) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 138546787147820) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 963862685006004264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 122608835002438) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 101162855039032) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 1080980471888609364) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 9298140897932261146678) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676901) (lf 8707754992490189996044) (lf 15906676901) (lf 15906676901)) (lf 3457327)) (node (node (lf 12953329821) (lf 1080943083460100112) (lf 12953329821) (lf 12953329821)) (node (lf 42336231399437) (lf 1004411577950584844) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623227781164) (lf 115459727441956) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 864774695634173976) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 1004413777510744084) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 990882084149657636) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 107212853051420) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 7084369465202851627036) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960574849172) (lf 15839518828) (lf 120960574849172) (lf 120960574849172)) (node (lf 16980598971) (lf 13288210502) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108257235091) (lf 1080971125167358006) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 954865381221548076) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 6272559594774731063308) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 8707755023276515573828) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 684626316250775568) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 954868682172563520) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642343) (lf 8560054943508725055508) (lf 66528037642343) (lf 66528037642343)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 8855256894083166552088) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 1004418176631062564) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731837160) (lf 11141021734) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 981870486714155036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839167513) (lf 1044940129259290680) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672658288700) (lf 127558113624156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 927848738507571264) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109979) (lf 1080977167783411756) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 765688907835981836) (lf 1876163) (lf 1876163)) (node (lf 3326229) (lf 945866977925791818) (lf 3326229) (lf 3326229))) (node (node (lf 10551816850932691550222) (lf 1080943082922672144) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127008023109831) (lf 117655797940300) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 801722102901522452) (lf 1925227) (lf 1925227)) (lf 3162443))) (node (node (node (lf 1237127) (lf 927831143100301328) (lf 1237127) (lf 1237127)) (node (lf 1044936279962468516) (lf 981868287690899480) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120410819158163) (lf 1062972118746890278) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306159701) (lf 11945869362) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1187857) (lf 10939367468) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 783718702192640040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191309338) (lf 1004423676336767044) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14093889000144529899582) (lf 1044936275599523896) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10268893333) (lf 13087211596) (lf 10268893333) (lf 10268893333)) (node (lf 11658900734477227884572) (lf 963865985822670894) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047258181) (lf 909804095509331980) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 2214830105) (lf 1080943082922934288) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 1080980466855444564) (lf 129207314768011) (lf 129207314768011)) (node (lf 1941613) (lf 8707908119275567382548) (lf 1941613) (lf 1941613)) (lf 3293529))) (node (node (node (lf 1384601) (lf 864780748853870616) (lf 1384601) (lf 1384601)) (node (lf 59926403964941) (lf 9298140881439586730008) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852433477) (lf 13154902084) (lf 7852433477) (lf 7852433477)) (node (lf 16577781943) (lf 13153894460) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 927833890268758056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 1062972121162809418) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 945863679390810172) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 1080981571400237142) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 8043645209526441345082) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449944167) (lf 8707773006888699510796) (lf 7449944167) (lf 7449944167)) (lf 3277107)) (node (node (lf 303139) (lf 7084252369413516525592) (lf 303139) (lf 303139)) (node (lf 51132727140421) (lf 1062972117002059788) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135039063399416036) (lf 11006804004) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260771)))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 963853888912719896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 1062972117538930708) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 1062939679798427684) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42334217805837) (lf 837759151358033948) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 837755297698627612) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151127) (lf 1004410480989077554) (lf 5839151127) (lf 5839151127)) (node (lf 16846250171) (lf 13556645962) (lf 16846250171) (lf 16846250171))) (node (node (lf 86321931657349) (lf 1135014320695902262) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 105558217064492) (lf 12953526425) (lf 12953526425)) (node (lf 1585337443753263136) (lf 7453151215494289850380) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3326211) (lf 8117477227315245695044) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 702640711807500304) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369543813) (lf 1135012667536113728) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860044900) (lf 9932603412) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 57728185999397) (lf 7822257240352062128152) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396716465226540220432) (lf 1062972118612672548) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140753663525096) (lf 891803991053746214) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5301723143) (lf 878301994170105896) (lf 5301723143) (lf 5301723143)) (node (lf 12416491669) (lf 8855364982673246896156) (lf 12416491669) (lf 12416491669)) (node (lf 991317) (lf 122607895478328) (lf 991317) (lf 991317)) (node (lf 139105067180253) (lf 15570206824) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893319) (lf 981891934036115520) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998013082) (lf 116556286296108) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 107761535320076) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 8707854105766852788298) (lf 3473693) (lf 3473693))) (node (node (lf 1564833) (lf 7600842263873569800208) (lf 1564833) (lf 1564833)) (node (lf 1908935) (lf 138546787582028) (lf 1908935) (lf 1908935)) (node (lf 8255266891) (lf 7453367392674450538516) (lf 8255266891) (lf 8255266891)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 107212048367632) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 7896134288639582126104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 1004400584847409194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 120958225186866) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1225023081257508876) (lf 116559171977260) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 101717107957911) (lf 819747499211669544) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 122608700784708) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 7748515317645549535288) (lf 2105567) (lf 2105567))) (node (node (lf 12416393365) (lf 981897979403911246) (lf 12416393365) (lf 12416393365)) (node (lf 516143) (lf 7822284278442500816950) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 7453367388276404027404) (lf 7315693605) (lf 7315693605)) (lf 3424553)) (node (node (lf 2214797329) (lf 7896134284241535614992) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 1135026961187274842) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930605) (lf 765702101975515172) (lf 68727060930605) (lf 68727060930605)) (lf 3490139))) (node (node (node (lf 5033271307) (lf 927848735823216664) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723149) (lf 756690504405811228) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995510293) (lf 13557555274) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 14093533244) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013756563) (lf 981880387217866798) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 963862687287787560) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241755165) (lf 129757338239056) (lf 6241755165) (lf 6241755165)) (node (lf 8658067521) (lf 108859436351548) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 1080983768276009050) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 102262635069498) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 8707809035685718540300) (lf 6912794663) (lf 6912794663)) (lf 3473719)) (node (node (lf 1351843) (lf 9297861658262689251352) (lf 1351843) (lf 1351843)) (node (lf 51132727140365) (lf 1004393986301149204) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554573168868) (lf 909817289648865316) (lf 138554573168868) (lf 138554573168868)) (lf 3211625))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (node (lf 10773348923201055662114) (lf 7822176175558769311768) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 59929625468941) (lf 1004400583371014164) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 7748515306650433257508) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 1080953530968047640) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 954848888547016732) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 117112149942421) (lf 14094426194) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 108864805060676) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 837769597188259894) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023593) (lf 95665565057068) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 115456506216511) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 127550328799292) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 138551552344184) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630403) (lf 1135009369001230394) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 93468420816916) (lf 16040911047) (lf 16040911047)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3342709) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 7822203197156533583896) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092016033906830) (lf 14966620196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992464) (lf 11140562982) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86321394720901) (lf 927848736091652124) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550856883) (lf 864776895462899740) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951430) (lf 1062972119552196658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926889558109) (lf 14093533264) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14295441557) (lf 963877535123947578) (lf 14295441557) (lf 14295441557)) (node (lf 67624059232307) (lf 113254932774956) (lf 67624059232307) (lf 67624059232307)) (node (lf 942183) (lf 7305649320498383061004) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 8707809066472044118084) (lf 3490065) (lf 3490065))) (node (node (lf 990879889489084564) (lf 7600815242275805528080) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736546106338197510) (lf 963886874261880908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860028456) (lf 115458653700116) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 878285499884830736) (lf 13221601413) (lf 13221601413)) (node (lf 12416524455) (lf 7896071238244798824472) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020456222141603906) (lf 1004400584578973734) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 120957688315946) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 92367030345768) (lf 13892722831) (lf 13892722831)) (node (lf 11946721428) (lf 819747494782402600) (lf 11946721428) (lf 11946721428)) (node (lf 1794139) (lf 122610311200828) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910172) (lf 909824986633027634) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282159239) (lf 1135012670153392192) (lf 12282159239) (lf 12282159239)) (node (lf 33539064438813) (lf 119854821228588) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990851) (lf 129751768203276) (lf 1990851) (lf 1990851)) (lf 3473695)) (node (node (lf 1826971) (lf 864770298393133072) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 963883578008715342) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 8707745989688981749780) (lf 15906726059) (lf 15906726059)) (lf 3211601))) (node (node (node (lf 1253511) (lf 107212584615960) (lf 1253511) (lf 1253511)) (node (lf 1053944578863022218) (lf 8855392002071987912728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5704933397) (lf 122606955954218) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 10939727916) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 864783495485456424) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 1004423676470984774) (lf 6241869909) (lf 6241869909)) (node (lf 2056383) (lf 945857082321141816) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 1135020366734786638) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 927841586850152502) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 7453376395475658784780) (lf 15638241477) (lf 15638241477)) (lf 3391789)) (node (node (lf 532513) (lf 954842293893496848) (lf 532513) (lf 532513)) (node (lf 44535388921869) (lf 14966423564) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016382146554406048989228) (lf 108862657576996) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (node (lf 11342749829) (lf 783709901133545496) (lf 11342749829) (lf 11342749829)) (node (lf 1695823) (lf 1004410478975811604) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 7748524313849688014884) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 1135014318682636312) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 85769960390684) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960574963860) (lf 15570821224) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980599027) (lf 127556503011396) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046451145187332) (lf 927841589735833654) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11511308765289750265880) (lf 100063611633708) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1135028616763703452) (lf 122610311397468) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17248952513) (lf 127551134302268) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127537679366701088780) (lf 684626313297985552) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940565911115702338) (lf 1135012667535753280) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15503777959) (lf 765693305882492948) (lf 15503777959) (lf 15503777959)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 819738700165857304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965263) (lf 891817740586237988) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 120957419880486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85771571798154) (lf 1080971123422527516) (lf 85771571798154) (lf 85771571798154)) (node (lf 16308986035) (lf 927827290380402716) (lf 16308986035) (lf 16308986035)) (node (lf 9076798001593970114710) (lf 1004410481391730744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 950352) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14295408773) (lf 105564055633984) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124558541550600218) (lf 131948912148524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 8707908145663846449220) (lf 3195157) (lf 3195157))) (node (node (lf 270363) (lf 864770297587662864) (lf 270363) (lf 270363)) (node (lf 13893165191) (lf 1135023662652096588) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388457) (lf 9933062164) (lf 132506789388457) (lf 132506789388457)) (lf 3260743))) (node (node (node (lf 1105927) (lf 837759150552727568) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 927825091357147160) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605092925651) (lf 1004413778718703654) (lf 133605092925651) (lf 133605092925651)) (node (lf 16309182643) (lf 7453367404769078444074) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 102265520603180) (lf 13892706439) (lf 13892706439)) (node (lf 30239992635415) (lf 963862685005742120) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 1004413780731969604) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056879) (lf 97864320155698) (lf 1056879) (lf 1056879))) (node (node (lf 1253401) (lf 117660831105100) (lf 1253401) (lf 1253401)) (node (lf 68723839311917) (lf 927837185985052718) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 828739302619283468) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 1564815) (lf 927820693310636048) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 8043744303011894837332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 8560199058696801173524) (lf 16846250155) (lf 16846250155)) (lf 3293523))) (node (node (node (lf 1384581) (lf 878301993096364056) (lf 1384581) (lf 1384581)) (node (lf 59926403964965) (lf 963853891194765336) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241820741) (lf 14966784056) (lf 6241820741) (lf 6241820741)) (node (lf 16577880279) (lf 127555697705016) (lf 16577880279) (lf 16577880279))) (node (node (lf 82814444134824463330082835) (lf 138551552344108) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925158) (lf 1080956277062467624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 122609103142986) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 945857084602859576) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 116561319755860) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 1080963974181027894) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15369543845) (lf 909804095912099852) (lf 15369543845) (lf 15369543845)) (lf 3522863)) (node (node (lf 12953329817) (lf 9298239956233342550032) (lf 12953329817) (lf 12953329817)) (node (lf 59929625469003) (lf 122604942393356) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091627) (lf 120957285662756) (lf 139104396091627) (lf 139104396091627)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 83567984345112) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920481182758551622) (lf 1004418175557320724) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911055) (lf 1062939679261327396) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 783715955829489692) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 819740899189112860) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 1564788) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 120959567364166) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312403) (lf 100066497855542) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719529) (lf 1080966172666970156) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 81373255860236) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 891820486144081988) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230805) (lf 702640709660016656) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 9298113881832055013440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129454243881) (lf 8707628896098669903892) (lf 62129454243881) (lf 62129454243881)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 819738703118647320) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436448785) (lf 1004423674189283364) (lf 5436448785) (lf 5436448785)) (node (lf 132507124990184) (lf 828753594928267302) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 3154255887) (lf 3154255887)) (node (lf 12416606373) (lf 1080949679992700956) (lf 12416606373) (lf 12416606373)) (node (lf 991319) (lf 1062954527768805432) (lf 991319) (lf 991319)) (node (lf 114852675792889672121417788) (lf 129757136912476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 954870336271843392) (lf 5838675991) (lf 5838675991)) (node (lf 855786745484361882) (lf 113257751363628) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 7748398199865981878284) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 1044946171204337738) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 79172890624016) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 119854821228620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 8560090972305744085012) (lf 7315742795) (lf 7315742795)) (lf 3195211))) (node (node (node (lf 1368199) (lf 963877532305375248) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1080947480969445400) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 122606687518758) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867109) (lf 107764085456946) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224996691971784716) (lf 13086851116) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 7084369471799921393704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1044942878508122180) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 101162854875192) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462613) (lf 138549404860492) (lf 101715094462613) (lf 101715094462613)) (node (lf 532543) (lf 8043618185729653817398) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 945832893065166860) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 2214830097) (lf 79172890886160) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 981902374564741206) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930667) (lf 91270471270436) (lf 68727060930667) (lf 68727060930667)) (lf 3359067))) (node (node (node (lf 756688309946728580) (lf 878307490654584856) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 33538124849165) (lf 1080947481506611224) (lf 33538124849165) (lf 33538124849165)) (node (lf 5704818709) (lf 14966882372) (lf 5704818709) (lf 5704818709)) (node (lf 16577650871) (lf 13288128572) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 95668450983982) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 7896161319033439420456) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 122609103437898) (lf 8389369941) (lf 8389369941)) (node (lf 8658067577) (lf 909835981346619452) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 117658683899990) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922720) (lf 864793391090106426) (lf 140750441922720) (lf 140750441922720)) (node (lf 7986815079) (lf 945832893065330700) (lf 7986815079) (lf 7986815079)) (lf 3309875)) (node (node (lf 319523) (lf 702645109854011416) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 105012756643852) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957302051044) (lf 801730898994544676) (lf 131957302051044) (lf 131957302051044)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3195253) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1080947480969183256) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978770998051014) (lf 122605479559188) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 93469628776486) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 864780749122306076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 7822257242551085383708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7986667591) (lf 1004411580500721714) (lf 7986667591) (lf 7986667591)) (node (lf 16846119099) (lf 120959835799626) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537345173) (lf 864793393975787578) (lf 10537345173) (lf 10537345173)) (node (lf 12416524441) (lf 954868679756480556) (lf 12416524441) (lf 12416524441)) (node (lf 843877) (lf 666609716033650700) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8707773037675025088580) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 7600761199080276983824) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 954876376337989708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 107762072190996) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 1333122668064743462) (lf 9297996766251510611992) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1728595) (lf 122606553301028) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 101166478721066) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 837761900606865448) (lf 5301985295) (lf 5301985295)) (node (lf 101167016476820) (lf 927827293198991388) (lf 101167016476820) (lf 101167016476820)) (node (lf 696345) (lf 108856349286460) (lf 696345) (lf 696345)) (node (lf 141304224653533) (lf 15838642284) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282175639) (lf 1080969474624847936) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 1135023662652096556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 111060070252556) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 990907374527807570) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 7084369458605781860368) (lf 1826977) (lf 1826977)) (node (lf 1908933) (lf 7896161339924160348238) (lf 1908933) (lf 1908933)) (node (lf 7181262891) (lf 882786896194338836) (lf 7181262891) (lf 7181262891)) (lf 3408207))) (node (node (node (lf 11208417415) (lf 734172511369134104) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 8855364980474223640600) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 860288695306485802) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681428) (lf 127555295051826) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9731956877) (lf 117658683621420) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 837761894768394280) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1004413780866187334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 8707746009480191049784) (lf 2105535) (lf 2105535))) (node (node (lf 12416458905) (lf 1080977167783411747) (lf 12416458905) (lf 12416458905)) (node (lf 1581247) (lf 8855301946572114755638) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 882782498147827724) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 4362346521) (lf 8855364976076177129488) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 1004384090159480844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722466349) (lf 97867541135396) (lf 62129722466349) (lf 62129722466349)) (lf 3539291))) (node (node (node (lf 5033517067) (lf 954870333587488792) (lf 5033517067) (lf 5033517067)) (node (lf 11068532865973856059404) (lf 756690507358601244) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672045589) (lf 14966931530) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131113) (lf 14764703804) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161240211) (lf 1080959579020197934) (lf 14161240211) (lf 14161240211)) (node (lf 31339772715033) (lf 981877085797302312) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369885) (lf 14966227024) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 945866977925742652) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 119859854639194) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 1135009369000869946) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 8707854071681992327180) (lf 16040927463) (lf 16040927463)) (lf 3506487)) (node (node (lf 1368227) (lf 756688303235072024) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 1004396185324437524) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 90165322678308) (lf 1957999) (lf 1957999)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p26573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x504827477b90561dea844cf7f0545421e83f8660a10b184431a50838cc242061ca907f8f4e209283ec0e716c141ee0f68376a0f307bc1bb50778e66209283ac05b20d608ba839c56b073d41c62f785f10a990a56379829503a541be031858f076d41b610186950d1e0ad2835c0cd019200b21cac37d072941a600d853501653f6621a8fd8a0cf36a473f81851a854196232847908ea3702831c6930a0e1b1222cc38b08b141861b280c51f01417e0fe803f206a14bc059505d83b20d0c0b281908e831e743a0505b8d2a0ce256bc60d0c161532516c363027e0bb2500ca2d15ae280c17e8a0095af0c241818ad6945b0c2c1808307145941662c285b2a0af015c82ac03d00ed40062b7900096c30df401b810b20060e5222cc64f08b128de5b08a36a0a70e2c1c28490954740cc5558aa306822a3a828c5170ce60ec4256504f8a2e3c8c81a867309593ace7498daf08d63aca22cc10108b141364a283431259412e1c485d10a9940ce8198b2306862c62824c53d004608c219dc3610675411e01f805700ed1d8e3c7876296c32d8418282fb15b92d8657382ff16c14116026839e946f28dc50682f91495410e07b845aa083006c0118076a07f163481a503d807a04c481dc01f00ed40e661b8461186940de15a802d04be05dc19e503580ae08c22c6c58d0b121bca151c1fb054540ce1a3834d16ed40c613e8d22a05f0e2c07b8458a05b1a5419d4b7d971a2ae41a18b7c835b1c2c0d643758e1a0dd2815c38b08b140a62b680b2a04f07fc2c2822c9f9f0d7c0f783749eef02dc1ad86070e0a10ec7e7862b0ed73ddc3b55025816e0a3219ec3610679408e1b08695067940860b781a8a03f17440488266853b0d9414e501d86be07b41b8501b9a6234ec1398d46a03315542d150178532405630c86150a99404e24c84c487230df41c84d7f83f201ec12e475f84ea1d7a6b1d013202a358c1f58d7ea02b404c80a83e91ac940561f790139aea35cc2008d5ca02305042554f2b87e20fb4795500f8066402a806c1f900fe0972805c55b072d1d7e202855b0b720df40fc807b006609743af83968f4f1f843d3500981d200d42368f8f200f3e2408547338fc21cca802c30b0cc1400e3d487358f1e1cd2800c04d01653c8e2c78f229fff181c1ae80b705153ff606280e29ff71c341bb436d8df60d5c0f3834f06d93fe630385dd0c510dae37e836a9fef1c1421d851c9feb07c41bb4ff386fa0fdc2ad83929fe3156435585ea9fdf3dd43a6472d8ee21cb27f6c3870a32145c1db4feb80fe096a3b8c82d0ee13fa609384949fcf040422e42d586b60b527f2c56901653f061ab8fc09fc70e1c02e80d1076d3f862b48fdf808a02ca7eec08707b13f6e28b85fd005a05ac0e94fd9887610bc4e74fc386ae1c147e18fcf0f223f5e41e876a9fab14740c78fd18fca1cee41a873a84271a44347854c816707f410940af815e0054059422f83fe08ba7aec08707b53c8e0ff8f5c9e333ab41f58e9c9adf35bc7918fd11e3135be6b783ed07d635ea6b7cf39080a35ba1bcc35f06f13f4e0b384d49fa30fcc1f58d5e9f9f181c10b828c8847146406884229f9b021c1ee4fcb8d2e114c26f4fc98aca17142fb4fc783ce3f047e2c51d0f321fae3f687ea9f870d6c17c8fc183ce0dba7dfc04301e200b20d6c60b0de506ae0d581b703593ea62968fa90bd53ef624080e70219082e2ab820a9f7715f402883a89f73184431c4fb784f208327dac1f50e9a082a7d9c43f09153ec60fa820a9f5f20243a84fad8d52101c2f54fab8e261e7a7d4c807105a1fc27cfc1f500623e7a7d3c1f504d608327d2c5b904ea179a7d1c1e902c13e861c985eb10531e8c404c82910113e6e35586628ebf3e6c3af47198e32208c3314f9f84f608327cec67702960bc23dac7b51f3720b43cf4f998f6a20b43a64f9782b605540e94f958abe00dc24083969f27151c299839e9f2311b4074810c9f1f15841064f8d8cee052c2554f8b821a3e263a9873190221cc27c3c60f0c713e160dd81b9053a1ba41794f838b8e153401482669f03184414e4f7b8d26137a31ec085015117b61c48f7a8493161412482e100be08c22f4c5ed0a4217a231bc6370db618f27bdc5d101220f6a079c69d0671001e00380051ef503c607980f103a5129625286789eff1dc4416881c8847186c2114f7d86ca0a6a365c5190c36109a364c6c90dae1b2a7bdc64305453de628c84228f631f843d84f6d9eda1d7a7bbc83d10251eae41687b48e271c4c3d54f71800e00147b847bb902e1eea7bac82d0ebd1ede3d687b68f0705040e9471f8e3e1e0a727c5b90b6e393a3e6c7190f991ff62d187158e2a1ff27b9c5a30a4e196a7b8c3250c860a923bac7190ee91eb638a87ac9edf19fc6a44f6d905a201a14bc365052d1d6641687589ed715ec2d14f698a3a037606e8f678fd21c9640b87248bfb05140a4802c8bf317f429885f89ecb051c0a1802c827b04f409d802c86ef0d7c1bb4f638d2605c426f4f61816e036a7afc6390aca18ea7aec06304613d6e1ab836c9eb334c413d8e4a9eaf348c6f982751bb53d5625f84bd096229ba7a9ca5909722ed27a8c1bb038606a2104c1f504113d3e36f86d702de0cea7a6ce830c463a027a5c6df0dba3d2602d805f03a53d1e1be847707213d1613e82731a613d0e13982791bb5) (q (ReplayFast.packedGroup 6 0xfb474f510f86a21bf47ad510d89fe1bec28e510b82ca4426345832ea20f171c13150f98c22031487c863a8f07145c3c151058dfa4402881c70f0c7544067ad86b721ff20443c950fd83c6026c41c50fb823a044401650f984963e0287bc6d70db6138426f901f08aa41ac7be50a18e0a42847fb50f5852e0a7430a8266a1e71d5c3d450f18d1a0f1426a50ef9eca0bca876c4ff218943ae34f84e2a18b076c21d80971fee43143f481b30e4a0362874c43b2181439e09f82f0a1cb010c05548399eb6433406c42b38d3205cc159833e8e831d0441c4ff98b623fe269ac27b1a69438e0c9873d01b1438609f82f2a1bf015c11750dd818e10941de863aa1b71bec27d85e121b3428428e50d78b0a08ba86ac17109c13ebe7d785eaa18b076c86250ad83ca02e4302862910321c9c06d4f478d163d1c303825910263f5c3c290ad0515434e0bd869f09c118b61d584250dd212b2313c62d0d9e189a868c1d9219f1c1c7ad50cd8e4e1e62865c517089a3d8a864c0c51ef9431e3848f5aa18b3fdc7e88192a187031485350c18e123f147ad50bf827e058285ec8150c5542ee0b28192a173021c05850b787ee34f285ac1931fa21472859c69309c1206e3cd881aa1631c443cf50af88ea3992856c1b3065d42ae28e90a98fd62062853c6111ef9429630d8f7ca0cb18241464eb3a0ca3aca394c0db0e5218aa39ec7250e79428e34484d2a1431adc40887e4a13f3fdc7b380da8e8f1e9c3a347638ec61d223afce711c7e39943af8d38a13b07b41bc509b83ca10dc04d8f68a117014c02a81d28e371c6c3a350758aca16ca06ec43b01ba3fda82cc1b50fe9413e06c86290e531ca440d503f8c1e109281bc01d00ed40c62af9082a04b1fe429650178aca4162807c60f0c65402e1d584aca01302e406d4ff98c1e18ea7f5cde50abe37d27eac03721053f1e40a86288fdf184414c478b8f161fba7dec203206d3ed62af8fb4852b0d9414a4fa186fa3e827b9c5531ee50a6e0ff829a9f5b07fc8454fa786ca405a7c7c1ff207d3e160ed8fd49f0707fc83a4f6183fe413a7a3c6f91ff13cae1008f82946f15647d64a0186ae3f1a421c3f31e552106202900e835b1a440d6483f84f240c241ec35d204920ee5008a3686d70d5c1b5483583ea4022419c37d201520be2df8fea905b1c3c31c4823837a3e1240bc0351f1d1fb62b08fa6841707d410547e1806e3ef21b7c35706dd0a2e1ae828a84bb07e412e425b83f2096a1e7c381079d1f760f18f60874b0dfc1d243a986fe0ea216bc35b05ad08760fb821c843707dc10d428d86ba0a32143c35d050d0f2e1c083ca85b30d6c16c42d386b60b4a144c35d0511081e0fa8206841b07d410642a583f60a921b4c35706d10e4e1be83928f3b00dc7a3438f86fa0e3a1cbc37d072d11261c18448874f0dfc1d344478706111a395c79d0e551e6e3ce879a8f171e743c547818f3a1e023b7c79d0edd1ca63ce8728836b1fb40da473f8fda1cfa3e1c7ed0f851e3e3f687dc8e4f1fb439340118f1e00423abc78f0ead1c8e3c787228ef31e3c3bc471b8fc21c6a3eac7e10fa91c863f087208f9f1f843e74815902e20523e0c8170f811db640b876c8ed3205c3b440ef906a03ba408c83510651f6641a87d88f0f20d43c34767906a1d9a3f9c83d0fe51c7641e871c8faf20f43eb47bd907a1ef23c2c83d0f091fe640888228fa720bc3e947c7905e1f1a3a5c82d0e951c4641687108f9320b43e446d590861b523fbc83f0da91fd642086d48fe720ec36a452d8fea14b23f8c7f30a591d2e3f8852c8e931fe429647478fee14b20dac74903691d0e3a381b48e571d2c0da471d8e8606d2077c72b01dd004638e80108e371c6c00847178e2e0042388c71100213ede0fa85591f6d42660258489073d0cb61ac832c865f0d6419743c987020f221e6c3810799112e1c1844aa0e70e14839505f8486417a82dc36120b53dee28a8f7aa08f090c823437586be0dd281ac1ff206941161c29044a023145c808504b8402412a816c3612059410e1c590429fef07947fb4fc18e123f02806c5bf20193ff60f88ffc9fbb0e247ee4fe78c9e3f9a7e6c3891f993e561be8f949f3f15747cf4f5d87123d727ddc37f1f753e4e0238f929f9714547e54f8186ca3e02079c36101e53d8e2838f6285330d9414c429f86ca0a7a213c519084d0986100826084cb080413242638402098a26dc51509b50e7e1c2839e87bf0e241ef43d987120f621ebc38907ad108628c8420883f146420f44258a321092177c36305dd0bce1b182f285eb0d8c17a433f86c20cfa19cc36106710cde1b08336846307fc118422d83fe08b2119c1ff0465099e100826688bb0e2c22e44578716115a115c1ff045512be28b84ae895b145c25644ab8a2e12aa176c36305d90bc61b182f0856b080c15a4269840209a21dbc387076d0f6e1c483da87bb0e241ee445b8716116a253c517094d12a628b84a886e70d7c1b9437186be0dc2271c51509c5137e28a84de89bb145426e44e18a2a1382837c38720dd41262b68fdea03f080480f454b8a96412284bc1ed1ff53e3628b8f8c9f3b0d8c7ce424983fe092284ac6110c7520ae40e86608e6f20ac39b429b845608c42c4829aa1270a5c06680c500ed424626c81d28e8b1d140da508f806e0e52846d00307291d76415875ca117) (ReplayFast.packedGroup 6 0xd8c1b282330a760ad407a822b046a47448f38c1b088230bc6718c8b1821306e61d8d031836322e01c820b08d644e2220c36106c60d94119853b056a00942b98539045608d4612837d03ea00e4105874d0eaa1d3c38987a70e2a47fc90183950726168463e85d907b6322c3a5840f08820e92373c6e7191d33a604282688dcf309463a91e700721b9c67491b3048e08d465b820b0e9e1c5434291be8dcf1b9c63e91fd240a16e462c52058dce31f490286451916481e11a91b2991700e41b1836500ae08cc29c91ff04121d543d38c87072610042028c8b23ba2f92902c03906fa47e40fd87490eae46cc11a820a8dcf0f0c3739202a3f30d8c1b2857323f11b9e37383610de20d8c1b291ff0a72174c119801d04c1480e1f58039041a48063aa87a7072547fe1b0836504de098c62c51fd86c20d948fdc5d1012209a28fcc0570465455e32191570b450eb6621836306ca47e4115807518861bb48f381cb095a0eb48f7d1f323dd47e602b8c42a3ef16fc1e551f594b247c68f88b64a3e7125c25b8f52a3e30bec1818b8ca3df294c2618bb4a3d3154c8f451ed875211243e687aea22f155c88b820aa3d7007405649eb93d612e44ca43ad98860eb46414c79a3ce31e24c5c98b05fa26328f4c64323ad479e1b18365196b163c0318232875b0efc1d691b300e6091c4f08cb50d0a1a0c6884cb5996a19fc65d43ad8de2073c1b18365084a0eb41d78232a3cb007405551e38ace42628f0c07d0eaa1c8405151dfa27208328eec4d71f99476e39991d982a2042a8ebc67f08f219828eac67f0cc12c461a58b10a3a712ec22451d186c20d8c5cdc1010c9e0ad25afc6830cc11dbe5cd830316bd1b563b786d4a39f1aac5a651cd86c20d948e051cb96460bec587500586c20d948834777a0ee042a17fc64301ce0bfc15187770ee21ccc40e900502150bfe17f83012393042c83b8660a38f01ec05151c5864a16e46bf51c38ad646da8e0c08504c146fe2bc9018a37b19140768448a377083433091b98ff21d4a8dbc041073d46d63218660a3670d8c1b291b180ae08aa1acc3590d161fca41cc1e3107146be10081ff053119263268648a35b06ec7bc511d817e44720d7c7eb0f1e14740d784d4a34f07bc1b851a582f61a7c26f40c38182030c01650cda19a0dba196c1650d160cb289dc6fb09d614727fec1e5086244ea79ec1f1018a3cf48d28f7c9e7b07c40628ffd234e01cc8af831106be0ddc2a58085040200ec02b90351e7a00b429c817304cd457e0f88370a287158c1ca510b82ca0d2c8af910a9e9737cc11e8eba9e7b152c36e86d71e96074c11891431e7946ae188837097b7130c25c8bdaa3533d9401682a905e1469e14e91a58db60dda8d1c5fd09593efe04282011f7d468604280b0a33f0c0c09a866b05ad46766a2827b1be1450e100825f22860cea8cdc14b095d3cf629c82669e3b05ac0d140ff9ac6210c78e84051e7903ee07f80fb03a5466622a8510958b13ec27e84e91589465e22684a693fb27f427d84ff13ed27f652d84fd13f9465609681a2a32713ec27e84f51581464618d86db06f1463e0b781a293c310dc21489e0a31b0d840b781d2a283033c3079140978705bc19e469d8dae1a6434e8f5f0a99279e5e1843113cd1ade38285dd0d1213ac35b4bc9886a10bc5d249eda31a27b42188bc8a31b10ec21789e0a313186c0688424a18f09b461247879bc634ec1368e40865f09641a0868d02d2431c19787870f251da6042828a8ecb462403991828517171c13241b18c0e0d0412c827f0eca1da47eb8797051606c4867518980e646228c5c1e7218d4626385918913ae10c47fc8ba4a31310a421b8ff913c1461e2d88636a30b2eec2148bc8a307460c4f6843513ad460e21b843b177546060f18fff0e0e3f5c3c8836ea2bf457c0c94fc78a02176c37c81db086a44347e390d890271fcc409517f8172075c2188f67a21a03667b380d8a26f1c140f29136a2fb04e433681b50efe0b52092c115024a00b23a1c74301b145ee01d80a8a2f3113425551678c36459a8bbc29722eb072417a51738d121ada8b8d15f032145be27f84fb157145b60a584aca2d713dc8ae47818f021b5286cc6fb21b145a6835829c89bb0e2c1c484dca2cf034414e516582de069a827c423203e42923e2c6f903ae177404b904e8e571cac3e2473d81b61cf40c85163862e0de48b0c6d90db645528afc73f0f1145762ee843b0df63fdc8508fc78fd21b447e3515b8aaa0e4a8acc1412015455e38a87f0a2ab087c14e81c905e5454e2268f8ca14b034485251518e461ea28a7c7150f4145360239072a29700f4845802ca293422c03b5147869a44f28a2c3af084143060f390c0a28703e40164f199e323a2a8a0c3af084944fe3ec87e4a27b3d6c0c9873f0f3144ee05c80d8a27343cc1ca51378c0a02e482751359d5a09e46f5422984520ac40164ff58e1e3fd2899c0a71fb544260b29108a26305ac0b6802ca25f05cc0e9512d828212b2884c34b22113fee0f88ffa8e871c943a14813902618a2811c16f204544ae391880ea2531bf41a790fca24f17e474151259a8634f41f48d3ea247096472051218cde1bca88fc3c5223b182420c46498c921bca88dc1ed22331c3c1bb502183da408288bc5a3222b1c543a751138066028a888d11108060fc474451119d1a))) (q (q (ReplayFast.packedGroup 6 0x14542458d0b09922f4a66ac5170a2a48c2652c5170a2a14a431f90192462342a5dfc0330aaa145423d92410f4a1fe45df848b17a613ac3324bbf88f6155428b851501ee117431f86608003324428b851519e6343c2a98bbf08be00046738cd51f6634041c58fe7194a190c33f90829f6733cc5df8fb319cf324468792531a0219fc8f684990776339a8f6c5170a2a146467dcbd7178e0f145da400188be314c00080050066335492983bb1a02339c320849923d92efe6878cf3245a340467d8033177e335267dcd0f245a34043208c910aa633cc03e926b24c649b466a846907da145c28a8519174e2ea45cf8397088a0f1c67d879ea4db012c839526ba45a340468683f31a1e3244232867f17592efe2328bbea4c707d40fd8c3705763292629c5170a3215ec2bc8c5320de339a67dc7ab07020f2c388874b009e0e8c9314bbf99f6145c28c83bb177e339a934c55700620832933c23d0415499638a859ca4c715cc7f68ce6a38f471c8a88832a4c3145428c8fdca4bf14a41e6525d8986145c25c8bd0977f12642088bbe80a301442be83a6a47b190491e8f908f9b130c5e347178f9a1c5a92dc0591fd9496637286dd0a2a1b0c28547198e321e92615c52f1855495e2b59098a4ab0fb41cb5253890e48b251bc275146d494628b85150a320f641eb80250a821172927c4890a190f7e28a8519012217441ef524d882a104c82c523f8a2a49141e2923ea48b1464922524b8a2a14641ec83d7002a14c41cf5249885210bc52b4a5f949e10d452f46cf8d9e1472923c7f90cb5491625b8a60a487145c28a9228a483100c1cb523f896e29ca91ed0770cc548ee0df81c70a2a29cc27684e713f629a491cc12d034d48de17882f30556089c2a652358dca1b7436250bda452124a4f4c5170a3242f45e28071086227a2919c1a1015d277628b85192466274c21489dca467145c28c8431086e2e823cbc79706dd18ae382843b1fee42a431550bd8a2e1464217843b00e227723cbd0bd0f2d43fe87f86b497e7117c231922d17e548c607b845ca45f1fe4400522d8a2e145422b522b89022fe222bc0f708ad2fa65f98be924530e2c7f34bed85960a8a5f1cbed20de2f8a913c5150a3248962e283d6a4471a7c0bd833ca24b157c40e88250ee21e9c0038394a2031bf434491008bcf16dc2ad85e6a2234444892522183fe07f412a472d81ce190c085872d0549453e8a785a0a43f1554342823b0b4527ae26189ea96bf154c8eb47cf8e661f3c5af421b80a2086a80cc07d07e2406240bc27b102d487613b820ca4371a4c26d52198b8e17ea90bc5c70bed48562e283daa427130c52852118cb6483e2ed859ca41b17441ee51158aa23ed488a820880f301e40da520b80fa0fcc05052098a1605c4289520782e2138a8ffc07d0b6e47fa6bfc5b904ea35fa902c2db0461480e34a86c2a40315e42d151ff87e60f2a803d0071f3d47e637086d90d85477e04780910679466e33b919aa3b701641db51d9804a02c28e9c4d7208544f601c9142a27304341634f9b83b244f2684c3970f5233a63ab820c995b03b46564cdb8ac600e41064cbb8ac632ce01c91de995b19142254cab87d616dc2f5400d801a0a9261dc5c50bf52e165c284ed15491de63fc880a8e930a943bc874896370d4458d4c09880220ca373d0810cc50436373810d18492d7e8e9810a821b043415d8c3b23a20adc64b8cbb195a30246598cab006e12048408b5e9977325c08682bb1876474463a8c01190e31c40748481006e2d7c8ed8824821b325c63a8c93187604345f24c5f8d022a8a086d1d105760adc6368c7120920d841af8c01190e00dc240864101d2094464786812066198483b810c9877325c2af8c748dcf1b9c2b1856119b52fde23391d897e3009400b80ac97d7005c01280aa8bcf0e5c41485e68dcf31d43738c0117ca325c01c91d117e208345f58c8697e3473462c826b18e12fae320846d01d21d343aa87530f921ccc3fc8449021612ec3304b5f88da19047cd46e798ea0ae41d680390dce209c3ab8fb1046e31b2373c2b9187618fc8e886e717e22fdc5f5846916bd1b9e15c8c3b0a82474468491f919d21b9c65d868318bd32ee65d8683195532ee01c91390fd91b9e01c83ad0dce32ea674c36106ca33a28fcd1d11a1200e41d691f90dcf08dc3734d0988ea118c68451f9857230ec31f8cbb0cc20ae48e88cbb08d232ca8f3c6810cc146fe89c820aa0fb09ec1044a378b7228da80cc4c907993ed62bc86230b4134462bc85a08f6f1edc1e54c43a4023ec21d6cc4306c60d941d6824b204d335e01c91390411110601c86e6875b310c22083ac8ec716fc3b1900c98730c0c1848b0a985714e42fd4441848646ca1d6c3ad088230e42ab8555185530e666b8563187111062208c8e9a0714e42f94ce38e2a4062220cc43075a338c2208c250072481c7d8874f0e2a0d8c1b291f900ae08cc297853919161682671c3ad18e932de1648c3b0581322e30f85f698f314bc29c85f698770d841b18c2f81ea0ad260dc2f916d130462e28f5c8cab120483e444198ea110463c8c8f0caa30ec01c91b3048e08d465b8fb10d021d3c38a91be8cab323c61292070ca91b9e89c8fb08cab00e40fa857906fa3ec47da87550e9e1e9c38a8395072646fc2d086550bb21d2a220c6e71a22015c6348c7506c2) (ReplayFast.packedGroup 6 0x142c60e824d2091142e2ea873d0a321b1c28a8c1f1fba3054648867f0b3d028e648873d0d8e028c60f8c0b0d02145428c8fdd182a142c2cfcc1d183e1b9436e85150a32303436186ab179a2f741e28bbc8a17307c60586810aa62afc0228515209208d43a482c32486305c320874b0a1617e422f861f0cc248bc2cf474b8aa62afc35085090cba453440f8ce3181d1d2637286dd037e071c0588085181a0de419e8aa28e7b1b1c02280a319221b740df81c70a2a2f3c0d0873d244e495c15d82bd0a1a14440588c13205a0de422f86a1003a02145b58aa3199633146308cc30c8219941c181f90b7e20743a585730af23fb4660473d81461b1c0d086e50dba145436185108d8f00045f344458ff6110e3898fba81bb079406e40a38dca1b7405186c70146110c2228d131a1e1abc6654445888a1aa43568cc8888b34343558cc68887300c6488515057a323464c8c6f0d022f742748bbc878f04b4057439789d22f720d4c0ed0c8a1d22051c6e50dba1b1437786dd0c7617e2000c001244e028c0d4800119221b9436e8c1f0cfe0e5c60c86c1080e1aa45de4397983e19fc1ef8bff0b7207e455f855107120e5c22f83c70906305c1c1864110550f1e22f85170a2a303c248837d10823f9c3cf83c7180d0e5e1ef8bff0aa2492c60780330e7a11d41ca40a383520e5c00083df1922110c61180a3186e11146169253186a40e461f85510cfe190451b87790e3511162228c3e81470f7c61185b904ea01ec2a88c5b185a00cc20280a28baf175c2ce40a39f421a84051473d8b7209d403d840500661cf238dc6a90cb511161be847b146e20a44204443812a324422186dd0dde18d40e881bf0a32038c4f68c8488870af45b541a9872e000404a8c91183a30f4221855503523362221cc91000230741cb8c3d24a234141ef8c650ea2025428a851907ae16d40d48cd90066110c3cf839508d2344a221c1f9088906a628a851907ae14c41ef90991a1a319437286dd037e071c28a8d130d820aec19e8cc90352329c19286ad17090e5e0008c91072e110c3a8871b24a234123a8c5170a3215ec2bc8c548e371c6c2ab81f50a2a146422285b507ad1c6e1ef87510e9a49a2222c3830e961904689444398062ec42dc807b00020f7c1cb8751006232442ab81f50a2a146492883d907ae322400e85390a623fb463d85790886101c2028c8d213231da221c3830a2e145428c8b2d164e2cac22283a308861c6a62dc48924952ec600083df18b51d4613d826d18c90e5e91380018002300c1cb8bb1006232442ab81f518fe325413d8f9f07e616dc03e8bcf0ea2117c2448ca8976300c4648855724ae31dc5d887a90eae31cc13b926897632f3c5d88cf119ee11a41ca43978002300c1cb8ca5006631da652c489184e133e2b79044872f00046018bcf1922133c64c83971a0a30f4320804908ca32bc66c8489194932be33f855321050e5e0008c03179e0e5c61386e5038e1bac024856d01660aec19d8651195e31cc1388c5a995f1bbc0e885c704c63cac111829c901f104402843978002300c92b8c7f18ee0fb46488c990cfe2cc2051c5150a16144422f817f072e454405144cf993200042678caf101e31fa652c56f073d203e2db83f3194a1c8c4078ff118e532961f9807d0a2a028c0bf850c8e7b14543d487a30e463292267c73d099e32be13e8c728e7b16dc63f45e7a4ca1e82267cc7f0002300c244845f19222f3c2728c7707e601f42a88bb10bce1e7c3d487a30c461eac3918809191247fc1e6920b01463fc426780b903ae1cf2654c3810e9a1d543d3925519a6337426686410e951d4628a87550ea21c84652c809014617ac64ec17f0d42143a2cbc5970e95315e2ab820898ab33ac8378c54982715542a98cdc97fb171c1334bcf890a48b25dbc57b0af230848378c3097630fb41c943c783f61d2c3218c1e800302540df81c70002306460a81a5078d2afe28b85190af615e45fe906f18250f1e1f88c1f192219fc5e78bb6800300041e38abf17620fc492985151896315c264846117a5315e68584711759312e28b8bb71ea604845e7c4ed15712ede28a8bb6976300041e38abf07e2494c648867f1a16132428b8515096e2ec25b5c67f0d0a32f255fc51b19dd29ce28b85190af615e4627906f19bd1cae3958418899b145c28c857b0af2312c8378ccc878f00046488abf199e3374238867f099a312c1e38c4b039a145c375851517a62f5c4bf848b09723f9c5398c9d05ea05745b582cd195d0f1e2bd81f70cfe11c42a983810992334c9168cd5078e18fc41544cd99ba19fc23885530702145c28a851920de33342bc84cd0992334c1c58fe7245a335464e83c70c7e07ec415c74b105513360e685170dd614545e98bd712fe122c25c8fe719aa29cc29d815d00ea0bc481a44cb899a132c82c4abf800232445e7867f18ae2afa5e7cc91179e15ec2bc8bbe979f32442378cf7157e2f3c66a853b194a0e841e04ca58a2e14648ed8cec979f145c28a848b1a16132425b8bce98af00cc2aa85150a4e15ec2bc8bbf18ae11ec245924117a61e94275924698af00cc916845f210e49025dfc5170a32315c8378cec957f100c019855506fa145c28a8bbf19ee11bc920879f0f563294673838b1fce48b465481fb0e962edc1e3c5170a320f1c5e384ed09722afc090924499cf)) (q (ReplayFast.packedGroup 6 0xe2c1c384a6987330e48e5527382960bd47c6916384060e2c327854c90470c5c8b1821f104549c618d8378a4df0c6c1b9526b897a479c50d486790ca219c2a648e991ce23a42a65269862a439a932c1990161498e15590e6a4bb0ef492c44d38d1a05a42694ff1840207fc7f85259889e129a92ac0d303a548f6256923d094d1d0604482648d6b1a240b386b50e820642929c4c315e1493e2618a16a497141c86a52478986263a4dec42913792d3e2188437169d49161538f9ca177052c17a4c61886e31827e8cfd12175490625c8afc8eb73fec2fc421b8eb6086a5b7c30905f62dba91fc5090d8948f60a2845aa477087c1898254a4630a9c816522d854e40b490fc1c105e942ee0ed834721753f163848fc51979482e18d9044a3e715e488b51ed81e205328f3c4bf09862cf28f2c3ab0c39475e07e81d2906711d41f588329f63052c179457d80723ec210dc57d0435471626187b0a37f07641a8836aa33b1f643c94fed9fda287a7cccf99079945b637186db0d85454636d907aa28f27fc2618ad0a26f41bc7f1829697b329dc25c8bd8a23f26a421789a6a1e343c4579511580be08c2887c0870159282e5058b0109762bea874c45100592f568748a77097e2f525c8cb8b08522e42886ca4b097e2e52878c42915dd43b6031822ea10f017c843507d819241f24efc9df08522752874c4c3097a299a868c05700aa0bd2844c01323c9287625b8a1c8f63288425c8b428eb71d6c3d88fbaa10f0b84118508385fa284283ec085052d2d0625d8b40a08b07c41bc5039824e0b227cac2b903451d1e3a38f94a03310c459a500782de0cea7f8c0c5052d3fb62618b489fcf02140564fd596662c4c1a28b1c9f6b0cf45e1817701613ece01d80ac9f4307ac0d14f8fa29e0e4a4d6c5310a5e26b27c5c0e7177d26b6148822f003a09921c1c997135a0d2c4dc41a9870606a27b1c46d24793d4e01890068ec70e043b1469d8dc61a72114c20304513d1e2a991e696d700c45b5471b8ab21c6a55fc555157d38f68ce8eba9a1f10cc89b4d0d86923d1a684d1b31f1d30362b18c0c97ff13b45ff4d01806241f2679c0351f61339e0199254902f155484741f583ea205a671c57b243d337e2a88fb49957156c6554cd984e6471266ac0bf223d333e0b490f0999b0d4c8764ccb83ca43a2652c5631949096e13a825a99931c3c1bc4c37828e30da663c34d21a10cb61a5832c998707648874cc183b64432420c37d108120be0fc882e997b1c241b44883807e220a658c0c7207d32be3869078995314547b14ca580720e4a637c1b70386038a633c5790af638f2632c04721712f8e2368be298c310c4574425b80f616e412d4c5b8abe0e5262ac4d707b9314e87a8260989b19dc8b644df8a0a137a625c66b05a9312604280811ef9137e226817109bd311e37486e30ca22b5a622c05d03a530de11282f2970b039c5c24c1d8572069a441c2511fc9220644088830a9925de25c897698331744048850707b9305e309854c982b076c384914694031c245004c138bba1be43144c0d80723422605c08504cd301e2748ff697ff059c0ed819297ef0f945f6c41117452f8e01a923c979b33dc1ef8c66977f190c15144c989920fc455a4bb789d6296a5d8c4b715ed2e1601a8f8b1f612dae13d911493cb2f0421889e4965b453492c4ac381ce190c84491e894e711dc23c8cdc946f0bc41bc883a8ef3090c800450f83461b0c287475198f6146428b906f18891d2e1218749807e02ca2cfc0e917ed13362368660821715e42bd85930ea22efc08584cd165a28dc051859e821729cc2bc857b177e19fc3a8874b0216300c0ae8a6909121de2085ca730af215ec5df867f0ea21d2c2b9810b0e921de42418a688ef348ec6294749863e0c541dd90351899042e53985790af62efc33f87510a3e149c33088250e661d2c3bc80e914de042c2cf802f0ade09347ef874894e71d443a585790af615cc92e8b8514e604145b58491077631341238057240929ce2bd8579170a1de42c986dd0ea249745df867f0dca145400080a318061d242cf812d146e1334244926118a61b1453984c918962b0c2808bdc946f19fc28f8527146d2e162bc857b177e19fc3a8851f0a4e145c28a859307163f9c5b580a31806167c9298a3709992dae2bc857b177e19fc3a8851f0a4e198440e87710e9615cc59684cd0776313464f873d01ce2fb2596c67f0a3e149c7ea4a6f806a042a415c7a31012178a413c1a10a191d462bc857b177e15e42bd846508e211e43bc8c53179e300a3a5c5790af629bc3bc874b08ca2efa3a5c57b0af229bc3bc874b0b2620ac051859f047a300c00087490a3e149c28a8abf099a49845398bbf0ea2207441387c90eae3ec4002844b0992314c0d0924e957f00e48df4a6f8b2620ac051859f180615ec2bc874b0d0a147c2939253245a2efc266845f146f00e4841482b8af615e43a58685039a145c0df85150a3204140a88161111a20ac07480e70ef23f9c64f906f188d20ae0e681bf020a05842bc857b0e960544342851714de12c428a851f0a4e14648f9923f14e63f743a48bbf005e1ddc8eb47798a2e1464628906f19c91d4628f852723cd1d2e28b8519196241bc62447498a2e14645f1473d848e40d2363c5410a6617ea2cfc5170a322eda285c08504c9028e39e86c70146) (ReplayFast.packedGroup 6 0x8e455f4aa180e24b0c30d86e9245a139403985ff140611fc5c892dd21e2206c5504a038dd248b473d92e514062a8a96ec47f172243c496e8aa08b13019436d85c100e61b8c3778d090b12421c11782db052241d49989325058e4cd499b85f6a66b186c374848526694cde299861b00d601c43749333266b12ac89b83c0a667410c2838bd8a6631b8c36d86c49cbb3ad475c8e5d158636a2997d1b90cc94cb602b822ea657110c3cf4c438ac600e462152dd8b362a8a840c55f006e12048408664a483351411c8d2ea1e34904740447fa1e210d496e447d88fa36bc23d8d9e88fb11fc23e8e92a5cb37ac75582391c5549066f182391c4d39465648e5095b70bf456d422d8b1208b240dc81b25d542ae38290ab0c5147de24184ce9a6b34d450684b7141134d62619240977b47dc9754ad9854e416a564cac904de34d2564cd2b04ea3772563cac915a20bf456349ff95e22b8c17e8ad8935b2b244ff830915a10a4610080730b1226b41488bbd25c94ca67ab826f1eb14b762178ae89037206c96e523fa3ee433a501c4c31402280a8fbc81b247d37f603f91f6962b2c7c5438343162937ee6fd83ed1bf94c9e0f88374a64b15ac9405323975610bc5cf5315a62a0c8270dc55f1c352f1625c8bc4a6432bb425c8a04a63f2814578830915c54c76183830116154c6e17a8203055641c298cc0e908d62d8266dccdb21e63292974c2c925d20b0298bc2c9262b0b6c16353138ac23afa117c589045d4c4675f84811b594c3e2bd91178472445a7f5cfeb0ac2158c74950918de21bbc07d845b212240aa967c503259d4c3674984791b3d476600b91d8a617190433153098f6a0f2a983cead04de3912982c17b20594c0e7248e8104d637c2980c6e30db61b1429b85350a661bc43779023014e02940d08199058e074c07c8f65056928c617e8a30a5cb172c13192e50a994bfe14892baa5fb00dc24090309f5f09ec7d749cb8c9e272a97acdeb04f63502725ce4b25e94bee6f88e4904de3aea97cc3e507ee3a22725cf431c9609ac6f952f79c8209d47414f4584e23d1472552f59c823a0c1378de2987330e450a4b5b86062d6a841cc39210628824fdcd5107ce3b924f9c9f313f54b8e9278b30a21b443426192e2a5e70d0c1a68b12a1231bc43778f8d0296424258bc34716e12a8658b8a8d06822a824f9c30913e5479600c8027016145de8bb91e4a5e31b8c3748650a5df15942fb52ed842217da975c70706dd4b2617e8309145d45de964830922ed2d5e0b3816516ad48fe3838628a04b1b8c36d923e98cf3abc63384711d51319e7228eaf1d563a740fc85bf0aa6198c63383812049317e73d8eaf1d56317c73550a9a152189a974c0f502614b9e4a184c310e94b961579296a5c712f4522476d85ae1db414452e186120bf443652df902a189296ec7070c494b6e5e884b914d14b6638386251036433a58bc34d06862c5a531c4c3097a298a91bc313251248da94bd05b252e40b296bc101092127ee54c82fb13f545be8b782b4a5ab0ad4163478b99821e2c884528fa2f21442524c17514912f265e49184a3cb4a3c44650b587da3b8a2c3c58723c9358e27d851c9087079485a40ff9ac603fc421840708063c7a85ac09909fa42d24cdc12d035526664cc899b0696270a3b6c76d0ef926661a2835113314b4e2618846a5a3204435840d981b21472959c3ab1899272e080845a93830a9c959833a937f0abc15f498b9382262c1848303137d27064e5899505f62702967c45d092149f6374927d182d2d5625c8b5493d7053c4f552cd81ee122a965c4870ca127ce4fa82fd13e54b268bb82fd10dd4a3e4a282fb12313e560b78f950675475e15582c0a2df1bc437780f923ad3d8e01b8f62977b0e1c9474397a2de2ef48b7839697b303dc0984a6d97b2130c25b8a6ca58f161c1db52c587da371a524ca4909c54a3e1c4928f16df031c2104a4989c211542894a35946a0bf4524476f96de1dba961c1e703b607844fa52c1986e46a230ec52f0c39468e8e591a297232e44217843517111876298861ca51f14f494752b78de21b8c37786db256d4afe2e483daa57b1bc43778c61810602040e949a798c2269c21489a4a4cb020c93252bb8b96099295ccaf508522bc295bc58d0465298e25b8a62a56b0a9c81692b383820bc2958c38b070a122a957d163092143a61c590e8a55b08cc12a52ab926210a449a526b8c16098c132808d24d54aa602180b1254f009409852a583860cfa94ac1b925294a8e09982f4a1eb172c13140cd803a033487a52a18c224a0279cc42b078a3ce294fc0450c79401e1579006a2ef21dc181890a8c3308040ff820322ed1856374814b0c2a466c1c3901503fe080c17a46158c2a1864374838b22c640540ff82f4a53b476c1e05263862a498a94dc5031f95051e17882ef028e08ba94cc5b10bf618da94bc17704c94a560e480e2a52706dc1bb526b8c161b8c19d833d04060abc132802915ad479e93591e714414a460e08f7aa51f150c30e41a983f606a2946c5c10be94a2e0b782a706754a260ff820305dd4a1e2e5850aa5071b8c36d92828fef1f643fb52858afe16ca8b8c32d069605948b852838d864a062e085f6a4ff0c44822527d8756496260bc617182d49ee157833aa4f3006c01480b0a4ef05bc81652758626087c15582eea397)))) (q (q (ReplayFast.packedGroup 6 0x140660e850113f10a265198ff514ce0dc450385dd0df23cf45348a270b36085c30382890ed61892280c50114a10dc60f8831b06e1340e11690270c753076534909714d6286c60e8a3d069207b41b8911b0636299c50385dd1d06166c68190751d0130760f6837122360c6c503816f1436425c53581ed14ce17742cd907b0dae3d3c5e18f95183a139485489911e7a17e428593751d7542a621d90a91fed47b6498892f005921ee43d8879005919160768644a16b17141ee4ed9a3da074a6a6c5450a6e17ea6a5cb7f1a96353c1f08d4c96ff2dfc76d83e71db12dfe1fc90b496272dfc599834516252dfe1a7834116fd3d064e582c09873420c61c4e1b8ab615542af8f4094a7155470d44b5a6ee294c5da84b514b1294e2598a52a6ef29445d384bb17594dd629c85310b654dce29e85350b654dc629f85370b651b5610086d4a6df3e34791536d989a3964752536b85520bb29b4c6e306754d9e89881a2a1070d9c8415365842e38929b1c5b90bd5061e0c38d17031234ea3accab109fe2eba10ec57b059a08ec2d187fb0eb21dc410e800b05454d860248fe4a6130f849848ca499cf11a4673907f26154ca621a9328a6bf1904225535d816e1d0a9adc1b906f14d6656b863a82eb05e40ba533d80764cf29abcf9d13963e32529c4c114a54d560bd869f06754d4e8db83c0a6a30eac81f500b8db61b64805534f88be465e025839e82eb05d401643d5889a401c8cb84a90dc219cc0e085fd0a9a0f5427150eb8952129c0e486e908491a6e0bd90ea8d2f1a5c34d854ca69b183c7bc534b818e10929a4c08f07b94a9e00a92a6a68f170c2e284daa68b007c0985343875632c29a0c05907814cfe2429042a67b021c016533b8102021c7bc533981ee00b2322c64505454cde3868372a66b16dc1e653298e0a147298fc6ab0ab217927e2c1e71f8943d687a91fb1ef10b5e33386e905ae085414e520d812248327f7c019004e02b27a4cf49046508367f7820ca63719cc25652b98c223e0495c8298a37715848dd4dd39ba6371c1f48dd0a61b007406482311f01192e75b8e9f07e6350a323c64b0c8e1bca257c66f0de6192c257530181923df295cc0c904cd4aa60eb8353012e064a7adc34f1eb549d608b812920d5419605f9064a0170eac80581c9084949ce0f190cd01b5471e1d59188a1bb183c38590dc9acb10148e345cd9d7211bc749411d8b9a359411e823b1bad044608e811106ca41ac0e9816d21f535468d7802d20d6015c14e46d583fe0a7a146c35d0c121b54146447d88fa3a3475c84811b51340e2978d028b9b39bc6a88de087af17341eb526b8a121b22931c6e30dae18d292cc5a90b5a084a925cf4d1cf5471637186d70c71043e2d585af042504260878005021145be2b285390b6543de0dd8f80a1e707040e48092830f061c0c58d9ca1db120465d50b99a8a09b47244be38ac22f8a197c1e7065d42b6386926ea04b19c493a50078cde4962680c55d1a013ec633892629eb31a648034f578d26492a752c6771f6139662c790ec9ca3137487b4d6f886642b23e7c0e90f9d27fe4ff8e511ade2e32728c2f9060e2d926b7c30116b1359671882371be1354611c8e24943b0ffc1f28d4c8f631ec48e28a1c9a4b39445dd4a039ce2399469c8de10ab6280c8798f9e85230a448b64c679ade35941fb83ff07ca357255fd31f157e319c5c64abf860e0c2c5204aa195422afc1fb83ff1a952afe6a784051db52a867758edf07f23542501c393194a00cc692458987ca3b622bfceaf1d561a04550429180e60a44308932d0be218bc307860d0b122b0c2e0806500e24c9c72c883b1ce639bc6f08e251cd619fc11c92b8852301cc148857f20e90a4650180731586170499285f7052201c42c4932700e61ba455f8e731bc2398c69c8e6504ee11d465d42918a5e162416082c90dc61b6c362806500e61bbc684822f05220b9c99a93369cb31ba4944927305de4b1c15583c1070a1532728c4c314ad2afe41d929505e5280e07080df00e62b0c03580710b124c9c37192810a6615ac1e08e5108be409485c80b123b24af40418085067a3964160916f05ce280c72e8aa31cea3a046f190f1157d397634186851d79396624584e109461172728cac30dc61b6c36282c903424aa2633c30514b12b0e01f902892ef2b0c4bb888a9587130c25b88808b131b8c36d86c300d601942c4807100e618449968ff50c1e183430586a10dd218bc2f8926b06420b2c93992c707820e141cf931b204a0b7494a90b923ca311c8388483090e18fc72e8c6723de0f8c7528da31d422b0c72c43f587ea0f8c7444e179eae4ca47ac826d1a8d35ee11c8e3295932b247288d7b04da385a979d30d08ea11dc6d7522d8a9a219c730c4b911bd2e2e593842f165d2dee6d68ebb1cc22b0c75f475d8eba1e522c4c58922d92b7e56f8a7c95c72e2c5bd8343156d2b7e56f834315c517262e483d69e3f2c749798a829acb35941f383f91e3d35966b283e11ae942460ac81d28b133fec035807320521622550ceaf1d1642046d2461d9bd632ec74545898b824bbc998858900e20bdc03986e9064248b455090f5140607ac940861d018e4c040714a0380e61394550932500e2170450183c10b0e29b421a91ee95434c9403285d50c36031455081eb204a4a0429990911f1a4b7696383c0a587) (q (ReplayFast.packedGroup 6 0x10ec4b142e38dae0dda14ac0290a861b8c34a82671ef905f620584090a6a150c21684dd0bee1c34011853d082605f420683732232481487b417d8056008c01485430a7a4ae4133817d0462429c0dd81d103920de41718294882700a42a1869504ce104c88c44dd87120e2c90d442d8a6a150c2fd440b870a0e2407f840911460e141c480ff20d2235c3e580971a7510261c283890812102c29a8543215a17ea209c1bb214d102e07f89530e1e3d3a204c4090c3e14d42a185f70815103638692932059102e1c2838901fe42b44ac44098c3e4e3c29a8543070a0e2435085f501fe235c4a588a3017210cc30287c481b3214c9c78935126210b41c2838707120e2c0f284dd09ca103449e869b1242102406c89490df61a2c28e87e50e7620442058413128a1b3c4508505126e196435883eb1e2d1b3e04c9026881713742728853271e24d4498842d03ca03644a486fb0a3a1f8c1c58389081a24f434d892106b225141c3838b0cd619a4485919b127503661c5840d127a1374272885303ca4e3c49a8931085a02e465488a10132251438080d88813103449e84dd09ca214c0f2938f126a24c421680b90052006c1c4838b0d9e1024205878b0df61ee23c5c853271e24d4498842d09ba139405c81e50d9e1024205840d127a00a400d8389071614743f2873b0f161ee64a48ca90a0602ac49b84631ae11e2e1c583890d36248427290271142141449b84bd128910269c7893510a602e4498842d03ca137427286cf081a24f41c283890716025404c88a11eae14149038949126e1a1c37d851d0fca204420485d518cd10261c4838b08121ac42348f34881b1374272885303ca4e3c49a8931085a02e41e28d550baa1b3c3c5840c8d9f1ee43dd87bd0fd21b3c20c4d55a71e24d449883c509ba139442981e5085a0e246b78d730a3a1fa439288d3013635d49c98d549ae71c044a24d6f8052006c05644dd90a624c46b78029003602b49c78935085a0e2426e893d09d20f146b9878b8136234a26ec38907161a6c9c284dd09b6248445081c30d26429c4a482570f154e5615382c0a72709f47fe4d6f9262214c9c78935128210cc1c283890e0a35bc2ea8f18a72300ac0118029003647b61e291eca71f186c1c3838901a2109a9c6c1c10372069a9c5c38707164e260a084a8a70f183c20f538582e213729c1c385071203fc4a65381898625ba365c0d10d95339e2af8ce682d705ac08b81a6a6ff07b40d3537d886a176c855537b9e46459a9bcc6bf0d7a1bca947d28f0a254dde38790788c8f191c22d536f854e0bd2702c70b1855357618c8a2c9a53357469480331c09357601880391ab949562e085c30de544fe6309254a25f13ec5784cd7a27e0dda4d1c56319ad2666308908c851f0a3c8978bfc870726641c189cd069a268a99cd0150a9a171c7be4ad98b8a2b6293dc4bd24f507ae89881eb03a6038c0528f64a5bf1afc24a52c78b82171c864527b940e130c57c5019a03226d2929c31500ed48768b392bf24392bce2188af2a4930fac771521d8bda0a621e9c0cb07a548460898160822307a40888160a41f06ec0b04afd897a12c457e520ba4a62812770c70d24053b7676e84651dc137266e484711b85474e1fc8033072532b62638caca3931aac8405199a332144a7a2c5c71e8919562af8654a27f06ec14e40c1818e03041ed49bd969e26f2890c643054942ee62480aca11b1c2c31d506f9a9647ba522c28914891f3e36c86e90c75097623387ce801b0c94006825c9e8b2ff4131808905390f4e1e98f788883158c2204ecf88624b92766c60f258d3b2e75784751d153b26062829c9d8f031c9a64ec583b613b428e4ec38b8e302a6fbc13f22290876321821c907f423408447f19e8a406a3e5c83f1be609dc6a347af8cee42ea3d6c3ab2695175e9b7906e81df03bc20283ff1d85096e140825a86ff483485283d881df3b146fb83ff07e6101c7658db51d8e426424491e30a9e14cc7678ecd23a6002c764400f81de1d12005c4990af20dfc33f84650c821f2c007800b07521ebc38987ad0ff21fec3f885d70cb53b161ff8ec49bef0ffc6fb8ec587763b1287ac641237537de6fb845f07fe43d42419121227e3b2407487cb8c8215e42ac84990cfe11243e587c90e2a2074908513f877e3b32890c3ff1d9d43d61ff84071d9537de1ff90f5099e0ffc1df83bb1bee3b34762855d0af23b3c7cf867f0ea61d3c3fc8715241e199287ac4791d9d421626b845aa08b087c14e4f6d84e617ac7b6900ca04f05941a581929f37098406590f49f2b145c8904f4f8b62421260ec64905692b6624a8c55092129ae32080e92391299e2b0921c94cb38fc72983251cc5297e3b78a76947b00f499c4a27a492297a50dc1c1067527e637e816709e63e6a4c8c4e9078a1402421c67105560bd2280c51d227e1352144c289183a02bc280899113f2286c04b8d408a030a24280899086e71c3c1b948378d3249ea3bec4371085140621b8a508513286c79e8a690512095c60e89f9144e096451e8ff52446299c53286ff0c0e1df4535850106a617741b89173140e20dc2cd92de8efb3fd4533860714d21bfc144825703e21c3456c869520b60dd49058a3305420bdc50382170cd61b0c2cd82d30baa4b7c3be46258e1e4112144c28903e246aa144c2891ff629aa144c2891435) (ReplayFast.packedGroup 6 0x1264709400f801e126422f8385070e060c7018f1704ee00c487a418380fa0e1c01983ed07221e7c3d583cd0a4214a48188e1104ee32ca007c45f070a0e1c1c5800f1c1e0644789400f80fa06140c181db0716127c250800f0df60d4c1d1803307da32ec1c88e190f3e40c43d5925e874701f41c2838b1c0e334479480310d4a299c8dd874d0a521eac92683ce801f0e141c5800f1c0e3ca40188561265e299a007c07d06f60e2c01983ed07221e7c3d287ab0ff20f341e485210a5214ac1d184150cb61c44683800e832309dc65d40eb83b6117c272838707161e2c03e831900660fb41c8879f0f4a1eac3e487f9079a4cd41e485210a5216ec2de80eb1df6104486c865b1e1503ae0ed845f09ca126424d844b197e03a407581910e721fcc77e86fb0cb50c661c2838707163bd424c8ef0831f1ef40b384c705b2139418c818f12b61e3c24ec387071212745b78856893b332c06d8974831f0b6426381670f7a0c6425c818f070a0e2c248840d271e049c435418f89720e141c5818f0922103424e80c70e8b049c423449d870e0e24210440d824e21f21bac3870716354c24c8d56831f02dc1ab81db02ce117c27283850716124408283750e8a1c7439d87e3031e3fdc04c840d12a50dd61c283870716127425087b88633076c0bf80d901fe25e425c888d1206259420581ef06ba217405b831906ea144218cc2f7063245f448c47bd85b2139420b478b870e0e241c58ef709323bfa20bc167070a0e2c0ed88190f16105a280c38507161e2a20bc5470056008c29a80290a8614f400d888110f60f1421487bf10d60364384851d0a021f8c36887bd0fae105c24c84d08f7f0f141ae8cd50c1202fc3df872b0fb212742684819897225e23c7c34d11c10b66272838707120e2c8cd91cb09524e2c33386d90dc21ba409981c103720724271842708121ca416a877f0f1e25fc4b28819116625541e2842905b120661c3838b095207241c491cb0dd2109c4b281c10dc2138c4bf938b111a199c099872905aa1dfc3f587c5897e07849c0850912aa261c214913a8f1f0e1c1c5938b095206e40e084c3097a21fc10d919510c1086e272817f04351ca61c3838b2716466c43784c31231102617b872885b31fac3c784088437130c1c3838b095207241c491cb0dd2109c0e086e109c604cc333938b2336125c01580230052006c442886f111a21f4430887b0852076c0b38701078a14744c887e70fc61b443bd87bd18960b6466a84170602086a3ddc389071641743dd89270d3625c23ddc1d902ce06423dccf13070e0e2c6b58e0f012e32ea2bec5630af91ed620891d30f6a47fa3c5c12709211ca61bc9176891b049c24646f781b20992367c2912191152e15382ef05da1b8450d44dd8ac60822206c0db1295102e1c3838916dd10267e986cd1d8903fe07f8944852b047c0d1417d83ca10ec85540ff896e130c49d938b10ed036e1c38389270d036606c8f3d01b200a42a18389071603fc49e869b01b6250413390c281ff4e3c49a838912624aac1e28e9c81b7036c29a85431915036e06d8029070a006c1c489310162319a06dd38f01b23cf449a80c50a6a150c469840902fa252406d8611208a24c42fd90690bc203fa0bec5350a8605f42fb80d9018a0a5420480290a86102a0bec0d9018a0a5420480290a8605f4205d0c32516099a0bed38f01b23cf449a893111a605f44a0440981b214d42a180db20c2152c94c80d901b641842a5870b21f1036e06c8f3d11a64e3c49a85350a86250406d89310bee05f62ef83891eae05f206dc0d91e7a250429a8543129217d406c8f3d271e24d446985dd07120e2c06d834912421a6c0bec93d1e7224c206dc0d91e7a4e3c49a80290a860e241c58f0102fa099c86486e3240e036a0bed38f01b23cf449a802b004600a400d838907161a6c8f6893c81ff234c014854307120e2c7258ea304ce1a6c06dd3911279036606c80ff09ba103416580230a7a036c88d81dd04623e040be81bb10c20c7466441dd8e1e49ba06dc6cf01b605f626188b281b705f427281dd05964e3c011853d203a41ec205831b0db608c414e80b5081214743f4872503ba036a367c17d09ca4e3c36787b910fa22244468605203a0c6c3c588628d9f218418e91a689df1bfc367440d89ba036407f817d09ca103437b870d09de4e3c18887290f760de237bc14f0dee208c82047bb83ba07b445388af0172102484f472986220dca37bc1dd271e226c488891d03da246437b901d063622f4367911912291b3e05c84330c0a166c394440d81b21374367840d113621bc3dcc31d20391e2e2cd862a8d9f425c6578860881b036418884dd01fe05f4272938f081a218445388b703de332445784330c0a225460988190fd63fda206c40d01b113be84b889a89bb137427746b189862592277c17d09de1ac404c88d68d634e3c46d917f11dd13be0be938f012e05fc014801b015213bc4b483531a7513be04b85350a860e141c48d3f1a7a45fc4ac85fb07d6351a26ec0d9195e42b4820442d896e2172209c1b706f110360f691aa81ff03fc0bec85d096e215c9c592d281ff036407f817c88171c04382898481ff03fc1c2838b025a123207fd385212e14d40148543070a006c1c480ad0bf64e0c07f895112b2255427786591d7105f606c8029003602ac0be44098862))) (q (q (ReplayFast.packedGroup 6 0x23c20c9c409120207bc18e8cc911fe1bfc0c981b711e632bc482868b1196177435988310f0a14dc2a285f5081a0cb4738440d840607f4205c11f057d0cb60db88f303fe225c19682cd1c6510260db88f311960d241a38905212e225a0c9c20303fa064c482840905820c6c7fd8021003201da204c193195e24120c9c20303fa240432c88fb05c6064c43442e3898624020dbc20304020cdc0db82e3067103fe0bd80fe87eb080c100905a87d31c0c93943cf8e1249ca1e4c6bb0d9a1ae21d1c6e10db2104c19d438b974a10bc8c243898b0a092c81a43878c86449433042ff806e157c17f438586760cdc2e7850a86f70c6c80e43758a4a20aa18cc4bd17610b662bd85570472168a16bc56314a50a5621d84351361086e37e90ff06d106be0d783f51d3e0f8474641af9d3a3aa41f48e8a831f11d42328f24830f11c423784611e51060e0c3906681ff080c100869f067d03b6805900e81d71c1c3cb40db8cae194c3a340d98dc21b1205ec43b0c5102ee1488ec8805338fc6f0826f1ce1008e71f8de104da34e200dc70f2139004696887e4801f0e141c5800f00364e2c008848b01790046008801b8046006c0078385071612c425b848d12dd008e06c801b801e4ac4011400f81b6006c05d81830962003c280896c801f036c007809509ca01c406e802881b702ec076401b8176060c00d84b70972223200dc01b0176126c0c14029817610b40c1401b80e202ec0c1800f0052006c055819f223203fc38480db01d612dc4f040eb8176060c007809509ca10b40f18f6881770e141c383c1071612a40dc938b2336472c36c800f01d6102437485350052150c00d80ad00e6063c1bb85fb0642142405d80bc831f01cc31c937283070364076c0eb079e008a075d279001d0366280829481773b7423a84631ddd003e2a385350a8614f405d800f01b212dc26185011101036600780bb12f212e4280888c805707a40d181c102c1003e8e586e107120e2c1c384a90382138c06c84c312fe1ba40e484270d624e2c8cd86d90372102405d800f070a4654459802b078a124415e82bb06f23b4419d904c81b30e1c8e586e907120e2c25481c9084e4e2c0dc86e10382138c05d888d110a21f4380919510c200ac0ed821b02ce10a4150899106761a3443940bb81760a549c582d7017b4e0443f40bb896212dc4b740238a8e14d42a1853d089625ac25f8880801f003c25b84b10176008c29a8543017a17cc06c83c90a1225ba06cc0bb001e008c29a8543017a17cc18c84b9096e12c424b84e5070a0e2c0c78503092203643a2809901d50366205840d082e049c44240bd801e12e425b80bb0a8e14d42a1853d111a01c406d885d13c202f404d88e8817b0e1c1c58d77093235a205dc49b001d008e1c28387071602ec01180bd07e603646b040bb870e0e2c05d837507da35f424c8d6c81b312646ad40bd870a0e1c1c4838b0745008e20283eb004502ee1c2838707163c9c24c8f1480470e1c1c4838b1ace12646b8400f83064e2c007802280574e2c011c02b004600a400d887b09862552008d38b05ad003e0078183035e05fc1c391cb0dd20e241c584a90392109c0e086e109c61ca41ad8133271613941bd83850a1a117c16c81d5098625fc4b28429078a34a400887db0fae1f043f1911d0a3a240c38480d88023059c0fd8fd309a21b4407691bd0e561f4405d80bd00210b660fd837b070a0e24446888510fa1c040ed816708520f147628d290fc61f5c38e84d1017602f40768717237906be9c581af05af12fc25e888c835f0e1c8e586e907120e2c25481c9084e070437084e30e520d6c09986672716139416c886110fe2234442887d0e02142421483c5111e1a240d7877f0fea182443580d905fa0b5a16cc2a109860e1c8e586e907120e2c25481c9084e070437084e309ca22cc4bf89650f8a1f8c3eb8ccf067624b20c1c183052b25ac25e89788307060c07f8979001e0a842a385350a8614f40c984c31101064e093831d057d060e4a783cf115625e4381818312f6130c1a881d908be003c27283890716064c4b8869b124e1a2c24e895b0852436c470419386a2076438182a1032646fc17b86830d6a041415f419382ce0d440ec838507121e643c9873f10221eec0c9917301ce3d4c6fd418392f20f3c45585470a6a150c29e894f0986060c440400f85b2003c20a88ab079e25ac2a385350a8614f425f888103d2127c9048294893f14244b585430a7a14d42a384bf1102047c1c2838b1d65126e24d85010056008c014801b097221ea24dc4b11299112e25884b910fd105625884b712de003c1e483cf825a414a1e4c4b1097222a4280886086eb0e1c1c4838b1e761264799400f801e12dc1e443198f160dd41f683188793003c16c85470a6a150c29e84c3097a1c04440896b129e076c0bf84e507120e2c0c1897b0a221a6c1e489268307060c03888568307140c4b8816709ca026421b81831f09003e16c800f12f2063e258896e801f0b6427283890716063c007897103b61a6c281892712f60f268b88183820a414a007c18f08be003c1ba80eb8052150c1c2838b01d612646968d6119760d3413580d904ca34da075c0290a860e141c38d5b1a4e32ec135834d0dee34ca007c45f070a0e1c1c4838b01d6003c0c1819107473c6c24c8f1083070e1c1c4838b1c1a) (ReplayFast.packedGroup 6 0x260a075c0ff02a6080c100905b041a03ac49582030402397c1928e48841b054c0db8203040203fc82d81fd023e077c15f83151cbe3924192820c81d7054c07f84150406080482d81fd1cbe3924981832505c6247c483887105f604e4303844b01d5083609c884f117e24ac7bb890682a7164c0db820303fa4dc40ef82c7058204b418981532219077e0db820303fa047c20d4153827207f4100841517aa054c303881b01d63d0c2254153a5c2054c48b41b783be080c10080ff20b604e40ff8317119e224c0b281db08260da4713832b050a0a0c10d88cd041a23443868ffb036e10b210dc13905060a141ae821705a222e4384821a8827080c10080ff20b6104c4688caf09a22192106c13906ba080c0ff870923161e643c881b5041a1fca18bc1df0406080407f905b0272096444e81fd004e006418b834d04d609c448f8ffb0152348a18bd1e50659086e85688d083bf03fc01380190436077c7fd884b0152224c1008d31013223520efc21b0406080407f905b03be234210dc203040203fc82d83170832086c48f44198406080407f905b004e00641b580a9093a34c218bc201062e0d1c720436b9ff603fa18bc31701fe04e41b588ad0c0e10641a0889f195e4c9c18d831110be22c417b88911132085c09a866b0ed910661008e4086d7080c10080ff20b63fd40ef889e862f03fc01380190152086c18b889f195e106205ec6070e0a3ffc3b580bc862f0d1c196421b8406080407f905b03bf104c72040ff81fe07f41008d4d1c95054e17d82fd111503fe18b82030402132c47580ff04360d4419b816f112503fe25088eb099603fc2a485370a8a14fc0a9831f10cd054e18982f703be0dac3ca8737040607f4466813502a6041416344cb862e234220dc31f057d0da61018e5481ff0c5c07f88d086b3080c0ff82011c3e0c9471140ff827222e407f83170a92080c0fe85370a8a07fc29f820111d6233c10d86fd1c4e378c7208217050a08dc46683690f5e1e4446f83590cd223a220ac1e703c221d210dc41511a1083633392a282c70c1417c811f10d903fe18b8203040203fc19c83370a561a1c0b1816f041a251c464891b130222d417c821b08361354278895688371f7c3cd8fc084370834464852b12360c8c09c8217040607f40ff82011c4e375c70f8e23201a1d847ba87750e9a086c71a420d8406080419b816f041a224a10dcf710fd9083618b820d06a22342106c139043608341b8c2171171086e29588cc841b07fc0fe8dd904060804710833702de0ce434380ff06460c5c46888b911c6224c17c84f303b227e410d9101006215841068d7e862f080c10083710a6a0c5c29088eb0df2132c19c86870835132e29a852111d61be418b8371119e1a2c20dc1391172085c303835d0836239c432866b0f02467a18bc5370a8a0c5c7fa85f50a02080c0ff87af0996148473088648a4314dc2a283171fea17d429045358a6e151418b8ff50bea07f41008e4b11c914ae10181ff04020ce419b86e1243d0dc61b883168a4307f41008e4a8a0307f41008e4b11990c5e18b84a183fa080c1604317863612820dbc20303fe0c5c0db44d18986239a265c20303fe3572250c0210032106c03b449d913a025c427442d8042006483c80768837080c0fe831d0581106642f84c311610fd605c83f485c7152410185370a8a07fc29f87af04de0c544bb426f840607fc3d785490a6e151429f8a2d12ed064e516888a8273064c09c8ff1085a148421884a110b104e624e81930272080c0ff82011fe246bc3f78297109217fc36d86e310b2070c0dd833f24e2213c0fe820110a2079c42583411c8a37ac137923e827304e424e819303fe08048d782970db606ec171837711810b8e0c9813905c6103603a92e688130c7c97342e3a35e08040ff82970376464209cc1e5093a064c17181ff0402102409c840d231614048d782970dd217fc05a861909a2243a206c40906af080c1008e5b064a391209cc32306ce148425088c3081a02e40f281ff040246bc14b86e90bfe1b8c0e181c90c32244c09c82fb00ea221a09cc70906ae32f47e2879909ca1f0c20d841907420f0c25684e112e625f43368139099510260c98409040607fc10091af0fde0a5c37192a51255148617181ff04021fbc4b0440983ca0b8c10184092182462c280892501fe257427684eb114a49dc4b345018f321c9c804440985c6102449288cf03fa08042808d0f04e609e46ee450183fa080413882771bb913461ad820303fe080438381e31cb63914715832905a30cac16782d120b112860ff82010fdd12760c981ff04021fbc24e449f8cce0bd224ec19305c63fc424e842d10b210c44b0449d83fe08d40fe937125c9126e43a84b91271123605c9272885b064c171843b0859112e21d884a885b10bc42a441788ba123a20ac345119d104e20988930686233a209c341069a2272206c8e5127e0d0449544098406080419b833903861b8c36a43f5860a49ca171c0d10c361b520c9c193119607f4100832d05c6392a196c1fd04021e1a171c5370a8a0b8c2fb41939196064c47a8341069e23cc1fa890485c7064c47a8203004e1514171889711ee35347f7929721ba23cc47c83db0e12079c2148f5711fa05a4346899085c705fc8f2419383260b8c43441b785de0bb436c935a8327080c0ff81931aba)) (q (ReplayFast.packedGroup 6 0x1d1603980750e77146451391830976277239bc993096e2652395c2751ac91ca69148ce48e4f3124016471d806e20fa38bc4991f751c466108c3d186230b45f08c351082126499546f78c82190c37b8c348e0716dc2dc8c3307be308a37fc5170a2a32849148cf08df3145c28a8ca72452341237bd24318511b9e11c8c268dab0c1c60d46bb9942328c2088c9e8d6b00d488b43e387c613940df81c7246a48e435a43e38d760f8a273c12d26fd0f8e1f1851509cd1aee272923489cf1aec27b84e717711aee5d784eb17511ae65db8a548d6b0f8c28a86b38d622aec2758ab48d6313b427f8bb8880f150429985f687c7101c1f18c7e880f489c20346a58ad617da1f1c3e319091a7e00991ea880f145428c8fdd080e2fd41fe8cfc8d3b0414247440787f6101c5f740c7818e0ef4212469789f628020dbd23b043e40941078211036e103429a43a386220e8c4e082f10dae4d6a344c015003a023403b815f21211a1e01d91488cdf49ec57c84bf1419189617b8625107519b672c8c4c8cd719ac53084b714b919ae25c87cc8cd3190c2ac86ab0b72198c40e8f750ee20032224c0cb019e0492074c0e908d61122333c563007211a43734659890e49b232bd2230569194e04b8f668c53101c7484619886e13ec8604609889a12a22fec73b255117d65318f5525b501860308c4482f705ec34f91a508b20cea2efc0971071172638686c4834b13440d245bd8122174413240eba5160a9c1ac80ea8b77033c01645a7862a42fa2d2c34d2181153622691790a064a422a3c167214646748df4543810e011c056856b0b8a17ec86e85f68a7f1214817451f89f64df2088c5a70a3e1692007c00f022114f6007933883d7003c0f54535801e45a2295c00f14791486007933c8a03003c34b43d5801e0f520bac00f02e913d6007936689e7003c9ac44f1801e354226ec00f226513460079130821f003c08744cb801e49d2250c00f21dd127e0079258893b003c91b449b801e49f2225c00f258110b60078c168837003c62340c3801e030a20cc00f2351105600790fa824b003c0924413801e3efa206c00f2029102e007869c8453003c1144409801e452a1e9c00f1f050dfe007907086e3003c56b436f801e3ef21b5c00f1f4d0da60078fda8427003c1094359801e3d9209ec00f02790d5e00785fc805b003c016432d801e1532195c5ed06fe1724980432998de024a18bce490472387a171c5490a6e151429f897685a7190c8dd42d186fa474c01990b0857f080c0ff831514590a1e190883b00450a16371863a82d314cc0b4418f88e2063a141c55b0f69086e01c84dc841b184482241f98062299a0efc70f1f7106de0a1936a836b184c1e94139801e0a0409c906a832719bc92e41698a764aba0b1c485266504de1b389f2824307e43b140ffa14a44da075c6e105e9009e9838dea803304e4100801901d6448c0078137003206dc07f85490a6e151429f802721ba23544258fef086e446c46890c109ca13d427481ab11ba238c86581212459009e07f81b70a8a009c1ed8f570032235446c88e3078a39e209bc16911ca006409b88d123161e643f581e70a6e15142fb88d5265213a447181b701fe141c364413786d606dc07f909700320da409b80eb02720d7410181ff0402212c47288d1016e181c0f18707219e3904713879106520cac38e82d10fe604cc24f88cc826f03ac00c81390402448a075c203040203fc82d80eb119e00647f7832c81d7080c10080ff20b603ac09b81390406080407f905b01d624ac1b5891f0c0e248c00c81e7247e177c46740eb8406080407f905b124600640db80270a8a43747fa83db03be247c7ab892909d2430200cc203040203fc82d801902c6064c0758341026e43740ef40eb836a006407f816301d624bc86e84291265077e4928429124506d61b580188327235407f8163003210d421488e521ba23620b4c1fd0a6e151410085f71c95058e101820101fe416c0fe83571c8a37ac13588ce826f24ac21a892281d724fc21a892e8033083410d816301d60d0400c816903c604e405b835d040607fc45c81df10ca239c381830906de1e640da8135026e23343d788de80330834075834101fe006438581b720c6238a075c16301d61034460416381d6083409c816303260a0c48441938326080c0ff87af062a058c075849a832703ac0b18193041a080c1008a64832706dc10181fd05ee064c205887483270c2c4a14163840607fc14282f7060a0c1c0c982f7036e080c0fe8163057d0a16106821b02723f043ca87910ef63f5c142828706ae0832143c21b086e0b8c4864285816e085c143883d064a1b4c1694283842e0d6210dc0eb041a21441a0884a841b080c10080ff20b6213c0fe88cf12463fbc04d81539a6209ac6914019836e03fc84b801881d703fc84b81b68033083407580ff02a6080c100905b027200840fe81ff0032086c48f83590506230410b811d24a62422141c4092441086e10d922103be0bdc20a92eb0f321c9c14181390986211421d87dc850703fc09c87650fba216a10dc0ff0406080482d828305c6086a141c203040203fc82d81390506213c45f80b71f850a0e09c834106e20d6210dc139120e213445d8359016e10ec11d83ce841b03fc101820120b604e4495820d11860d6410b82e3122508360ef88870986) (ReplayFast.packedGroup 6 0x2464880a1037e10ac1d08750801300241de8c7a801302840df803922861e7c3b8871307c6323493080a3179e002467880db0e2e313a06dc3e3191a2f3c9308cf100761bbc0ff80570712071c1658645194203d43934009814206fc01c91430f3e1eac38983e3191a028c0d0803b190a0f84208880f1bfa00248d08c40801332140df83e1014200e48a1879f0f561c4c20880090ee2028c37781d1038e3df41c482cb00ae07fc01d8085005a039407a82a318d5028e03c8c02814306fc05085550ab6157c6488c3f04a2412468940a1837e0284648807901461efc1c787a50ff21d9461f864123a902861de9261007601e464281bf0dde02841c481c70596036c3df8c3118662fec3b2838f08221e7c3b887ab0c8a37f46148c2301ea021427840db84963f82050c3bd01b602844418c3081b7220c61040a1a4c2220c64281bf0f7e30cc1c78fab101d01e603c8c98801314a4293800880f332140df80e900f20f8439d81810dfd01e603c81bf0abe00dc24083950f3e02840c08c6a81431eac389851901b60ef464285170a2a080c15092290df2339491285650dfe0754407810b18a2171c1c4858505560cb203cc1bf0abe00dc24083950f3e1eac06d83bd0a2e145403c80e9014206040ea926117d1075664285170a2a1bfc6fe86bb08221ca20c0c797037d028603c81bf0abe00dc24083950f4a1fe43d487350f3e1dc41f180a10c86195407387e1054a198c0ea910a814303a40df855f006e12041ca87a50ff21e7c3d5871301b60ef4642810b07be1bfc2db81810cc6149c3cd841100130f2c00483a680f306fc2af803709020e543d4875703ea028413a807903ee0606074818083ef06fc2af803709020e543d287f901b6198c44186f683031aac3b1407983ee06fc2af803709020e543d287f90f521cd43cf87710afa3214321865501ce2efc3f082cf054a198c0ea835b0432060488482d100f21e22074c1bf0abe00dc24083950f3e1f2432093190f0203a213ac0a1037e157c01b8481072a1e943fc87a90e6a1e7c3b880db077a32143c5879b05061ee41c482cb1f161bfc1ef810b8e9a318a050c1bf0abe00dc24083950f4620243d4872301b6164c64283e300f63e9413a86210c56028206dc0db24c2489c1e18c85037e00dc648879d22b61e8c40485550216344c5fc8bcd0c463e92085cc910f1e19fc06d9227190a06fc01b8c910f3a456c3d087150aaa042c2ce92fd0c46190c37c40db98fe1ef40df803719221e748ad87a310121e8438a8555021615f41be87c10f861674319875103ee08e461e87030bc6036c61f46338f7a1f043e186ef0dba3214319879d0a322fb23e1cc85037e00dc648879d22b61e8438a879f0e26042c2be86230b3630f416c87510822344c1d392fd001214a498447c18f7a00fc37786dd190a18cc0df803719221e748ad87a310121e8438a8555021615f411a837d0a32325431185b70bc61674059852f24b6326463d80db0822257a3dec57d046a31fc56187bd037e00dc648879d22b61e943fc8c3f0dee2d7a3decc85037e00dc648879d22b61e7c389810b0afa08e43a88411074e00249848529037e00dc648879d22b61e943fc8b5f19311e760df8c8507c231fc39dc1bf190a0fe41fb922724c22fd22bec1bf006e321439d857d192215548ad91d3072a0f84915848124c233da2bec73b0afa06fc3ce87bf04a21ef239dc7a10e2a1cea3dfcc85037e0f841fb85150a3230f49128c328e7732140df87bd00ea01cc39d861f0b62324408585550b411ef664285170a3234d403889a68f77053c32a47b9989e0f7c62047b5849a40a23cdc1bf0abe1e943fc87a90e6a1e2c6729243193e1e5e321865509864bf22bec1bf0afa1d543d38563006e32147f991d318861e5c5fa83e124c233d23cbc5190a2a48940df8c850882310c24083e119ed1e5612890488f1f06fc2348555102e1ea43d287350ff21e2e0df8481006e04141c683e3191a145421f8f912616124464e4785806640c23c0c4bb25f90e861d0838d078110ae96181be878b145c0938bd0838f015c12590d6837f0f8c64685170a2a146463b83bb0082071c9129073077e120c64881bf19fe33846778cf90cfe126467d41bf885607440df83c501c510ae63b83bf192214644ee842b0edb19fc3a2c9e1174a10c44eb43c58eda0f12373c5a7056910ae1f18c8d18ee01040e3907309060eec2158cec878b1b7463b83e3191a071c1df8c91008241cc24185190a2a489437785170c761d1423f86e719121d4424c89dd00e247bc536859b07891db636e8c77038e0efc37790490c761d120e3cc770776145c1df8c910eda33fc6708cfd038e33e43bfc67f0aa612640058bb4838f31dc1f18c8d179e120c59681c68edb31dc1df86dd0dde18cc64885190eda188c689867f17911db663b83bf0dba1bbc3198c910776145c28c8a6d230a19fc6768d1317ee33dc92889e90857126468543c58a2e145428c8bc717ae10ac1e28cee8ccf1904333476b8a6616ca3b2c3e3191a30d45e78bfa8ec733149218c9a8dd70f8c6468a730dd6337460f8463179e342a375ca7307c6323423a8465181e2f3c66941cd839a1b740df86eb057628da3b0c7fd103d1b9632182cd1f163dfc7a3450f906e0cb20e3c3e3191a1b9436e81bf038e1454287474da48631723a3c0750be9))))) (q (q (q (ReplayFast.packedGroup 6 0x22b645180731fc2392a100c8a30f6e41849438201239a02148e085bd11573b1c41688a300e600ec07080df077a01c40328717234600b40b980e906b20c8441d8e691cce22a6208866a8f6f228c0398fe1115116fe1f0807f8b7e01fc20887b7101d22a66f58e7b04f23ab22e7c5cf04c5225e449889715360d2455648a7803200b20a3c363065a19c40fb8146914b28744fd48a391061f2a450cbe5192609ec612489f8cee052c17982b70f5d227671f8e7104e6398a44dcd391ce209f473147f18fe24bdc80d48999d1e397c32a8daa89e30234133826502e61844278489786820d3c552489596262dc41a48b8e91270d341a9834716f1224611388588fc31f84629488f8e161b0a446cd4504fa3aea35ac57b0d690ac673d8de31cea39e401c83e10f010a3e14782b084d731641358c248f0f37841358e3e82a71e1c0a9827704e2376a442d0051109222e7318d3904ee3782444c1f7058121662f785f1042621623e5c7cb1bc634ec13d8e82910f1c2c2f884f2910b31648638be49103191c1fc83e11a7d21fe2a88e9090fb15749894649a3ea19249648a408c9319248f8487b8392483a43bc5650bf509260e48249053902a601d80a890eb45d47c045d38ba60cb2439cd350cde21c622884a890df049c06d486d8dda072c256486b823600b226ec0a51a9a1372434c0a509b921962818f7a90c700ec043852106ae03ec25544939736124a31ac70b0c69218614585c70e820f1242fc2750161206e00e881a90bb1c2c148863a850b1b5c142431988fe009a06dc31901b5216e28b822a90b319c40c0485780b608c23d1c01d0f451ee605387b890ab3c8c1e048539a5611046af4851839a08c234cc5c30d320cb23d1c0130f45213e7ca867306591f0e3e18b9c909b0ec42c8484b88622e22424c1e11319211e32880fb089e0532422c42f13b520fe1d585f4906f01147f346498c9220da41ed2c51ba120e668d8d2107d6347241bc30316b119d623b847908e63cb2338c6750ce20cb239bc9eb0e6d20c67ec843713bd20ae2988c0a904f3d1414c48238b8e0cb240dc025029920665cd8490902f142c3fac5311fbd1fce148928c8fdb022406947db8fb61a143418f0e8fc707a40d147e182de1f32347c5fb0d1e0cb23efc2bb25951f762b686368fb73b5c33f8ed48fb3270c1a489cc843b1a0410e47d18bda319a3e6c085070a0982047c08f242903ce82d80f30c891f1600c870b093e1b0a3e1cb63060629323e0cb7706922e723dfc019038606ec26581a28f7b19dc0a582750831096e10a83ad01d20d6412d450f8032084428747b9846213441ac80e88f47007c278479f833e0664074479d8f164b1c352428f8c22312401d84f106ca0064761828f02e60d6407c838906761b5c31d479b8bee26642fd4797829a03a23c7c56b0bf51e2e02380ac881700642054789848e437a3c0c5551f1d1dbe0af815904e91d960af815901d11d8e0f880e2856300ec02b850b010a14e415882608817102c19e476184ea02b2158c019005a08cc0b982b107091d76156802c8ea3134407446af8d521abc742474d80a6451239dc2130d8102a600c80a9027a3e8a39ad2f51d591ca66f58d4104ee39ea393c0c3012600b226dc50109b51c5e36c86e90c711c4607c814c8e071dbc51a8a5e8dff2e4c17d8b668047220c14580228df3158467946f78b6e3e62379c08f01160862377cd411bd609b472246eb8b723db211fc2f9042e08fa36ec50109c106a62db81a88d77038c637810301851ace07d802c8d1305dc343c17300591496021815502b609d429280ab032a0742324c2fb06122d92323cd3d1d160f9c7444645842217ea319cf190c574be475183e11d21050e0a181028c433f8c03a8e588b1b488c4e5457d8226048c09c423f847e1d747e043a3854e0e8a2a1c56b0a79149600c827500861054055451982720a7a28bc05f00b603a228ac5531ed508762a9821c895f1204220444b8abe423a215c4810fc2400c62d441381a240fa204c08d01d10f8e189844a840f05dc07440618aba081a000c00100c10f7e00091488797000434343c580021a22147c001051d0e9e000913e874b000492a43a18002191a1c8c00126f1003e000800e83d700040f542d180023b62167c00118390a8e00084ae84eb0004630425b80023d2210cc0011f2d07de000864883eb00048c641d58002104a07dc00101f5074e000840883a3000484541ad800206b20e6c0010b1906fe0008d0881e30004078418180021bca074c00103a5036e57e8af88147021c2a192148143028425f84b915ed028650384b1141101e62a987610cc1002656286b280030f8c64681bf071a321403c8009012a00cc00083bd01b6028c2ea80e917f630c45e7828301423fcc61987110f3e0f7c0e38f7504b6308a074c0790012220c00040a381b601e40048001077a06fc1f18c8d01462f3c0748d0519d630f4231849904a20af465c8d13039a1a0c1e240e981b6146403c800900020ef40df8c8507f200cc28a922501d20284618876518660e4424c807d08221e7c38987ab074a14941e5410b8d0640c2074c07900120004051803d04a240a206dc1bf190a00241fc80db181a09dc63940db837e0e34375400980f206fc00480db17e62f7a06dc45f00f20f8c6468515104e300a050c079037e118c3b2400997ce) (q (ReplayFast.packedGroup 6 0x1d66555830115291c9e713823b1d01175e7358e6507f234e2249c493058d15261ab84aa8a7b0dc42e944f983c22902278d19309e10e8607d83a089e31d6427b84f91575004637d80110a39027e038809e86ff17c4385837f04263e5204fc073013d10fe3858215075a07fc4484181909e0602208c3630e16216431c4397969a0d1458c43678ed22852071c36301c6064e0f5885e813f064c04f9146832701c40c942019b0208e46c14193832608043858363052218ec31c83670b52152442c43678e16027c31d86391ebe16a42f788e90986219a100c2010db6064c93f820103260d9c0a592950c1e182c7ae83970c5e0efc31991ee872f08043088235265a183c306860b0c6e00641cb85fa86cf08043088235265a183c30686e90326210c17a820306e216b41cb40a7814a029c01642b1966212dc59542299bc6303473a42018326080404f83bd0545080631b8c2b220600641428637032608d4035836721be430c96384f108223b0c11a90df218618dc0c9828500d64b1c27884110452027c00c806506c603140f5830b0f36407c31b856b0c6e2ff4012929500d618dc561931702621f3c04f8201251e45e41e085d7087e06bc92782b084533b1c82791df04520cea1b3c63706ce440c03580650f9e064c1b1809f072e14f494a8c6f10864dbc17a832d1e560aa42e28726872f01ac03287cf03260d8c04f83970a7b038406f88b910be052c3d843978c6e15ac29882350f8e2b0c830806b00ca027c3e78193252a31bc9b782f504c60ae41548fa1005a030c049922507820edc87892f322a62c521b3c09f0f5a1ec20c9cff50326027c50a84c31645064e29e823506ce0c84407809f04024d0c8f383970b521c2c7f88fb903260dfa1cbc7b7072d203e38582351332340c3e3453d813e1edc11a87b123ce4d0c1cb8ff1018a41847919007101e16b42d4853d222a1c5c256480fa00e03147f88637078230ac2a147c7846a18dc561811c8f6f0c1417c8a108f5f2a3c1a88b4c8f0f0d0c58d46798d2a223a1cbcfc10f223f5c1cb84c30cf2283a1cbcb07161e085c1cb476994460d14509472395120d445a24711822e04a40164679943222d4508466d8cda37e46ec823b1c0119b6461823d046e38ea2dfc321054731343d8428f851e0a8c2588b42851f0a3c59e45a18246044c016454783821c4416882c689bb12dc567443da63a2c8c17c8b0e86170c2c591830514410c2e183830b14290e5e5839065166d0ac65918b4d151e2d1c1cb8546839b0eb40e642a3897a0a3e25b8b38850f19b43d74201813e1ec2050ca17165612ec598409f840201cc561828f050e1c2c7fa8019040201cc038809f04d6028431785a910b20ac2050c85d050d027e14790c3013e0804050862f077e071c1de80c718220a8a158c83b06421e1a143c287051e430c0e3809f04020efc06f80e1007618bc31885651fea01942d483bd018e3044151826b00321b1c2fd85c3074a3ed444b84dd03d619e2151ce411cea39ec7138e770b7e39e2143c287051f027c07082010ed20a3c830428780ca430c45880a1013e0a1401d8ff5050e3ed444b4287814209ac0328071013e1f3c06f80e100763fd400c8073014a22e426880e90f6e20ec3c340a1a606430c03288b11bc6155c04f8e7b0f9e080430f8e2721e215ec2d087fb0e2602846588e771822203c73c40a19bc6155c30f85a110061e9c638806500e2027c06f80e1003201cc1dd8e750562218c01c914308be028204fc09f0e1608044428ff5003201cc038885d0c5e16a442c8286813f08040a985c710ee027a143c3211076222a04fc20102a6171c2fd856b0782080461581530b8e17ec3e7828518de4a54035806500e2027c4428ff5003201cc14382a31cb203140f5889708230cec12f822885470804830936f220d027e100809f0e1634ec442801900e239ec94a84110c5e0efc2d483bd1cea0dfc15183f923dd104642e809f9bc634ec018820102a6171c2fd8c2b0a9e15ac2b28e751a76187c06a87cf1cf64a541fc91d30f521e8439187c7087a103c2f68e7900fa104404f8e7702fe476c947851b1cfd230e71b82391da923060e0809306b122fe26882d0917b0d041a68a9c9173029405388b891774cec1db4335866a03f415a48b986c60d6401680e901fa0bd2146c175269102fe05f828c916f0b1c8c782b48f2f38bc7548e471d3e3a342df8e9683a307443cb48b5842e4192459c2a724d122c61008073045e437c702863a915f00741db45e78aaa179c1c748718ce616420a2c14510e12136339884c915b184499646259a9237d41368e4c850f08042b580730c4a0a1c81a8321115a34e408e809116fe482a456c20100e60a1c81a9061051522ae9208d22915337ac71582371cd5228e0d787b88403080431b482d81e203ec24847b9a4262eb23dbc359027a0c8213ccc4d23dd08061de8cb104020efc03988a31fc218cc2f68e4a8403080474d8cb1077e080403988a31fc237cc756861f01aa3a4465287a10f8e10f42088ea304f217b486142798b7a22b2100c3bd040216a403987b7196217b410088a3010a4bfc31c870b04f201cc7f08deb105a08541d681ff0b52038406f81c70f4622ac45487b9112d09e610085a900e609e43dbd0c321bd09e665885ed040209e43db88a999620e240388c4d1cee22a473c42018402) (ReplayFast.packedGroup 6 0x15c8d89035018a14bc90b829a8323064436ac6d520021b54020807700a6015c02a83a501520474391883b15de2bc450289a51cd612ec2198aed0c5a2ba2391c04100ee015c75293208dab0e9455f8e6515861ac66f0888b19b50e9605483a50cef45bc97746579d1e30346f8464d802e40ea323c9d50b36275a260cb7d15c6166c56f40ff9cb2163c07f4279877609e21d2c32103220e921c5cb2f1596166c5984191815217e41488ac3241647bc9718c4d077647bc69287ad0e520e2c513859b09823a3c6f88d4503223a021d2c3a50641177e90b8152874b02a40a185f915860d8c8f792e3189a19dc0a583bb0bbe4bcc3dc92df074a054c98b936f04cd177e82b85de8c7b124416381010cae1172310c7b10e6e34d48f7809b1155177e0a1803d00ee128415c90d08b1706e40d145438032150a2b1c34d0bbd06de18981b689eb006427a44a58b16129229ec58f0c4110ae01b842a8a6b13f435842ff89020bfa26bd1af0a69116e019872a82d315040b4436b80320daa11bc23718d90cd632683348833135c241853107ba0094299845a87a701bc03488a6867f17c42f780190659073610a81cc862f11b4535400b8aa6002a10cd289083102a604f81431f66008c3e780a91586027c0a18019062e0eec02080772346014c8a080571f024854145809f045208641364317813e050c011833f2206183c95f81df0c224aec45680a91586054c136cacb13623b3c59342198dde08644d3924104da0c5a19fc3d301522b0c04f8143067e184495d853c867f158c1e9833f0642008c3e780a91586027c0a1863d051614f231ec875054e209a2b1c33f01522b0c04f9057262914f60ef83ec882b10542188ba50986293a20ac98f0986275a208c84b138d0f4e01180a9013e050c90a860f228218ec03b803d20162b642fa433f80461f3c0548ac3013e050c00c833f008201dc02a8057023a1eda19fc02301522b0c04f8143067e440c30788ad257e04740ef920a867f008c0548ac3013e050c1e0805900ee00f40a381df157e222c9714147a42a2b6441f4023813e050c7d98023077e0ef42d480a91586051c19f83d30b8e0fb60a992e287a70d7c317801910ee0dfc8f7433f813e050c05483bd077e008c0a3833f242a077a19fd03f037644620a3c5a90c5e159400c8321082217ec2e281df04f1008e04f81431f660dcc04f83bf077a16a4054862f0aca050c00c8147157e008c13c838918da47bc1bf85fb0b8e0322011c3bd0b5218bc2b286310032485485a85c5207e104c28081cf004606043d841478b5218bc2b286310032077c90a85c50826051c41d85d68617130c5d642299a6a1cdc21b92e48433379c6eb88b11bd1077e44086471d3a0fb46a040c99a96399c7358e691c4a01fc71f40a9813e0064064870b1f0e18e47dc86f103be01b403382290152057c0ac8891074e13448bd40a981921c2c7dc863904524a1c31b83bd0e2e077c8968067013e00642d68371115a1bc444183bf238a43840548083010e020410c86331f9e0c2a114c637077a1c5c0ef912d11060efc42e87cb0561050e00a90368193027c0ef806d01920cfc31b8143038e03241de871703be44b4033806d11060efc2d685a9238a027c87083d30152020c043853d1c9608a4093828e81530064054917a87a70064042863d01531054054433f82be056444880ac861708a44ff8028845315041478169067e1b520a1c0c903be01b404f86112175032631b83bd0e2e077c896806700da220c1df80190f9603240e381430b7a0c2c0ae815f09ea446442e828f08be08a41e984b709bb1ebc59143d38e462c82185c7170c3e0dcc42e830a8287319c15840c98c6e220c3e583bd0e2e077c896806d077e16a48e280191f72104c26e90a70fde070c06483d307120cf42b1815d05b61f8c0a182b118ce46641ec8e51051d158e43d80f521cd137631b83bd0826220c3e58717225a0efc2b1430b9c2e4384185843d09ba2b423e8c0d301d11e8e6f28e9104f634f23b4cd811b5a09ec68b45638fa20ac20efc09f03be0fd601d91eb00ed077e31b8883077e0ef438b87cb03be0fd4464911887eb187c141885d0b7e0c2e6f08d391ce239942b18e3e85070c2c4d641df8c6e220c3e583bf077a1c5c0ef85bd18ce0a0c5988a1709762cac62684ad064206e488c41df8c6e220c3e583bf077a16b42d4809f0c22077c7dc84130f461bd403b8015007a0fd42a082670b7e220c4df43f5a096319c4d88b271596285c58e843107e9158e2b18ca510523e92141cc670e2e0a0c387837903721da2465c7b1200e479a464c1b9095a1ec2141cc67157e0a0a461c8c307ee4922461cee507c23baa45ccb9f0862274233ac6751b910a0e69c8e6b1cca399c73882831cd122d66f38de91bae37ac458c07f1bb5224695e827510331b7c31c453d803214f236ac81905890c0636a8b5d06022e521e2c089078915f62be887a90cf124424a850508b91c0638086fb1739218e178928906b10ca601680c30651217642e8d47216e350242ec85d1d161014756485d87fe0fe474848599cca30346f0480f901e39aa427c48308b1210e214866a89b3144c28884d90921128694484a0901f39c41fb8e648f8f2be456d8ae48f6f34d433791a309560ecc87440fd81fa03a211bc3ad046e30923cdcba7096e2eb23b4c4ad23dd))) (q (q (ReplayFast.packedGroup 6 0x20e00c832106c6015401d91d90162217c2908083010a0b740a583370cb618cc3358f1f09823aec1398e488cd739ec7a684ac820f392c083465ba0920b1a13cc09f04f217e2052c05501be038401d80a50cb618b400c802d09a203a407c82c28cb70c841b1801903d5192e42682128c5b0d8c41d8c6c8c5304742208de08b2318342c8462180aa00ec46845f387ea0152202c839107a0fcc2028dbc89d731542a090848977166c52c44ad94ae2ecc25d8bba8807100c69e86291d19100e25684010806351a256ceb7080a350a22dc45b1c7d0f56275865a85a73f643d689d4854710dc21a89a885173a2c6f58eaf21da369213bc2391c6903061698e22815303d496b406b931e10ec52b4055815201ac1458055045102a680080c080ab0a2c06083bb077e01ac054805505fe385c7f6843504ed015602a828b01820eec17f8e1705460a6a17fc8d70b7908a611482ff095a351a17fc3ff07ca34fa114cd411d3a0fcc75640558182010403b805300ae01540a1801905160eec1df806b015217cc114900126a6047417f8d350f6e18b41ea8ea509521b6437083d91076120c360901d0012192a114c06b01820eec1df80a90516010403b805500ae014c2f98143200208a2256c3e71d4508a6114862d0c4108a69a9801904520f5462684a9095a0f6419084830db21b8432585c920f600222f9c56f07322f5433785f525ca18b47ec428b8182400414545e7944e10d42f345458e6e10e453643298a724b1c86f428b81820eec054856b0cd64a5403283bf0516010490b85f70be614e42a285c521be0ca408e88728cd70304020807700a6015c1dd83bf0ad60a2c054811d2502485c21287ef04ed179e2148bc48b7f0a5480c428b81520a2c3ad80c107760a2c054856b0fe64d2c1908c4d242e16fc536866b0ddd0a2e060806b07760efc2b59353008202a403b805500ae0a2c2b585f90bee08a434885c9090612a2145c321189a08a2060c5e7018221d42f38ac305151936436818085170a2c2f3c85d00d50a2e054806b0182077c14585d701221932145c5f903be175c90a90b50bce0a2c326c1530505179e143904f054e4c12148d21d0ca1060e91e85f4828f4d5490640c1830601ac42e81df0b8a051c0608762828f060c035885d03be050c85a80a90bf219dc84b870d0d26051c362850320790a1e9bd918884f30a441c84183830601ac561885c830701ac42e8279064201ac05485f903060ae41488c6f03be48c42e280c1203e3df40a982870f61060e2fc829106c64c5c76481830bce44420c1c5f906c616f40a981830bcf0b1c16f839084f301ac13c885c83074bcc24a818303562a1a13cc0a90cee0c840a1864d003209e4016805900ae3134310427980d600f40a181478782051c0ef40a182a6479a035c06b077e028490582790bce400408e45e78082015c36a807685ff39c469c8e6b1cde399c5b58de081930bfc11d80c885ff36ac75e8151113103267118e291b060bfc71a406b80d60324441884a8193028406480a9078201642f386b1007e457c03b46b18d6222d4342915f2305179e05080c90bcd0c165138b91060a11fa035c8d511a601ac05080c901523f9443b88da8bcf21dc7388e651cd639bc45688b10c46149c2f348db957e2eec46cce711cd6188c73748d7a31217b2469c0c911a61ac406480a90f961aea46ac0c901422afc50148d3807e220c468d34100ed233622f84ce90ab188c391cd7b1be51aee14a8b2e8d631cd4323465787122152328d20d26aa47ea083c38b142e2a0c32b81071b55028606480a120021ac20f8c6e90dc6194421640a18142212c01f82bd1fca0adc00c83c100b201dc7fd8c6f252a07c43b18fa10e461aea425c0c90d631f2c97140a18642028401f82bd1fca0adc42580c905962dec05486b081430c8406487cb119a0ef462680a0919b02a446648cf9be6336c74846b18d62188c69248cd871622d2464cb491682287a45ace3d04d11dae29d876a88a7114c26d48b19a7239cc73288ad0f0922464e8843b1755173644885cc915b42bc739489188ea11c4746488b953e2b041a28aa8910338bc75a82391bdd16062c08e8e8e471c8c06146b18d6239ea425c84b1d0119ae217866a8e4746640c18ab9037f130c4fb40c9819206fc7fd872290ef3974737867f1ce521d60548874837f02a406481bf10eb4cdc2fc484b9a8a36ac0c2842b9d1e397c75e842b1b5520a655e843113411fbe88f8af30876447a3d7c42d0849191e6f58cdb1d150fb66f18c431ce909de37792e5228d06fe064831107da2b0c06480a9028606fa136caef087626920dfc5c705162ff42fc92ef0d2a1c340df916704da1ca44d3864721e2351413b8df087db2b0c1f646b19a8236940c286b08c8f460c4d386470b361eb62188ba28be74b1c86482910be51d763ae8bfc8e572adc2cd8ab88e4702a42fc46b19d16396c757842b1b49160e45a8cdb1d0e3a247148e8b00fe390a2c0ce29047237921d2c42b1bbd0bce5d68aeb0b362eaa134ce8f19b637c20c8c4bb174d032656183a503220efc064883b0d623992064c0a9032241d42c285830b020efc9ba8565250a0e9417982ef03924a54153829d084a050c1348abf07b6032236ad2951ec247ba0c8cac303210a6e8d980572362031414d41918daa0e9405481910e4604749054723a366) (ReplayFast.packedGroup 6 0x3e607c82ce885f42f416340d98db203621dac42f133d0d5e1da8870833b194c2554197833a065c074409381260d5a35ac67f261d1ac610986c48d0f3bcc4d18dfe8c970b5c2b085571e61063e371864a830f061c0c7466f828212ac32dc6d90cb519ae7c685f4831f063c79684631e7d19962cd86268cbf004c9a2465b8dc21ba40c0435d86ba4d72329c6e10dd21bb40c046298b8a4d22310c315004516362c68b9a8be742d428691108ba702bc094819b0ec1138e28084e28b1714a42f145898c8201e2180c3010f8d160e45e8b17154d15c63ac830705f22a622a3c1e50ca5151605b91288a47084c3614001800203a4044802c88130224204425996a609645c1450b836a22ba17dcb6905f62e52260c30306122d7225ace851d061aa473f429181220a4209bc137152a27d41818aaa895b13ec008447f8c1e4cea221c1c9118110f64d789b706122622045c08b01d110ae09c80e888232a0404c89ae87af2f0c91183d687c31f641a783e087eb2c9c21889b087c327341a089c4872722547ea437587260dd43c0437994e212dc53c42eb85d629341a48a3886ef1ee425f84bd14b10da65c684c314810d2e1608c2f05910ce60b58410866f184426b432991863b7c2c48eda863301248144311887a2b1a185c3f31dc50c162b3839e85470504626931b046109b6151826c85e7049c936429f8c36034414f40fb81f647ba175c34f068228fa172ce911cea09f469e42e39b36399473986551ca50a6e07c82b485131994291865e84f304bc435426f812e2ffa134c42d083d07ae21d89aa838f0ce419d825f0d0d064e0c9888b172e0d2c5b941a9a0da1b120c9c88b06a20d0c5c1416b886e10a44e440fb886e1cda078cb4f137503ae6ff86b51c71038e078842f0876278a070ca01163d037e33f86b4818f0fc48f740c5967e2c7c1a88a868107062c0c28dc280cb0aac1634055948e12dc52540298382162a013c4232539008e02a802301c20fd2011c08300aa0fd4032802700464dd406280df01f60ef41df803b01d6142c9ba92ef018a4dc47f0816b0052038c04383db016245440634029864220ec456880f005221620b5cc4d03d602c404386330969037e0e180df079503ae041802700aa008c062937126ea3f8401d909320fa3f9c13380b100ca037c07581f510d2151a062c35f06c6031207dc0550be6037c01383bd00464dc403283bf105a1484041803b005a02149ba92ef1fc2038e3198e4b0b050316190862c8107009c02a802326e23f8401d80570712071c03b80c501c60b8417382c0804f009c04180fb00aa17cc06f80e100ca0eec01d801920023fec0c9809f02d5064e1af80a7022e03e4163416b8bf2400463280b1084202140b58319228d05ae2fc92e502d6215475d92fb1d420f94971416b944e130c8c24027810607fc07d835f00aa17cc070806502d60de499386d90326015406f83bb2002038401d8c4d014a009c01680f910c5009e04f80851a6a1ec453692fb004e00a43118f4a82d703ec1af80550be6037c0708065007605ac0c9cf3d236103ee02a85f301be020c1dd819301f6027c800811d035220ec7378e6b1cce389413782691ce109be3118cdf14161fec24b844284d3028c210847e83533134800811d1a6903ee0ff81930c5a01542f980df01c2019404f808300764004134883b23620a6c81a8e6f1bc20a1c04285390ae6155c016879d04ce3d7407d80f91ce20c8c7348e6d0352394a134c0550be6037c04183bb03fe019401d81930c5a07ac6328421189a400404f80b1010a09a43d88027060a00a2134c09f0ad60ca42fb41938326020c1dd8321189a01542f980df00ca09a463284210642313480091ef1a6a210c972426986420d8c02a80df00760b8c0f5419386420d8c02a85f301be0384032803b02d707fc1708192826315148f740f193de10c45e5408382d61884032808304d2457c41d805501be03846368e6503aa0a6c00c805501c2037c63680f103aa39ac737809f0076029c29081311cd2117c1f086290716412444e416b8c4209a48af826904de015431080e101be0d8c1348065013e00ec0f583370c42015401d80e101be020c1b180f100ca00b413a852104d21ef482482c105d605aa134c08300aa188406f80e100ca027c01d82bd05720064134832106be3cf47fd837703aa03c48d886d90dae1b6c053802d0a4204c413a881b108e17e442685710ba509a60418019057a015431080df01c2019404f803b06c60754078802d0a4209d40a582e502d618cc134416b84f206bc8f740fd88522cd2041c621010603f48af410781f200b207ec62100aa0194041835f1e7a3fec18880e1014a03f43a48531056e006406f809f0076041c01280fb23b20da40bf816b08560bcc31983dd0a0a17d2083c35f00aa0384032803b014e00b4290885f103618cc25184911d660c2c14440fd803246c402a80df01c200ec07e802523b203e41b487e11c961ec207ec01900aa027c01d80a7005a14840428633020d03e607c80fc85e73acc24882f28947128c1e040a5813e17e2041c62100ca015404f80a5010612b400c8055007647640588521010a18cc55f8e6f113a0e2a256d04905910cde31680550076476442f91e50a42052c31984ad157e2362041c62100ca029402a80e1013e020a134ce4b04d2233c32386231191)) (q (ReplayFast.packedGroup 6 0x62e0eb90e282f34014430416583fe096a0b1c55f070d05363938e628297221c31b4137855e071a097c45926da163208cc9e508762112082c4c313e1026604c83530fb503ce1848b5a81bb0ebc4074093838207240494099905210ec1da8828811b04ac08c802c800317e4203800100ea19dc046856b2002485c17982c9058e0c543a086bb02a60a547558eaf1cf635046d2867f030a2a3a046c00100ea19dc561808d024e057443b91831d9639ac7558deb047a2be2046cac30bf231e420382c9058e0c5439e80df05160b4c802828710c1022624880a923a22e6c2dd82070059000663c84070bf200642178001063219dc423856b009649b431485f7242e04b408d870d0b8a02bc216815305a60a0c1f840278cce37aa000c5f9215a10bc63c8019000215b4976820f0b8a009c057808924da197c9538bd909c617cc1bb4089885e000401380af0ada0aec90b80f325da171415e820f020a31e420385f90032046c21682d30112023406e809902c6444432485831da5026605786a109161ac42728503026e262c32487030132431481981650e09022600c85f9080e1714217811b085a0b4c05792172132121c06c934705e219c404440dd811a30e46a592e2811b110c7ce82ed048a4a72013c56d25da171415e820f0bf21a842038019025a045c7ab926d085a410c16991e70cd6009c0d081871145009e35885d31316192438184e501360372000c1af015e10bc2fc801900020364013856b009649b424385f7242e17140a984ab0f6102267698d4f1dc63ba42648ee6804f00040d780af085e0064013865f254e1fcc2fc85c5216a00f429587d0804f17e400080d9035e07cc0578235085e04bc08d848b004e052c0a99005242e15941e0805907a6022404682d1094603a20a5cc79080e17e400c83e302961174349817909c23f241e8929c804f117c05782950d821a1c42987b125c615340c54001835e02bc21780190002197c953850d23ce009c0a98bfd0a561a6a013d2571f92485441f83c0800310bc92b84e5035e07cc05785f90baa117c097811b090a1044013800105ee0ae4123815310d60a4421184d703be0b4c2ff8368800317e435e842f24ae101c00c8cb705820d2c0a992170b8e0cc42b283c100b200041b7814d094a0e42013cc7906263e3416082a70c8e054c90b91070aca009a323d01f02a510460578235052a214c3d892e308223e348418a00835f10bc2fc8129025a045c93686472662479c43988750572091c93b8f4502a6443c0d7837690eb31e420385f905820d2c8369023242e15941e0805906de4ab2439c5f901b204b40a585f48c8f10bc096926d0bf2141c0d091e702a6191c1bb48718b063c7a178c44305e1174e88886490d61052e2fc83630626161c95a814b220e174c0a9418b831613a4545486b8b8e4a5c883483b825a20fa323d20d03bd10be21780228aff3c7445b442f8afe0934217856b0bee171490b857f06360c4c17b85f9080e0b1c35d874102a60a541f8ce9d25c635041f88a01082110be2bf824d0afe0c4c20385f9058e091c14592170aca10bc8b382d301bd10be2fc84070afe0c4c163828b242e15940378fe70782441c2de92f3055a191c0ef82d311220eac967842e85171d040a9829505151d065f880af20460ad2323c7290c8d1aee1639023056a20ec5f8839f0a1206aa14ac2950d7515fe1648ac30592220c164857f099e117c11a856d0bee17142fc86a1080e006482383bb04d20b4c43b8eab1cd63abc7158863245e0a222bfc2c9110617e43508877230615fc73546b19dce3bb47718edb19ce353a314c56b21321ac2149c2930e81022e314808b216921a60ac806d0ec10a5614a84371369161e10f8ea48723161c1c848638d021452206c139081a3df242fc649086e262a42cc4e914e92156036884b80ce00b2423c3c100b2415234cd07705110cf634c833c8ce319244c58137086e026427e8d78893b04fc338849c9087139488840999316026409b416596ae059c0b282fd16e920f61d884a69077005c02592d48957152487984aa833b063c0e591d1033920e65f18ea690633c1c33f8f0882070094081845507b908b679186cb0459033e2118e59019d10b62dd842d1ef1119e23384791e15037e6d28eaf1bd63aac06f8e2a87cf0f9c03f482d85a6320a40dcf6f1a891fb62248424818f3aa474e80c71a811f1e740867f1d0913260c584c88c97192c16b8e0b0aa63822359c019078a1fb435943699a4a1f1c1b4480f8b761092376c45f0dd9138e0ba84e28fe744441bb47efa54e2f642a446559d1e36ac75e86551cbd148600c8beb0a411f8623a8c7480e701cc3ecc07100451f461468f7a86d7122c3e8845c85670dac15987b88ccf3abc74586671d4d1e763ec879d14551f662618b548fa34b3424a47c783ce2ef23dec12d0be9191e0ef86468f7304e414b4493960613fc53f442f8926434c21747b79bae32ec71447ad825222fa0c7c18f03011e7625b84c314511e0664b865518d11d8e7f1829c8eb7429490686ca8eb319fc32e43a9892e0ea23a4c42305a51c163828f848ddb0b1c2c68eb2845f061469740cf8842107c067822e8dc3145c17087d085a720c4169442782723df2116ce59045608b402d84268b77032c2dd46d5a3720a22360cf2113463852329c425019642d20b4c2b902d1) (ReplayFast.packedGroup 6 0xcb632d84a6839712a436285fa825f027c0958023077a220c2d481cb065a171c2f7833121be04ba16bc74506720c1c4d3412f8b8e171416082c9207204bc08f843b268e0b5a196c6310c5e159400c8889065912a62e1868e8397072c1de886c839716c404f81cb077e02820e5c35f039606f43168161110608dc437444b8902112a246c567232d11ce0c28104831311cc0c4810888b7188c2a886a907f6162c38d4439835e1cf21e3c3c72299109e1278fe087df067c3cf815907bd050e3b78142879f3e24084436f80fa32ac895911286974d5c2fa4333a2da18d20bbcdd302ee370c1f78dbc856736cc1f58db0844339c469c845b1cc906a601891e1035105ce1a582c1055a0ccc1b74157807a0582044c09f011100a60ab8028826f15b409b92a1104d04de01f856d0566171c09b86110bed04de2b682b30b8e40a426b8173095240b432240bb8ada00648248045084e0f3c76185c7010a1a5409b80bb015904de1108223026e0cb2213c0450ada109c62485f9013e02b2213c61125190f3e022856d0d9e2fc49508426820b14ac28689f100e2265c1e78a8d0872123428689f1020a2a0454783070a0912367358a8f0a1a27c40388997020a2a040f183cf151a0bdc97587990fd61c1c27c84b7091a2a245428141075618245418c0715150f3e27c83cf14f6143403a89f0879f14b40828a810a1a27c403889970e120f3c24680b5150a2a3c25b9351151114b60828a81060e2a3a082ca8f1506143408289f08a572a1c25e8a8e8a43053c011450d89862a3a21cc4391505141603a8a7a89f313e45414105820a01c42828caf152104165469377020914164cb84fb0df613e40f2851d0fd220542ed851f0da20044350861f0bf22a3c31386650d0229ec18d8e7089f310d421b8a8d013e265a0f3c1e709f10dfe2ac87730eea1dc4404852d103a178c129c5950cb9082612984a2835300c410440d383520b1a029c05301a5096e12d837e89db02bc09684e3a29a04aa26cc071013e0ddc21a8bd48957120c1cf44a9804a0ab45fe44a58d5a1abc75f44439d6e1aac75c442f9cfa3a0c73b8e810efe3a12209cb11164904ee09d921087b310a45e0436b8aba3ebc680406383fe018c016433d80320cf209ec13d02c10d6670d887f1e621564797433b89da305219bc51106d50bd62af87188563155c2a985511c390a6643e8df30aa237c207ecb8b086a03f210bc1e70531067600c83590dc20bd2044c12b094a0cec1de808901531c5c8964089894a049c04481e902560cec441842f231e05fc0a7845f0152407c63382b11fd61da438e87a28153129418a8127092202240f4812b063e3fa4282833b110610bc8c78b9b00da0ef432b817f08be02a41b286110886104c1ec8c6705622b243a2816985e60e42054c12b10ba3fac3f8819d161a2c1410b87b68113129409384911fd204ac00c86370b5216b4044844d0a221c2c291408982561294093831f1fd2124431b83150032220c0af815900ce01b4163808902d24744054863d066e1aca252c12b0c6e10ae2d88022867704ac31b433789b2466421542d780121e5a0bbc40107d63732095c001014305dc11a8253048e0934095861f09c61f3c142806f00d201d400c82d70b9a4bcc15c87ef0342134408b833b066e441c05044458c1a213216bc64b092e0b5c25484a5088a0eac33f89e6888b12a42558e87088a38a2271c61f025605dc126824704a608d422f83c107560b5c22f823509521db425244e1a17237c2264c02508a2152216bceab1c563a2c6f5857b05ae453c89e44ab85ae11046f384451bad12a66f884411d1d129674984411be911162228d10825704ac3a3817686af21ac0a9412b82ee094c034812b06ae1294000435782ee094c1e0412b8bf205dc189806904a60f04766824d048e01d43d88c2b0d8e47bc3b1812b0c7a0d5c0a9412b825616f40ef449f815e067c3b0426b84d631c21d8c555071d04ae0578bf11fce04ac43343a5a09e0b4a1abc019015e1a7c45d808c85330794424419d833a37946cf8b851cad067622083a51be9064e8538857053105de00081770be217bc3858019033a16a4317849f067e2b0c25183bd00461934033806d085e2b0c163819302d20a3a0cec1af0cae2b0c1ab83c102ee17c42f7870b00320b1c25483b1033a458c378866f004512a61e0805902ee12963858ecd0c7505de0bb84a382ba008a221c025078a14620bbc1af088605dc1904193958600641038153078a1d720bbc06d00ce057c56182c7035e10bc61586c70afe064c012930d056a05e40bb840a8327006401682ad0202064a221c31d004502a6248850302d202a422e443b824e047c289442f82be025489c8868874b11041d28d80885b004c00f80dc882328c452143f19bd635047578e6b1d2a1584018868304121d3c38a83bf24023aaa1ebcecb0c390f4e7ce85f4876b3aac6f5823d1cd50e4625b89d28467095403481cd04650e1e065903e870708f46f1436981f63aa21abc15d108d035e0f190cd01ad0cc62be90a683273acc24884f10326144c73f4319885210dc4ed42f3886212dc5d042f1886e0e0a049c093095103ce07986fe85db08ec4314293a1121482145c5ed07ad06de00c81b684e709cc33442838ce620f212dc61706ad091637e8f5a840f221445041c78b960a4a0d7c3130c41)))) (q (q (q (ReplayFast.packedGroup 6 0xb6635585590b724d8c403800d9eea1dc400642c59b6e373c6ca83250dd50036321800c828f003c15e81b902c6051c118c56f02ef09347ef41478baa1b246d786ab02ee2cca007c2bd1b5e06e42ea82b7001e133c0a3823105b21b2423e82c485b30b6412687f523b90b6615b81470462003c26782bd1b5e06e40b182d91d6609ca16cc4cf1b5e362c6c78d9107ee11a459442c58d5609cc5d78d930802362a118c2bd056e003c0b18daf03721aac118429788ea36ba118c1471b12133c6d88daf0ab236d41fb9363101a1e9c23a84cf1b6236d41fb8daf0ab20e3a007c45f03720af46d782b7028e003c6cc41478ba2051c60541ff828602b20dcc2bd1b39058e15e8d9d049a0af46d7827d1a2e3f847ef800b1b550266170885a809f16bc162401d809e184430d81bb003a227c14b813703d201c494f900103de057c441887710ba27b44ff8e6a803b013c374912d0766184430d86e30db607a40f781bd00e2214400e88b3062a18542b6856922da0262027c1bb053a00fc0f48071037241440f790291fca40d418a8f9d054e18dc43b918318bd007629d8fb10461003e1398d868017002c6cf854f08ea003c2b68dad003a20943d3838f07ee369200ec00f0ada36b433f800b1b3e11d41d0400f8cfe002c6cf84751b0244f43d0871505b2003c6c1400b8a5e15bc6c0800b047a08e46cd84391b05002e2b58dad1b5e19fc6d286230b2618dc5dd839d1b5e15ac6d6800b1b4a19fc29b853107f6188c1ff83e51b52044468b8da30ff647740438fcd0f92369c01684c708ca03949af400b873236bc2b58dad0a6200740058da1075e36941ed83e51b45002e00f804f0cfe14cc2a78579001648046d387fb20561c4c1d4400f801e360401c838d25e644f43d4875724ce366c12383c6801f0e342c981630cfe367415b82430046469c02b81ff0782195c72c82e7054e003c5514163871a19fc6cc92f302c60b2c82f43c7871a008c2c980711b0200e489e87a90eae499c6cd812b1b5a36ac011814f1b5e156402b83c71b3e0eec6d08da50af20a8c311867f0b3a200c40087ff0faa1fe4404901308b6369c6d4848308b246d46cc43c79b0244f43d48757078e3e7c68b43c7a27a008c01c87a90eae499c6cd815f02b201c4600803b0ec10e8614486ab1b390e1620c8483073e005400b84ea8707047c8f340fd81fa027c1fa433f867e0f9475543758a12141c4e5433f867e3cda12ec7530ff21d5401a864104ba10ea19fc3e51d4105e60398178857f0afc24e4021802e1322009c02100250cbe0398fe681bb15441ba401380260372196c01908190bbe2a98758858b0064291409d83b613f404e8fd12651099e31d812f0c71099620482648493098c133824908110286305809f0f1e0282157c43507b1096e11a802284b3398c1c18e8083ab15ac61d41d3a2ce163c8c441d1835e0b12051c01904b5023e04786bd014601a404f812b0e1604bc0e88255058208540e683ad067e07dc8eb8611256d074605181d109221c2c00c85f1025e0aec20d863a83a3023c28180a30bde027c2f8812b025e121416482c30486458c2229228811f028c245809f025601d404740a38146495c99880c683971d141fa80e389c219fc31240c7825e4232051c39b0be21c2c09780a309560a1436240a3814601d42f7812f0be2027c385801909e618ec97886f1048e0adc1dd80df065a03ea051c075073617c407184ab011f04bc2f8809f0032028c3858ff909e621dc04792250e8a113c06340e3825e17c404f80190e16123c284837305863fe427988770e8a0abc5518e7a8147141404f80af014604b404f80af0a121252051c09f008e028c3b080af0a120f1c9c640a3813e02bc0518f570bde17c42848bf10e1606e40cd80e30a76414420b41a5980211ac643418fa35a0692071c0190395023e29d8fcb011e114a066c0cd015d026662f80e313da02642df40cd832a0aec06683850f9a0af40d0818f0d9204b4267901d0b9a110c5c18b97167e0d0412c40cd839e06540cd811f07960aec00c82430199063e05d856d022e047c0cd819503420aec15e8019039e0754197933101b20e8417781d3000202040d6870b031e07421d0c1a1065e0364021910f032a42cc9989049022e066c00c81cf0a2e00b40408001025a047c385843f074232d425387ac865f0af40ea901d032a0aec1c28043221e15b41e3812d034200643638c2b0dba410c0c3887717a62d445ca8b81065e2cf20eac12f0001033608b819b032a073c02184cb019a07543dc4443896a129422143e187c226e212cce411cea3a1473f847b04b10c0e1818a7486cf0bac1b340cd8a2e03349b484d68a4b1ae427d88588a1b068436442058a4a073e64b8205039e1f82102c095039e043463a8505075a081461291cd192e157c6348c7118b2190c1398c930bf20af43508c6d0cc60b348924205839e31d41028441046f08d42518236839f073c038850d023e073e0e780228a1b141437890e5267620b20e7c5050de2073c03a83bb10da10948f785e71905141637886df0c7604bc378881886072f741818b6c89f307a400c8f1d10a910a6319889087eb0fd421b84291365133602282c8838f107c0e38420840717143524107840647f4048810686172294775830b1a9d10ee32084cc825f16c409743318ca64892097c3bf025d) (ReplayFast.packedGroup 6 0x20d201fc2391c6a00fc71640b19be237d46f6803f8cfe0c5a00ec2350016047425182011b55002e0018235200208d4011800b00ce459c01f81bb003a4b7414e403f807e08d4011800b016204ec3dc40b1829a00fc11a80230016019c05980b1003204f483e825f09ea21dc55140b3800a00640aa815b0226168420487b8816308d48d38022801708d4800823501620aec0118003234e053401f80b30a6621dc0058aa303d204ec373400b800a08d40018143007e40a405980b10576002c40b92f310ee008c8d3853300e20ab4153922301221254248845d0282127a005d2f310ee08d401191a7029a01c40158aa306460a9c0648257028e223444d800b047608bc2b8414786222c1c59189b723022d22064c7f106221d7a058c2350046000c8d3814d007e02cc298902900e20324066815502b6047c43b80b115461fc482d84dc819308d4011814f01920b8a0a1c235007e1f74059400b801636ba090c1e909e90436427888081e70b1c00182c281df46242de81c681cb01cc062c3bb025502c6002826481230c0457c8b6926ca2d42041c2af264501ee75585791d2901de03b84c114660bf4522407785f629a2019c55d0aae3aea006c0f308222982002c00d18da000c64b8033184a00146008561006a0eb411c820b0ea609743fc8c8723d247446344005992e30940e78005191e2f9401886b5075900360068033991e00161df8004801b164c0068c69006630048e88c87075a08ec2bd8c970d021904236807880670bdc1d6821506c60d7c0e782bb04aa081c188400d875a087464b4005875a31d4002800d18da00cc0868be518d2073c6008091192d00ce64b807718ea00cc0068c6d000a15541d6821d05da31a440191d105761e9c0d2839480ef31d40198095000a0eb40068c6d047630941038c570e9e1c54671400d98ea00141d68003184a003401c823904162f943aa87a70106320a006c09500ed00160028c8f01622f940e78883227100160068c75075a0d840de81c506c60d946388c5923f631f488391cd04c609846498be50b6a1504012855b04fa0ad4634807b059a31b4002827d06c20d7c15e8237184a06a41b58351162101ee13e836106c60d7c5848b0b06860d141b7400d801a220c647400d801a095c0de81c5227209ac062400d84ae31d41af81cf01ca08dc1358c2517ca086c03d87550e42444c0bf800c81cb0aec0e783ad06c20d8c6388be518d2000c138832518da0b3458440c5812a00160d18105000a3002058cc7507f2320a048c4810dc9020e2aa91d280ef073c89c40538b761082003c0370902001a026c611062a064a006c36110e231c2001c24d0046057c0ac8071029e0034441824d20020d6401f8003056e0af40fe8053009a4bcc3b087f105ca0f145b0806701ca00b2029c15f02b20c74038814f00a6093401f90011106003400182b7057a019c03b92f3159a2cf402686550b361d8459d84f50666031203bc071029e022402686550ec221741c54053849a400400182b700a5018e039807680a7008c7428e550f7639d2026c78118e9001e17a8c5a800b06146384003849a4004126800700060af46d782b7001a36e46dd8dd51b8e0d64321867f262246d4818881d000a00cc3b882a51a423dc41918d9710563f7a006c03f0f69001e006824f0ad204bc003400f88ea1e12006c003057a36b2003cc790b65000e15e8daf03721aac0298007000611d42ac866320fe2102001c2bd0006345a003c007057a000c68d8daf03720adc68c800d01063452003c007057a36bc0dc8163056e06bc02680631b8a0e240488291001d02461ff8dbe80c70af42ea81b91b5e1aac001804d00c60adc6d88053000e0bbc40e8f750f9233646c585d1012231549068dc11d6632b2026c3bf00a6001c15e8daf03721aac0b18559056e133c22f86631042202402680b1024209cc07793628243363c3118d94816317942f485b907fe363a041c04d000d018e0d586c90cea020c24a8ac0809b1744267804d056e0af40fe80910bda4834328829103a6186c216918902ea090403190870205014e15e8daf056e190c6cc400780060af46d781b90d56058c2ac85d5056e001c20280530a52190c2f58d191b6636c440680330f4e20ca029c2bd0baa000c00384051b5e06e435581630ab2014c331882510421e9c40485eb0b6e34744208dbc80a70af40038d9f057a0a5a007cdb105b2362a006c8cd04e5001e1df83bb057a36bc003800303721aac0b18da3001a0fcc1f28d1e801b16dc1c0864303f615647d485eb0ae6201c40584390e261fe4331865d05de12cc6e58fbb1b09001e15e82b71b31000e1188427001e011415e8daf03721aac0b18559056e000c19f82b303f6190c0038085106e05dc058809f049a14c40bf8c0b064649dc1aa8ad311da2d2c3c685d90b2d001e32186ab0ab2001c6de8d8b1c9e0c940068121100e2074129931e800f0fac6d14003828e13940078045057a36bc0dc86ab02c6156415b8007058a000c9b182d9100e30147ba87ab049a36cc4178dfd0fb20374140840f22f6014c0cc83ee81bb1f640a140039b1236340018d8a800f011415b817724ca2ccc298902d1815000e1be864303f61aac2ac85b719560dfc7d48807101615d42bb87ab0ff2198c32e84690cfa16642ca80dd0006001400383cd22420d6c19387f709a5)) (q (ReplayFast.packedGroup 6 0x3df410986c50e16485a019c05b002e009c99880d922aa1b2403982c90582045c83686c50e160002013c05d0a12141c02d801700e61a84211803305a601148b685c125da0b247a09257004d011602e842300e6005c01982d300b6006484b80450592017c0d0811f0d7e458439492e318720c2a02fc2c90582132c094817701d20a747be805f043e05ca022c05d084601cc00b803305a61424350817f099e011410880650f7e485c7be40338e1600ca032cc671d3a39ec7458ead1a8209f41b74045808a2fc405d8837027245b47be405d8a0e3064852832a805f00bc199405b80ca000c02d87cb00ba06ac28480c9002d016e0398001025e17bc032800300ba016a032c0d300ba03cc00b831300e6019402380e1018649aa032c073002e017400180c101ee1424000916d01e60dd428383130d4205fc0328119112218ac99d8c1907ba15043a040f780e6000436440c180ba03cc00b831300e6117c070847d00ba0302070c0471fce3e4c3a040d381a6005c047807309c5034e385801700320ccc08786c280bb0174286801724d60af43e580c9863e479a02ec02b009f01cc095402b825a49b200bc04f002e00ac011404f80ba013c048c12f0ced013e027811f00ba0ae40968003002e0324048870b133218ec1ab860f01f9032639491e68123000c027805d00e6005c15c9277052a0e941ab405d809e005c00187cb023e04b48f3404f809e01743e2833280bb013c00b80030bde04bc02dc70b01e606ac1ba807300321a840bf863b029626643078f5904c601940a983f4809f03cc00b81ab06ea000c03986a102fe013c33b806505a609b414a800b02a60b6c60c822c809f03cc00b81ab06ea000c03986a102fe1f2c14a8064802f01cc027805b008e010c02280f30592005c09586c906ea01cc84b8eb3064247e493586a102fe40441478e4b183210a40324017809e016c00b804301e641b402282c9008e01cc095888e80b7013c039805b00ba03cc0488509033e034c271870b00e645b48fc8679066603a406481b90e81034e02e80f30122142402d800305ee013c0399097018613940798fe71c961d0414a8f930dda0382048c05d01e6016c001804f00e61b2404880c3865e101c3a040918e162fc406940659bd6369441c8eae80bb016c039814880b7016c08f802280b7013c039909701e60b2482486c924d645b441b8199033e0dd4267902300b603e47be81a90e1605643b58eb310ee024202dc2c920921b2403981c9032d013e0398019009e070c0dd81c90076017402d8197034d016e04081a10e22036402d84a080bb00ec02780810376070c039801900ba068408b82b9099603642dd818080bb0c54001803b009e02040dd81c3003203cc03281a705be0aa42838509005a01740c1404f81ee013c02184cc809f00640618023027e013a07bc07301ee0526276850c81ef000c079806505ba058c364807300320004097814a818701cc34f40c181e60dd475940a781ee010c0388bd9003206540cd80a70186052406041d380e208120e7c0730199071e340855f18b640c43d085270ff907162338d9c82db006431a82d3052a16ec7bc8c191c2d055e3f1816d09f105060a081e902ae013a0dec5dd215503762018c1918cd001600280dc8133001404c41b9800a09220d6c0050ec906a6002829a8147001405141a5800a1bca0cec0050811065e002849e830300140ce4177800a065a07cc00501f1058e002879e82bf00140c04159800a216a0a6c00507bd051e00283c4828700141d3413d800a0b42090c005059d04760028274821b00143c140e9800a07da064c0050359030600280e88167059c19d408b912e022a058c00503d209d4090402b823e00aa045c10500ff1e1c209405183ae07645208071138d013e00281e90ea100fe9bb8022806742540978fb8805f16ac097870b009d007630782668017002c97280b100fe3aec00e800b07fe00fc455401d805e02c403f800b1be24bec00e80330b0211dc6064033816208d41dd8e99005e002c03f92fb1be238c400e802325ca18dc0388033136210cc5974033806600d40288ce90f6501fe002802f01623924718800b046a008c08e815902be00640598e8f00820eec2b58e9925ca030403f8ea10406022c033839f02ea075494d814a8183001400580b101663a3c97282350046047402083bb1d3215ac0178e491c6205640af8071073e1d8445583e707fa3a8444081d50a06022a059c00b023a08d40118071071a04aa058c235001600fc017802300e202cc33f92e502a626dc21b8b30807f001401d8235004601c400581ff023900be002800b005e00ec11a8023023a01c41e280ac805f002c11a8023003a02cc23c814f115600bc6f890f1030a0f3c0fc402f803a002c455802f046a008c0598479029e19fc2a980b1007e1c8c06480c11bbe46d407387768193002c08e81af1156007411a802302be128c32790f10f9615fc23940b1800a02cc2a9801d001622ac01782350046053c08e867f062e11e403883c525ca032487880b1030a042439787310fa61d4c26281f90a36125c0868dec81932ff4191872d1bbe08e471140c1847209ec06040b3801637d413b8ebc8163002c455801d21e2061411a8023023a128c0a785810c964bcc38e403f803a002c455802f046a008c0a78299016200fc75e8eb11c7a) (ReplayFast.packedGroup 6 0x1ea438f8e7b06a20c3201cc0370ef238aa01bc00f1b4a000c73581510d0611e410a8039006e3a2c1df8eab001615ec73d80d91d5247dc2c48ea68073085401c8883001500e60078da5000639ac0a886831cf603647548479007204242cf81851d4e35048fb8e8b01e23aac3ca91c91d5900e60078da5000639ac341872f0e621c543d2844b0a2a3a2c018c3bf1d55003e0078eab1d5e19fc01c8ead0aa200c402481fd057639ec72d86ab0c86197440e8825103e3dd43d387150096073c6a08cd91c8a0184011811302b605540ce884a80c308d4900810a80973abc0078eab007200c47458ecb076203140e9885c801f00c415e8073077e3abc73580cd05763a2c3418d41001e396a01cc031007209449b040399d5e00c42b68eab0576000c72d8e6b043a1d2c715403180723aac018867f1d5d00c60538061007201f40258eab1d5e00c48a684871d4e190403c83bb00f500c605380611d5e495c75485d5007201f40258deb1d56155c64080f71bd63504018803900fa082c75540f78ea61d3c3fc87151ee604442d186a70d4603da085c3bb1d29018601c8eab1d5e19fc756807d009637ac73d91350d561b5403040a780963a2c6f58039088201f611a84a30769012e765804b1d5211c4757404b82163a9c01c804b076a117c6f59257070a4d3c299933f0a7e131c03e81a1014e02ba03ece9d1d5a35041148d0100fa1bda025c04b1d4e042e2328eae80970574025845f00723aac5ec8eaf000e19fc2388e7b1d52495c7569135239d00e601c8ea7021a118c230810b1d15043601c8ea71bd608247358eaf0c8215843418661104a0efc3d3913d1d15042e8f18ea8807337ac0858ea9021a3ab41048e6b1d5e11c434186a9051220943d38039077e3a2a01cc03918110436086810f009d0436086810f890e1232086c12f02163aa46f58e8b08de04342208235202d04366f588a90881042e0868073021e3abc6f58e6b0032495c74580391d961594220810b07ae48cc454863f0dde1614411410fa4ae04aa086d1e31bd63a2c01c8ecb1d5a3abc89e87a90eae3edc73d40f99bd63a2c42e873519b503de2ba85771025031601180c5049a38ac735821d0576396a078ce8b088237ac0018e6b038e3aba062c073208d02960d2812481270064224934c8057128c0528019025615ac0ea8c2b0cb2136c90c80f1009600ac00480c5012601d41b440c5814a0312015c0a5005604aa078c0a509d903a61fa847f0529037612580dd00450386125802281bb16141258df681b311e40c486ad0d31034e4de80f08193080c992841e81870d3c1c9843707c1030600385f8817707b48b240b180023b82007c643001d01de2158e5d013e0bdc00d800d087a001c0588b4d16460e5c30c8b30801b10ac72e80b105ee006c003800d06ce01dc3e0400d804610ac00682f7016202ec0608c4d0756027c3a28e7a818301bc12a8225044e06dc00c80c307c6030417380c9076e3b347cd933b02a503261c3809f003201bc26880c90286066c16440c9813e18dc88387450ddd030e17480c18f7a074205dc0bb004610ac00682cb046a187c7408d9d0222201438f8151061d02ee17b800d025a0aec1e940b1801a10ac0589263251502c60b7800d00460bdc945854b272a170c113850e801b10ac31b828505ee008c003800d0db6184430586450465003617b801b013e262c61c8649013610ac142801904ce1bd410b885f001a350434f933b17e200ec016400d801a02e4003864901363ff439287e90a3a139427484fb0f860c0c87e90d505160bac03bc34f06820c245c340658a12023c364405fa56647ba028ca170bba016c0288a4106a613fc88286d125b2330c3c98811079219fc52c405d8b62023c31a405b80b62acc25b8ab880b72ae402e805b037d017602f805d13ed017e2618ab880b72a9c038899d00ea017c53e8a9725662abc02d83071571017e038899d003201b403a8a7d05f2016c557915907562ae437484bd15620514407405d957207bc03a8a7d00e22674033806d003207949bb8ab70e5613bc55783ab25660a8c54b8f7715260344365829f021a05d4906405b817210c41f48ab880ab1e6c25e84b1176900ce143822a805f453493681aa804f047c0ab401780aa12e42618b98800f00cc00381a10a12047c013802f002e1fc406e8376802f01cc00080330d7e009c003811f0342142428380171ff248940ef8376805f00cc2848383000d009e0038129022e00cc0d0850900b6005c11a807324ae478c26783bb22da1f2c0b683f0800f001c02d80170592084494190970066142402d82c9099e03cc1ba8eb3002e1a840bf80270d7e00bc1ac805d00ea01dc7328e731b363d8c736405d80661b6400b805b0592083c2848507003230dc1f1834b027e02c2017c05b11060b22013c027002e016c164821100e6001c01985090a0e00043618691057e0d2a013c073000e00040398027212e00cc284805b0592133c07983751d6605fc90186c30242173c19a8bf10fc601dc11040078066142402d801700321c2c164802f04221af42f7800702be1d1a003c01700b60b2410880330a12133c07983750032425c35083711d6618fc155800700ea01da003ce651ce6001c6cd40338d9200cc022c073000100ce385933104cd009e013801700321b249988033042202ec09b8f510446))) (q (q (ReplayFast.packedGroup 6 0x29040168a57199601cc4c740498072296c0168a5700960044520803914b600fc01c8a5b09ee29442728049012a266a024c0111482462c3c987670092095c13f8a16809301cc0088a410072296c0168a57131e012401f8cca8093012401c8a5b09ee2944272899a809300b452b803914b6012c00881e7148200b452b8053149e289c3028049247d014e04a801103ce290401c8a5b005a295c8528a25142e0d3c0d8824514761e4c40886b724462952008ca170072296c0168a5700e6263c666805b0bba004451d83490d164284272852502e245ac2738a508023014c5128a170072296c0168a5700e6263c666805b10f2015c12f801109ca13dc05d902114a21a7c0464011942e00e452d802d14ae01cc4c78ccd00b601749aa82a100a628940f681e500d617747fb90a9037a1f9c36886050ef60e8c0088a4f14b228bc0688681189604cc0fa405d80ae014c5128a170072296c0168a5700e6263c0f2806b0a4a48340de86050846293a02bca170072296c0168a5700e6263c666805b0bba488c29290a906f612ec5024053942e00e452d802d14ae01cc4c7806b0bba181c05e8d0d02fa095c51d92230a49012e2ee8a16809300e452d803f869e285a01cca17005a295c01c8a410e0e079c039898f00d6001c02d834d198e158c04b90c50f3206cc05984e523de0ddc39f8a55031a113434e403984b642b4502402d807200fc016403983ba00b65208709005a0bdc1bb8abf14b219248f7867b00be454c92285871d4a293c52a8a3b144a085434680be805b29047e087990fd61c2401c809f131e078c8f78377009200b428e841501da0eac01083c0805b21e42728525089a0a0c0168399091501261bb91ef0072003c385809f082a183c80791412566471c02e822b014500e652085b1013e263c43c8abf0b5216b401c8a4f086228048f7837709ca04bc016870b009100b6292802d13f901262d685a90e7500e62d88a050b2629048f7805f238e28bc11f8a248043012c01c812f10ee008406a800f00921d12025c03905ee008406a8019001e15ac097804900960254057878b000e02043638c2b0142150c2799103169e1bd419c80b701ad012e01080d50072003c02483f50e8a04bc2b583bb26a6000c07192191332023c0bc4049825e183c31d870b03aa0eec9c34039804217e4003805b01aa17e400380af001e460c16982950192025c1dc881a80670e444eb4021808a027c01089d700ea491a010c09f007227642b581d50bf61b1c61585c10b8e04bc30f8033013e269400c800f0f9e002c8818215019e275c19c89cf06da1e447eb84bd20ca2744069839b0326429c19681bb0042046c2d391ee8073027c4d2870b025e0a140058999039a437a01bc00700ee17e2015d257005500d618c88b880672cbc04f89b0805b140426f400180020efc01b80730c6e012a000c0370002010400c83bf07760e64024802d000600cc03a8637249600d46ce8e630fb6054453b4035890e10ba019c02d00060064020800107760e640248073077e00dc01a84250f5e00cc37486e30fbd00d60e181bb00720532019c4250c26185c0799163085d00b61dd918900e60efc0208019006a3674029807500ce00cc81f8421084a184c996828d035a00b4336826c806700640008053007201042dd81c90386019c03a8035077646241df805700161e2406780330a720b6c0814057806e0efc925863700020eec0298075003201041cc8049160212dc57d4053877e00dc31b8019008200041dd8399009201cc098800e809343ac24d8451101d00d600083bb0032010402b8399090e16ec3d78053009201cc01b812d052600d4465405782360002029c41f00a603d40f8404980ce04540528052806f00640208001077601cc0308031077e00dc3e387448063183c018403780c2187c1dd8001077e117c7838ef910623c242bc85530b3a1fec40288010f921d5c3fc80791b3a47a476080371bfe0b2437c8289009208d435080571856481203cc45f090e12247818f05093219041ea844680c301cc1dd80c900970b4c0074031a2824e1c40781d50b8a0cc4146845510c90006018926d006201cc1df8001040a492c31b8bd480030efc00091b70fb615bc1dd80730096385c39a80ef0e89012e1df80010fb6492c31b8b48806b0bfc70b4031899e0004164402d80623c1c6ff8ef9009600d48f94001877e01040008075005a2f54839924a805b0efc03040018002128c07940018572010403981af000201d4033802d038a0eec9c483bf01b639ec00580330f8e279a016c0190b1a04040a3802c800306bc00183bb00e60efc2fa802300f2129c3e7800124962f5203cc069008200642c68101005a479c04291c30f9501868e1863680973c1c6ff823d1da501260758f068073112443d40319da61a14783400f9d5e012411a802300e2053c01c80311d1600dc6f58561001e369423c871d02fe02bc09580f8809300c4745800f1b4a00dc2578dea8073003c01b82c88063003c01b82c9006e003c01883bf048e037a018c0371bd615840078da5006a00c472d8e7b077e06bc0118eab029e19fc06f831701b23eb4753884f1d5100c60078da501ce00e4399882523d200c201cc00f1b4a00dc6f584790a4229ba01bc0371c56003c6d280031cd605443418479048600e474586570abe1c7422590810596) (ReplayFast.packedGroup 6 0x112008c023001710ac00083bd0151002600b801b0012002c43d903f077a008a005c0270c1e00b4000885d01120152004c01d0012004480585f4801300243078013006d002600e870f00220064010870b0dae0004307800f002a0094065803d269a0eac8ef83d1001600242888d591e1a0ffc8f740198022183c00c8015004a20ec01e40198c1e004c00c40218c1e004c99d8043114e045c01840118c1e0044010803b0772008a010c01102460c140114011803a1c2c091811f0c1e004c017801126760082017c11f0a2600bc28840118c1e004c00e870b023e0004201805b00921c3c36c9159001e004473f4049823e13c429a802f805e0f440494011823e002c093817b0022115c0c3402d80e600b2005c0730015011e0398fb2806701cc019401980321c42020c07305ad00fe0398294807b0064407403b80321fb201bc01904f100d60398744806301cc872402f80320492015c0732305008603980aa803f01cc05740178002402c7c3400d803601b40f4800f001a006407e860f00460ef409d880e801b003400c8017003710ac0114017823e019c017400d8046003403a811f0036027c1df83bd10f6003c81f874505ae007c0b4400d805617d400d80170042027c39b91ef0136003469c4021813e1cdc01d91ef0d3e3f9c5f8806300a201943ce802101f6151200fc001013e007c7d98aa0805700ac0708022805707a408f816101ba008a013c3bf0047000431b4007a30e000601880010c1e4e1c097863b0e1607541e040018046001c011803f006a027c000802b077600b401380370bae47ba016d33b1f6500ae615803523b5008e01a80411856476c02086c7185600d4097809f003200048a08373050a1f3c1dd802d0ada00ac164803d004601d40f992e9066e011c9a68a490b75011e00c8175083a0f4409e820d02c9008e01e802301fe033c81a815b21ce14f4083402d806a01041dd812f0f9e450400083731856027c05792190bf61714029934d03860cf4045802d1586077c12c83ec805b000403a806f043200b2020c0c7007f00d402c8ecc806b0eac018c09f00621d140074031800204bc43b402f90f60502016d06f0c92210c4c586491872012c84d402b84aa00b2010cbdb06f1007e19480871541002e1788870800300ac0038001003e4862000c0450056001c027856b013e17ec001800b0b620004010802f00bd008600c83bb00910006022804f013e1e2c00080e9001d0006022800b009e027c01580070ad617ec3c581b5185600642548bc306360084007816b01860002017c05d0ddd00ae005831b009e00ac022809f015e15ac00585b10f9e00bc1dd806900de164490c800302a6041400c8001007e1a24205402f848e002a015c04f008a15ac005808f00de0e7a00fc56b009d002e00780910016015c018804f0ad601cc4d38007005607542fd934d036a070c0dd878b0345002e027804d006200bc00f8007001600d40ea80ce803f013c0398047033e065c00f800a805f01cc027802f000a1e2a017c031009e01041cd802e808300c4003804f00ae00c4039856b0006006401581d52432028402081ca80bb038c3a24057818200c2020c74d031d00c6039804f015e01342b580030032015c072804102f24d4c018815301f9015e2ef8294806b013c2b580fd243200d2026c0571332008c027856b18564864026405780e6013c1018748806b000c0a94011801e015c008809f003a00d202bc00f09b22242008c00f00ae1b6c5d68891010601c49a580110756064202bc377013e003c01a86d922b20152024c5310a8217141344029877e027c01480af000604bc02b87c50112144c02440298052000c0978057001e03f47c3900b0f6100a6001812f00ae0174014809f039201b40568087269a017e07e800e80bb07a4013811d004e027c7d940578f96392c04f803b1fcd014e29c850a805b002c43b802c80a3184428c404b8e121c02024c6c90886100c599403f912601fa00fc1c10131004e00f8012807310dc179402d95a200b401c8493160629fc01f8b01013e26ac0258547198206cc2fe87e4807f00e4581802d14fe2b441a98fc715e100e6568802d14fe00e427e8af0807300fc01c8b01005a29fc03981eb0b4a02c4573403f95c200e4580802d14fe2b4404e8af08073027c4d5802d14fe2b44578843709fa1694573803915fe32bc506803f097e2be201fc6930a06172201cc09f13562bc421b8ad1005a29fc27e809702ce00e4137877d03161ce436680b501721f5c26a8af507864d3201cc02d14fe059c263809f13562bc421b8ad109fa169457380970e16076c1a38ae1195e0e8c5068add06b604d41ae874315aa02e43088cd715ea3c8c3ad402d805a2b9c56880391356001c581834f00a100e60168ae715a201240038b03069e44bc860402d805a2bc401c8b01086a2b4446388c50d4217842fc805306922b841d18add203a0c7400182f7141a078409a851f007e1b4c36886030c021f9c3f484ad0ef6205416a86270562455a029caf109f600e45808ad100a645744d5405395a22bc42f086a1013e449a01cc0390035014630c8af0809701244d5843715e1012604f8b01086a2bc201fc6fb1ac500e688d809f1356001c5818af1086e0bdc34b8ae6805b001c5814011805a295c01c8a5b0022014401c8a5b0022290401f80490022)) (q (ReplayFast.packedGroup 2 0x392c3e58085008d000644180030002003c43b802a8003008c014800d000a0004114800700224ddc8f7400780460024003800f006a002c01c8032800f0024007800d000a001c000804111490036004805f001a001400087f0801b00242f64005801a001c0028046801b003400f4015807e002407e40138002) (ReplayFast.packedGroup 0 0x3c00a80010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26573 : (runProg 6 (evenMask 217) (s26573,get4 s26573 0) p26573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h68 h86 h88 h90 h94 h100 h102 h104 h108 h112 h122 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3797,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4924,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,(R (R Z6114 u24 24) u88 88),Z1941,Z1941⟩,⟨(R u63 Z2808 63),(R Z7245 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4098,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R Z5077 u86 86),Z1129,Z1129⟩,⟨Z2156,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2156,Z2156⟩,⟨Z3086,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R Z4362 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,(R Z5310 u124 124),Z1403,Z1403⟩,⟨Z2368,Z6660,Z2368,Z2368⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7710 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z676,Z4706,Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5691 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3845,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,(R (R Z4950 u86 86) u124 124),Z949,Z949⟩,⟨(R Z2025 u104 104),Z6172,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2862,(R Z7296 u94 94),Z2862,Z2862⟩⟩,⟨⟨Z270,Z4148,Z270,Z270⟩,⟨Z1235,Z5135,Z1235,Z1235⟩,⟨(R u44 Z2198 44),Z6420,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3177,(R (R Z7543 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z498,Z4472,Z498,Z498⟩,⟨(R Z1445 u124 124),(R Z5367 u86 86),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R u49 Z2510 49),Z6899,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,(R Z7750 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z715,Z4765,Z715,Z715⟩,⟨Z1765,(R Z5790 u102 102),Z1765,Z1765⟩,⟨(R Z2670 u36 36),(R (R Z7086 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z998,(R Z5003 u102 102),Z998,Z998⟩,⟨Z2086,Z6236,Z2086,Z2086⟩,⟨(R u49 Z2920 49),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4210,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5177,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u44 Z2258 44),(R Z6500 u94 94),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3224 u122 122),(R (R Z7581 u94 94) u104 104),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z545 79),Z4544,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1502,(R Z5405 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,(R Z7852 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R Z4836 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z5820,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2727 113),Z7131,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z5034 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 Z2137 44),(R Z6308 u94 94),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2989 u26 26),(R (R Z7499 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4292 u86 86),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1375,(R Z5256 u124 124),Z1375,Z1375⟩,⟨Z2345,(R Z6576 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R Z7651 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4638,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5606 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6995,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3522⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4881 u124 124),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1925,Z6036,Z1925,Z1925⟩,⟨Z2773,(R (R Z7203 u24 24) u88 88),Z2773,Z2773⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z887,Z4931,Z887,Z887⟩,⟨Z1945,Z6122,Z1945,Z1945⟩,⟨(R u63 Z2826 63),Z7254,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4112,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R Z5082 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2180,(R (R Z6380 u24 24) u88 88),Z2180,Z2180⟩,⟨(R u63 Z3127 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4426,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1413,(R Z5340 u86 86),Z1413,Z1413⟩,⟨Z2393,(R Z6670 u122 122),Z2393,Z2393⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7717 u94 94) u104 104) u122 122),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z690,(R Z4735 u86 86),Z690,Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5717 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z7069,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,Z4960,Z960,Z960⟩,⟨(R u48 Z2032 48),Z6184,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2883 u24 24),(R (R Z7310 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z294 u86 86),Z4164,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1264 90),Z5141,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2237 u108 108),(R Z6448 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3194,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u90 Z502 90),Z4494,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1464,(R (R Z5383 u86 86) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z6909,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R Z7758 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R Z721 u94 94),Z4781,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1789 u36 36),(R Z5797 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2679 100),(R (R Z7091 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,Z5009,Z1005,Z1005⟩,⟨Z2107,Z6248,Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4250,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5197 u86 86),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2300,(R Z6528 u94 94),Z2300,Z2300⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z7612 u104 104),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4552,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1509,(R (R Z5415 u86 86) u124 124),Z1509,Z1509⟩,⟨(R u113 Z2538 113),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3465⟩,⟨⟨(R u79 Z751 79),Z4851,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z5835 u124 124),Z1893,Z1893⟩,⟨(R u113 Z2738 113),(R Z7136 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z4062,(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨Z1075,(R Z5040 u124 124),Z1075,Z1075⟩,⟨Z2144,(R (R Z6350 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u63 Z3024 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4308 u86 86) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R Z5277 u102 102),Z1382,Z1382⟩,⟨(R u48 Z2350 48),Z6594,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3257 127),(R Z7669 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4648,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R Z5636 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2571 113),(R Z7002 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3531⟩,⟨⟨(R u79 Z785 79),Z4891,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1929,Z6052,Z1929,Z1929⟩,⟨Z2777,(R (R Z7207 u24 24) u88 88),Z2777,Z2777⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z905 90),(R Z4939 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1978,Z6134,Z1978,Z1978⟩,⟨(R u127 Z2841 127),(R Z7264 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R Z5087 u86 86),Z1168,Z1168⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6392 u24 24) u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3152 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z486,Z4440,Z486,Z486⟩,⟨(R u90 Z1421 90),(R Z5352 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6706 u122 122),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3317,Z7733,Z3317,Z3317⟩⟩,⟨⟨Z694,Z4744,Z694,Z694⟩,⟨(R Z1734 u36 36),Z5729,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2645,Z7076,Z2645,Z2645⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,Z4983,Z967,Z967⟩,⟨(R u48 Z2039 48),Z6200,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2896,(R (R Z7317 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4182 u124 124),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1273,(R Z5158 u102 102),Z1273,Z1273⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6460,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3198,(R (R Z7554 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z507,(R Z4520 u102 102),Z507,Z507⟩,⟨Z1490,(R (R (R Z5388 u86 86) u102 102) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2526 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z7767 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4790 u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1799 100),(R Z5802 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2692 100),Z7097,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u68 Z1012 68),(R Z5022 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2113,Z6272,Z2113,Z2113⟩,⟨(R Z2961 u122 122),(R Z7472 u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4270 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1356,(R (R Z5206 u86 86) u124 124),Z1356,Z1356⟩,⟨(R Z2317 u47 47),Z6545,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3238 63),(R Z7635 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4604 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1516,(R Z5492 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6980,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨(R u79 Z755 79),(R Z4869 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,(R Z5841 u124 124),Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z7150,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z4074,(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨Z1084,Z5046,Z1084,Z1084⟩,⟨(R u44 Z2148 44),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3057 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z5283 u102 102) u124 124),Z1390,Z1390⟩,⟨Z2357,Z6608,Z2357,Z2357⟩,⟨(R u127 Z3261 127),(R Z7688 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4676,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5654 u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R Z2593 u122 122),Z7010,(R Z2593 u122 122),(R Z2593 u122 122)⟩,Z3553⟩,⟨⟨(R u79 Z792 79),(R Z4905 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1933,Z6078,Z1933,Z1933⟩,⟨Z2790,(R (R Z7212 u24 24) u88 88),Z2790,Z2790⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,(R Z4944 u86 86),Z925,Z925⟩,⟨(R Z2001 u47 47),Z6156,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2850 127),(R Z7282 u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z262,Z4138,Z262,Z262⟩,⟨(R Z1177 u88 88),(R Z5125 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2191 44),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3163 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z492,(R Z4464 u124 124),Z492,Z492⟩,⟨Z1426,(R (R Z5361 u86 86) u124 124),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6888,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z7741 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z706,Z4756,Z706,Z706⟩,⟨(R u100 Z1752 100),(R Z5741 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2656,(R (R Z7082 u24 24) u88 88),Z2656,Z2656⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,Z4991,Z974,Z974⟩,⟨Z2046,Z6222,Z2046,Z2046⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7346 u94 94) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4190 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1317 90),(R (R Z5163 u102 102) u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6488,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3202,(R (R (R Z7563 u24 24) u88 88) u122 122),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z531 15),Z4530,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R Z5397 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3451,(R Z7801 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R Z4798 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1847 100),(R Z5810 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2707 49),Z7105,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4038,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1025,(R (R Z5027 u102 102) u124 124),Z1025,Z1025⟩,⟨Z2133,(R (R Z6294 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2977,(R (R Z7493 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z377 u24 24),(R Z4282 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1367,(R Z5238 u102 102),Z1367,Z1367⟩,⟨Z2328,Z6564,Z2328,Z2328⟩,⟨(R u127 Z3249 127),Z7644,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u68 Z599 68),(R Z4620 u102 102),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5599 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6988 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u15 Z761 15),(R Z4875 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u102 102),(R Z5860 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2756,(R Z7177 u94 94),Z2756,Z2756⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4086 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1094,(R Z5056 u124 124),Z1094,Z1094⟩,⟨(R u44 Z2152 44),(R (R Z6366 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3068 u124 124),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4338,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1399,(R Z5296 u124 124),Z1399,Z1399⟩,⟨(R u48 Z2361 48),(R Z6632 u104 104),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3266 63),(R (R Z7698 u94 94) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4688 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1657 u88 88),Z5662,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2597 49),(R Z7018 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3561⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4914,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1937,(R Z6100 u122 122),Z1937,Z1937⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7227 u94 94),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4926,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,(R (R Z6116 u24 24) u88 88),Z1942,Z1942⟩,⟨(R u63 Z2811 63),Z7248,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R (R Z5079 u86 86) u102 102),Z1141,Z1141⟩,⟨Z2167,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2167,Z2167⟩,⟨(R u44 Z3087 44),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z455,(R Z4364 u124 124),Z455,Z455⟩,⟨Z1404,(R Z5312 u124 124),Z1404,Z1404⟩,⟨Z2380,Z6666,Z2380,Z2380⟩,⟨(R u63 Z3271 63),(R (R Z7712 u94 94) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z679,(R Z4722 u124 124),Z679,Z679⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5692,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R Z4951 u86 86),Z950,Z950⟩,⟨(R Z2027 u104 104),Z6176,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2871,(R (R Z7307 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z272,(R Z4156 u102 102),Z272,Z272⟩,⟨(R Z1259 u26 26),(R Z5136 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2230,(R Z6424 u104 104),Z2230,Z2230⟩,⟨Z3183,(R (R Z7544 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u90 Z499 90),(R Z4478 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1447,(R (R Z5371 u86 86) u124 124),Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R (R Z6903 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R Z7752 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z718 u94 94),Z4767,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1783,(R Z5793 u102 102),Z1783,Z1783⟩,⟨(R Z2671 u36 36),(R (R Z7087 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u68 Z999 68),Z5004,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2095,(R (R Z6238 u24 24) u88 88),Z2095,Z2095⟩,⟨(R u49 Z2921 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4242,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5185 u124 124),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z6504 u94 94),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z7590 u104 104),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4546 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R (R Z5406 u86 86) u124 124),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3460⟩,⟨⟨(R u79 Z748 79),Z4838,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z5821 u124 124),Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z7133,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),Z5036,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2138 44),Z6328,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2990 u26 26),(R (R (R Z7501 u24 24) u88 88) u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4294 u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1376,(R Z5259 u102 102),Z1376,Z1376⟩,⟨Z2347,Z6578,Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z7660 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,Z4640,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5607,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),Z6997,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3525⟩,⟨⟨(R u15 Z766 15),Z4882,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1926,Z6040,Z1926,Z1926⟩,⟨Z2774,(R (R (R Z7204 u24 24) u88 88) u94 94),Z2774,Z2774⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z888 u26 26),Z4934,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1946,Z6124,Z1946,Z1946⟩,⟨(R u127 Z2834 127),(R Z7256 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4114 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R Z5083 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6386 u24 24) u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3128 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4428,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1414,(R Z5341 u86 86),Z1414,Z1414⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6672 u122 122),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3292 127),(R (R Z7722 u94 94) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,Z4738,Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5722 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z7072,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,(R Z4964 u124 124),Z964,Z964⟩,⟨Z2033,Z6194,Z2033,Z2033⟩,⟨(R Z2884 u24 24),(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z295 u102 102),Z4168,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1265 90),(R Z5146 u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2238 u108 108),(R Z6450 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z503,Z4502,Z503,Z503⟩,⟨Z1465,(R (R Z5384 u86 86) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2520 49),(R Z6910 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3403,Z7764,Z3403,Z3403⟩⟩,⟨⟨(R Z722 u94 94),(R Z4782 u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1796 100),(R Z5799 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2680,(R (R Z7092 u24 24) u88 88),Z2680,Z2680⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3986 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u68 Z1006 68),(R Z5010 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2108,Z6256,Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4254 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R (R Z5199 u86 86) u102 102),Z1341,Z1341⟩,⟨Z2303,(R (R Z6532 u94 94) u122 122),Z2303,Z2303⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7614 u104 104),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4592 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,(R Z5416 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2539 113),Z6972,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3467⟩,⟨⟨(R u79 Z752 79),(R Z4857 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,Z5836,Z1894,Z1894⟩,⟨(R u113 Z2739 113),Z7142,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z4064,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨Z1081,Z5041,Z1081,Z1081⟩,⟨Z2145,(R (R Z6352 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4310 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1383,(R Z5278 u102 102),Z1383,Z1383⟩,⟨(R u48 Z2351 48),Z6596,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3258 127),(R Z7671 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4652,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R Z5645 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2573 113),Z7003,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3536⟩,⟨⟨(R u79 Z786 79),(R Z4892 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1930,Z6054,Z1930,Z1930⟩,⟨Z2778,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2778,Z2778⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u86 86),(R Z4940 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1989,Z6136,Z1989,Z1989⟩,⟨(R u127 Z2846 127),Z7266,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,(R Z4126 u86 86),Z244,Z244⟩,⟨Z1171,(R Z5093 u102 102),Z1171,Z1171⟩,⟨(R Z2187 u122 122),(R (R Z6394 u24 24) u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3153 127),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4458,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1422 90),(R (R Z5354 u86 86) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6712 u122 122),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3318,Z7735,Z3318,Z3318⟩⟩,⟨⟨Z695,Z4745,Z695,Z695⟩,⟨(R Z1735 u36 36),(R Z5730 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2647,Z7078,Z2647,Z2647⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z4984,Z969,Z969⟩,⟨Z2040,Z6204,Z2040,Z2040⟩,⟨(R Z2906 u104 104),(R (R Z7318 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4184 u124 124),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1280,(R Z5159 u102 102),Z1280,Z1280⟩,⟨(R u44 Z2245 44),Z6470,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3199,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3199,Z3199⟩⟩,⟨⟨Z512,Z4522,Z512,Z512⟩,⟨Z1491,(R (R Z5389 u86 86) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6937,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,Z7774,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z732 15),(R Z4791 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1800 100),(R Z5804 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2695 u124 124),Z7099,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4008,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5023 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2115,Z6280,Z2115,Z2115⟩,⟨Z2966,(R (R Z7489 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z349,(R Z4272 u86 86),Z349,Z349⟩,⟨Z1363,(R Z5207 u86 86),Z1363,Z1363⟩,⟨(R Z2318 u47 47),Z6548,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3241 63),(R (R Z7636 u94 94) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4612 u102 102),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1520,Z5493,Z1520,Z1520⟩,⟨(R u49 Z2543 49),(R Z6983 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨(R u79 Z757 79),(R Z4870 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1913,(R Z5845 u124 124),Z1913,Z1913⟩,⟨Z2750,Z7168,Z2750,Z2750⟩,Z3726⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z4076,(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1085,(R Z5049 u124 124),Z1085,Z1085⟩,⟨(R u44 Z2149 44),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3061 127),(R (R (R Z7511 u24 24) u88 88) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4322,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z5289,Z1392,Z1392⟩,⟨Z2358,Z6616,Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R (R Z7690 u94 94) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4682,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5656,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2594,Z7012,Z2594,Z2594⟩,Z3557⟩,⟨⟨(R Z810 u112 112),Z4908,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1934,Z6080,Z1934,Z1934⟩,⟨(R Z2800 u102 102),(R (R Z7213 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z4945 u86 86),Z940,Z940⟩,⟨(R Z2002 u47 47),Z6162,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2852 127),(R Z7291 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z263,Z4140,Z263,Z263⟩,⟨(R Z1179 u88 88),Z5127,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2192 44),(R Z6408 u94 94),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3164 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4466,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1431 90),(R Z5362 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6891,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3325,Z7742,Z3325,Z3325⟩⟩,⟨⟨Z708,Z4757,Z708,Z708⟩,⟨(R u100 Z1753 100),(R Z5750 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2665,(R (R Z7083 u24 24) u88 88),Z2665,Z2665⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z979,(R Z4993 u102 102),Z979,Z979⟩,⟨(R u48 Z2050 48),Z6226,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7350 u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z315 15),Z4202,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1322 90),(R Z5164 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2252 44),(R Z6490 u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3203,(R (R Z7564 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z539 79),Z4532,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1496 u94 94),(R Z5400 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7806,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R Z4804 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R (R Z5814 u102 102) u124 124),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u49 Z2712 49),(R Z7126 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,(R Z5028 u102 102),Z1046,Z1046⟩,⟨Z2134,(R (R Z6296 u24 24) u88 88),Z2134,Z2134⟩,⟨Z2986,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4284 u86 86),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨Z2342,(R Z6566 u122 122),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z7645 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u68 Z602 68),Z4628,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5600,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6992,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4876,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1920 u102 102),(R Z5862 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2767,(R (R Z7188 u24 24) u88 88),Z2767,Z2767⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4088 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,(R Z5057 u86 86),Z1095,Z1095⟩,⟨Z2153,(R (R Z6368 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u44 Z3081 44),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4342,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,Z5300,Z1400,Z1400⟩,⟨(R u48 Z2362 48),(R Z6640 u104 104),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7699 u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4692,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R Z5677 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2598 49),(R Z7020 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4919 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1938,Z6104,Z1938,Z1938⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7238 u94 94),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z4928 u102 102),Z864,Z864⟩,⟨Z1943,Z6118,Z1943,Z1943⟩,⟨(R u63 Z2814 63),Z7249,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4104,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R Z5080 u86 86),Z1142,Z1142⟩,⟨Z2169,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2169,Z2169⟩,⟨(R u44 Z3091 44),(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z459,Z4366,Z459,Z459⟩,⟨Z1411,(R (R Z5318 u86 86) u102 102),Z1411,Z1411⟩,⟨Z2381,Z6668,Z2381,Z2381⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7714 u94 94) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z688,(R Z4724 u124 124),Z688,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5701,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z7065,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z951,(R Z4957 u102 102),Z951,Z951⟩,⟨(R Z2028 u104 104),(R (R Z6178 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2881 u24 24),(R (R Z7308 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z275,Z4158,Z275,Z275⟩,⟨(R Z1260 u26 26),Z5137,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2235,Z6436,Z2235,Z2235⟩,⟨Z3184,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3184,Z3184⟩⟩,⟨⟨Z500,Z4482,Z500,Z500⟩,⟨Z1452,(R Z5372 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6905,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,Z7755,Z3395,Z3395⟩⟩,⟨⟨Z719,(R Z4775 u102 102),Z719,Z719⟩,⟨(R Z1786 u36 36),(R (R Z5794 u102 102) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2672 u36 36),(R (R (R Z7088 u24 24) u88 88) u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,Z5005,Z1000,Z1000⟩,⟨Z2096,(R (R Z6240 u24 24) u88 88),Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4245 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5186,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6512 u94 94),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7598 u104 104),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4548 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,(R Z5407 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3462⟩,⟨⟨(R u79 Z749 79),Z4848,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,Z5825,Z1873,Z1873⟩,⟨(R u113 Z2732 113),Z7134,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),(R Z4058 u86 86),(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨(R Z1072 u86 86),Z5037,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2139 44),Z6344,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2991 u26 26),(R (R Z7502 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z406,(R Z4302 u86 86),Z406,Z406⟩,⟨Z1377,Z5261,Z1377,Z1377⟩,⟨Z2348,Z6580,Z2348,Z2348⟩,⟨(R u127 Z3255 127),Z7665,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4644 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5623 u102 102) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),Z6999,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3527⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4886,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1927,(R (R Z6046 u24 24) u88 88),Z1927,Z1927⟩,⟨Z2775,(R (R Z7205 u24 24) u88 88),Z2775,Z2775⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R Z4935 u124 124),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1948,(R Z6128 u94 94),Z1948,Z1948⟩,⟨(R u127 Z2837 127),Z7257,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4116 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R Z5085 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2184 u108 108),(R (R Z6388 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4434 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1417 u26 26),(R (R Z5343 u86 86) u102 102),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6696,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7728 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z692,Z4740,Z692,Z692⟩,⟨Z1712,(R (R Z5723 u102 102) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z7074,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z965,Z4980,Z965,Z965⟩,⟨Z2034,Z6196,Z2034,Z2034⟩,⟨(R Z2885 u24 24),(R (R Z7314 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4178,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),Z5147,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2240 u108 108),Z6454,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3196,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u90 Z504 90),(R Z4508 u124 124),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1470,(R (R Z5385 u86 86) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2524 49),Z6911,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7765 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R Z723 u94 94),(R Z4787 u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1797 100),(R (R Z5800 u102 102) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2685 100),(R (R Z7093 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u68 Z1010 68),Z5011,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2110,Z6260,Z2110,Z2110⟩,⟨(R u113 Z2956 113),(R (R (R Z7410 u24 24) u88 88) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4262 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,(R Z5201 u86 86),Z1343,Z1343⟩,⟨Z2304,Z6536,Z2304,Z2304⟩,⟨(R u63 Z3232 63),(R Z7615 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z562,(R Z4596 u102 102),Z562,Z562⟩,⟨Z1514,(R (R Z5417 u86 86) u124 124),Z1514,Z1514⟩,⟨(R u113 Z2540 113),Z6974,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R u79 Z753 79),Z4858,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,(R Z5837 u124 124),Z1896,Z1896⟩,⟨(R u113 Z2743 113),Z7148,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z4070,(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨Z1082,Z5044,Z1082,Z1082⟩,⟨Z2146,(R (R Z6354 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4311 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,(R Z5279 u102 102),Z1388,Z1388⟩,⟨(R u48 Z2352 48),(R Z6600 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3259 127),(R (R Z7672 u104 104) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4664,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),Z5646,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2574 113),Z7007,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3540⟩,⟨⟨(R u79 Z787 79),(R Z4901 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1931,Z6068,Z1931,Z1931⟩,⟨Z2779,(R (R Z7209 u24 24) u88 88),Z2779,Z2779⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z4941 u86 86),Z917,Z917⟩,⟨Z1990,Z6140,Z1990,Z1990⟩,⟨(R u127 Z2847 127),(R Z7274 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,(R Z4128 u86 86),Z247,Z247⟩,⟨Z1174,Z5116,Z1174,Z1174⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6396 u24 24) u88 88),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3154 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z489,Z4460,Z489,Z489⟩,⟨(R u90 Z1423 90),(R Z5356 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6886,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7739,Z3320,Z3320⟩⟩,⟨⟨Z702,(R Z4749 u124 124),Z702,Z702⟩,⟨(R Z1736 u36 36),(R Z5736 u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,Z7079,Z2652,Z2652⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,Z4988,Z970,Z970⟩,⟨(R u48 Z2044 48),Z6212,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2907 u88 88),(R (R (R Z7319 u24 24) u88 88) u122 122),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z300,Z4186,Z300,Z300⟩,⟨Z1287,(R Z5160 u102 102),Z1287,Z1287⟩,⟨(R u44 Z2246 44),Z6482,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3200,(R (R Z7561 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),Z4524,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1492,(R Z5394 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2528 113),(R Z6939 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3420,(R Z7797 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4796 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1808,(R (R Z5805 u102 102) u124 124),Z1808,Z1808⟩,⟨Z2700,(R Z7100 u104 104),Z2700,Z2700⟩,Z3661⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4018,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1018 u88 88),(R Z5024 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2116,Z6288,Z2116,Z2116⟩,⟨Z2968,(R (R (R Z7490 u24 24) u88 88) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z353,(R (R Z4278 u86 86) u102 102),Z353,Z353⟩,⟨Z1364,(R Z5220 u124 124),Z1364,Z1364⟩,⟨(R Z2319 u47 47),Z6556,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7640 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4616 u102 102) u124 124),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1525 u26 26),(R Z5497 u124 124),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2544 49),(R Z6984 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨(R u15 Z759 15),(R Z4873 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,(R Z5850 u124 124),Z1917,Z1917⟩,⟨Z2753,Z7170,Z2753,Z2753⟩,Z3730⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),Z4078,(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨Z1086,Z5050,Z1086,Z1086⟩,⟨(R u44 Z2150 44),(R (R Z6362 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3062 127),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4326,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5290 u124 124),Z1393,Z1393⟩,⟨(R u48 Z2359 48),Z6624,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3264,(R Z7691 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),Z4684,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1655 u94 94),Z5658,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2595 49),Z7014,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4910,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1935,Z6096,Z1935,Z1935⟩,⟨(R Z2801 u86 86),(R (R (R Z7214 u24 24) u88 88) u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z4946 u86 86),Z941,Z941⟩,⟨Z2016,Z6164,Z2016,Z2016⟩,⟨Z2855,(R Z7292 u122 122),Z2855,Z2855⟩⟩,⟨⟨Z267,Z4142,Z267,Z267⟩,⟨(R Z1180 u88 88),(R Z5129 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2193 44),Z6412,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3165 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z496,Z4468,Z496,Z496⟩,⟨(R u90 Z1432 90),(R (R Z5364 u86 86) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6893,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3327,Z7744,Z3327,Z3327⟩⟩,⟨⟨Z710,(R Z4759 u102 102),Z710,Z710⟩,⟨(R u100 Z1754 100),(R Z5752 u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2668 u36 36),(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z985,Z4995,Z985,Z985⟩,⟨(R Z2053 u36 36),Z6228,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7363 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z318 15),Z4204,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1328 90),Z5169,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z6492 u122 122),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3211,(R (R (R Z7565 u24 24) u88 88) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z543 79),Z4536,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1497 u94 94),(R (R Z5401 u86 86) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,Z7813,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z745 79),Z4805,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R (R Z5816 u102 102) u124 124),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u49 Z2717 49),Z7129,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4044 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,Z5030,Z1048,Z1048⟩,⟨Z2135,Z6300,Z2135,Z2135⟩,⟨(R Z2987 u26 26),(R (R Z7497 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4286 u86 86),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1370,(R Z5245 u124 124),Z1370,Z1370⟩,⟨Z2343,(R Z6568 u122 122),Z2343,Z2343⟩,⟨(R u127 Z3251 127),Z7646,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u68 Z605 68),Z4630,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5601,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6993,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3510⟩,⟨⟨(R u15 Z763 15),Z4877,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),(R Z5868 u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2768,(R Z7195 u104 104),Z2768,Z2768⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4092,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1096,(R Z5064 u102 102),Z1096,Z1096⟩,⟨Z2154,(R (R Z6370 u24 24) u88 88),Z2154,Z2154⟩,⟨Z3082,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z449 65),Z4350,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R Z5301 u124 124),Z1401,Z1401⟩,⟨(R u48 Z2363 48),(R Z6648 u104 104),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3268 63),(R (R Z7704 u94 94) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z4698,Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5678 u102 102) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z7025,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4920,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1939,Z6108,Z1939,Z1939⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7240 u94 94),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z886 u26 26),Z4930,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1944,Z6120,Z1944,Z1944⟩,⟨(R u63 Z2815 63),Z7251,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4110,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R Z5081 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2171,(R (R Z6378 u24 24) u88 88),Z2171,Z2171⟩,⟨Z3124,(R (R Z7522 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z472,Z4422,Z472,Z472⟩,⟨Z1412,(R (R Z5325 u86 86) u124 124),Z1412,Z1412⟩,⟨Z2384,(R Z6669 u122 122),Z2384,Z2384⟩,⟨(R u63 Z3273 63),(R (R Z7715 u94 94) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R Z4732 u124 124),Z689,Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5707 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3849,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z952,Z4959,Z952,Z952⟩,⟨Z2029,(R (R Z6180 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2882 u24 24),(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z284,Z4160,Z284,Z284⟩,⟨(R u90 Z1262 90),(R Z5139 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2236 u108 108),Z6444,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3189,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u90 Z501 90),Z4492,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1454,(R (R Z5382 u86 86) u102 102),Z1454,Z1454⟩,⟨(R u49 Z2515 49),Z6908,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,Z7757,Z3397,Z3397⟩⟩,⟨⟨(R Z720 u94 94),Z4776,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1788 u36 36),(R Z5796 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2673 u36 36),(R (R Z7089 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3976,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u68 Z1004 68),Z5006,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2104,Z6244,Z2104,Z2104⟩,⟨(R u113 Z2952 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4247 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5195 u86 86),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2295,(R Z6520 u94 94),Z2295,Z2295⟩,⟨(R Z3227 u94 94),(R Z7605 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),Z4550,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1508,(R (R Z5410 u86 86) u124 124),Z1508,Z1508⟩,⟨(R u113 Z2537 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3464⟩,⟨⟨(R u79 Z750 79),(R Z4850 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R Z5826 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z7135,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),(R Z4060 u86 86),(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨(R Z1074 u86 86),Z5039,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2140 44),(R Z6348 u122 122),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3018,(R (R Z7503 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4306 u86 86) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R Z5266 u124 124),Z1381,Z1381⟩,⟨(R u48 Z2349 48),Z6588,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3256 127),(R Z7667 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4646,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,(R Z5630 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2570 113),Z7001,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3528⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4887 u124 124),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1928,(R (R Z6048 u24 24) u88 88),Z1928,Z1928⟩,⟨Z2776,(R (R Z7206 u24 24) u88 88),Z2776,Z2776⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z904 90),(R Z4937 u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1977,Z6132,Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z7259,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4120,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,(R (R Z5086 u86 86) u124 124),Z1167,Z1167⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6390 u24 24) u88 88),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3151 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4438,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1418 u26 26),(R (R Z5350 u86 86) u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2397 u112 112),(R Z6700 u122 122),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3299 127),(R (R Z7731 u94 94) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z693,(R Z4742 u102 102),Z693,Z693⟩,⟨(R Z1733 u36 36),(R Z5724 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2636 113),(R Z7075 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z966,(R Z4982 u102 102),Z966,Z966⟩,⟨(R u48 Z2038 48),Z6198,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2886,(R (R Z7316 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4180,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),(R Z5157 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2241,Z6456,Z2241,Z2241⟩,⟨Z3197,(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u90 Z505 90),(R Z4518 u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1471,(R (R Z5387 u86 86) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3413,Z7766,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z726 15),(R Z4788 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1798 100),(R Z5801 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2686,(R (R (R Z7094 u24 24) u88 88) u122 122),Z2686,Z2686⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,⟨Z1011,(R Z5021 u102 102),Z1011,Z1011⟩,⟨Z2112,Z6264,Z2112,Z2112⟩,⟨(R u113 Z2958 113),Z7445,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4266 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1355,(R Z5202 u86 86),Z1355,Z1355⟩,⟨Z2313,Z6540,Z2313,Z2313⟩,⟨(R u63 Z3234 63),(R (R Z7617 u104 104) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z565,(R Z4600 u102 102),Z565,Z565⟩,⟨Z1515,(R Z5473 u102 102),Z1515,Z1515⟩,⟨Z2541,(R Z6975 u104 104),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R u79 Z754 79),(R Z4868 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,Z5838,Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z7149,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z4072,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1083,(R Z5045 u124 124),Z1083,Z1083⟩,⟨(R u44 Z2147 44),(R (R Z6356 u24 24) u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3056 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z429,(R Z4312 u86 86),Z429,Z429⟩,⟨Z1389,(R Z5282 u102 102),Z1389,Z1389⟩,⟨Z2354,(R Z6604 u104 104),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R Z7677 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4668 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R Z5650 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2577 113),(R Z7009 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3543⟩,⟨⟨(R u79 Z790 79),Z4902,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1932,(R Z6076 u104 104),Z1932,Z1932⟩,⟨Z2781,(R (R Z7211 u24 24) u88 88),Z2781,Z2781⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R (R Z4943 u86 86) u102 102),Z922,Z922⟩,⟨(R Z1998 u47 47),Z6148,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u127 Z2849 127),(R Z7276 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z4130,Z261,Z261⟩,⟨(R Z1176 u88 88),(R Z5118 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4462 u124 124),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1425,(R Z5360 u86 86),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6887 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R Z7740 u122 122),Z3323,Z3323⟩⟩,⟨⟨Z704,(R Z4752 u86 86),Z704,Z704⟩,⟨Z1737,Z5737,Z1737,Z1737⟩,⟨Z2654,Z7080,Z2654,Z2654⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,(R Z4989 u124 124),Z972,Z972⟩,⟨(R u48 Z2045 48),Z6220,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7332 u94 94),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4188,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1316 90),(R Z5162 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6486,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3201,(R (R Z7562 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),Z4528,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u94 94),(R (R Z5395 u86 86) u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2529 113),Z6940,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,(R Z7800 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4797 u86 86) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R (R Z5809 u102 102) u124 124),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z7104,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4028,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z5026 u102 102),Z1023,Z1023⟩,⟨Z2131,(R Z6292 u122 122),Z2131,Z2131⟩,⟨Z2976,(R (R Z7491 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z4280 u86 86) u102 102),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1366,Z5236,Z1366,Z1366⟩,⟨Z2326,Z6558,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R (R Z7642 u94 94) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z594,(R Z4618 u102 102),Z594,Z594⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5593,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6986 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨(R u15 Z760 15),(R (R Z4874 u102 102) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),(R Z5855 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2755,(R (R Z7174 u24 24) u88 88),Z2755,Z2755⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4080,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1093,(R Z5054 u124 124),Z1093,Z1093⟩,⟨(R u44 Z2151 44),(R (R Z6364 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3063 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4334 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5292,Z1394,Z1394⟩,⟨(R u48 Z2360 48),(R Z6628 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3265 63),(R Z7697 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4686 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5661 u124 124),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2596 49),(R Z7016 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4912 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1936,(R Z6098 u122 122),Z1936,Z1936⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7220 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3843,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,(R Z4949 u86 86),Z948,Z948⟩,⟨(R Z2024 u104 104),(R Z6168 u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2859,(R (R Z7293 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z269,Z4146,Z269,Z269⟩,⟨Z1181,Z5131,Z1181,Z1181⟩,⟨(R u44 Z2197 44),Z6416,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3166 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4470,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1434 90),(R Z5366 u86 86),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2509 49),(R Z6894 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z7746,Z3328,Z3328⟩⟩,⟨⟨Z712,Z4760,Z712,Z712⟩,⟨(R Z1763 u102 102),(R Z5789 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2669,(R (R Z7085 u24 24) u88 88),Z2669,Z2669⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z995 u4 4) u24 24),Z5001,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z2083,(R Z6232 u122 122),Z2083,Z2083⟩,⟨Z2912,(R (R Z7399 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z4206,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5170 u124 124),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z6497 u94 94),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3217,(R (R (R Z7566 u24 24) u88 88) u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z544 79),Z4542,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,(R Z5402 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,(R Z7839 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),Z4827,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z5817,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u49 Z2719 49),(R Z7130 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,Z5033,Z1063,Z1063⟩,⟨Z2136,Z6302,Z2136,Z2136⟩,⟨(R Z2988 u26 26),(R (R Z7498 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4290 u86 86),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1371,(R Z5249 u102 102),Z1371,Z1371⟩,⟨Z2344,Z6572,Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z7650,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u68 Z608 68),Z4637,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5605,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6994 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R u15 Z764 15),Z4880,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z6032,Z1923,Z1923⟩,⟨Z2769,(R (R Z7202 u24 24) u88 88),Z2769,Z2769⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4096,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1100 u24 24),(R Z5071 u124 124),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2155,(R (R Z6372 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u44 Z3085 44),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4358,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1402,(R Z5305 u124 124),Z1402,Z1402⟩,⟨(R u48 Z2364 48),(R (R Z6652 u104 104) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3269 63),(R Z7706 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,(R Z4704 u124 124),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5679 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z7032,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4921 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1940,Z6112,Z1940,Z1940⟩,⟨Z2806,(R (R Z7241 u94 94) u104 104),Z2806,Z2806⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26573 ok26573)
