import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 1098993765584617552) (lf 57349)) (node (lf 319523) (lf 981877083783626776) (lf 319523) (lf 319523)) (node (lf 5436383245) (lf 9298140915524447191126) (lf 5436383245) (lf 5436383245)) (node (lf 1974385) (lf 6936714439023520940044) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 1135014318951071772) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 1134992876326420508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 882786897200971796) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 7748461254658811691028) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 981891933633462330) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695318) (lf 11543707692) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8389369947) (lf 891817741928415288) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 8117513239619590307878) (lf 3350935) (lf 3350935))) (node (node (lf 51131384569877) (lf 8043483056850111528976) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 123159664394326) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 846766893925957640) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 7231970454783723536440) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 878294295977984016) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 589848) (lf 94569074278532) (lf 94569074278532)) (node (lf 1071978770998018190) (lf 105012755791880) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 120955675049996) (lf 16443662547) (lf 16443662547))) (node (node (lf 95117487743115) (lf 1008900885470511148) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124849165) (lf 102265856147496) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832803989) (lf 909817291058266148) (lf 14832803989) (lf 14832803989)) (node (lf 17249050813) (lf 6936723459416915230756) (lf 17249050813) (lf 17249050813))) (node (node (lf 117108525670533) (lf 954876383787122766) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655833) (lf 7896134299634698403884) (lf 3825655833) (lf 3825655833)) (node (lf 121510733455517) (lf 1044942878508122180) (lf 121510733455517) (lf 121510733455517)) (node (lf 3375385) (lf 107764085456946) (lf 3375385) (lf 3375385))) (node (node (lf 121506840682637) (lf 102264245534736) (lf 121506840682637) (lf 121506840682637)) (node (lf 5704851525) (lf 8043744288718243676218) (lf 5704851525) (lf 5704851525)) (node (lf 66528037642313) (lf 882798990016725000) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162451) (lf 8117477220718175928376) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11074183301) (lf 1080971122617221136) (lf 11074183301) (lf 11074183301)) (node (lf 127005338427527) (lf 981901273039798296) (lf 127005338427527) (lf 127005338427527)) (node (lf 6510223377) (lf 134153237331976) (lf 6510223377) (lf 6510223377)) (node (lf 138554908754132) (lf 7748515293456293724172) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 5301739535) (lf 14228414548) (lf 5301739535) (lf 5301739535)) (node (lf 61026049810471) (lf 981877083783888936) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 990896932791222314) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105535) (lf 801730898994544676) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 1008923975214694486) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 1008901980485648430) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 990907373118521426) (lf 1827035) (lf 1827035)) (node (lf 3309861) (lf 111063291478076) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 79172890853392) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 117655797940296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056427) (lf 882806686598234120) (lf 2056427) (lf 2056427)) (node (lf 3375457) (lf 8117477222917199183932) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40133852209159) (lf 878296495806578716) (lf 40133852209159) (lf 40133852209159)) (node (lf 57728185999369) (lf 774704905868115996) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361361107) (lf 909832137485139980) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259515448) (lf 738671708118220820) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10035389073414974177288) (lf 107214598111286) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11289920813158002606098) (lf 9298140890235679752232) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733373595) (lf 15570821224) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 97867675353126) (lf 1056889) (lf 1056889))) (node (node (lf 10537361547) (lf 756683904919994384) (lf 10537361547) (lf 10537361547)) (node (lf 4094009373) (lf 138550948364346) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 738671705165299720) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 120959835799626) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 963849493148254224) (lf 1318945) (lf 1318945)) (node (lf 50033081278475) (lf 9298122896727891165262) (lf 50033081278475) (lf 50033081278475)) (node (lf 16913399980) (lf 909835981346619400) (lf 16913399980) (lf 16913399980)) (node (lf 3441009) (lf 1044942872669454404) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 9003056058540317540434) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 783720896249823256) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1080983765390327898) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723024) (lf 91268860657676) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13624270987) (lf 878297596391964716) (lf 13624270987) (lf 13624270987)) (node (lf 102815948431499) (lf 8043744272225569259548) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135043605) (lf 105013293219860) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329235005) (lf 7453367392674450538516) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013756563) (lf 102265521111098) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 7822239236948668891180) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 990896933730746424) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293449) (lf 107763548586026) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 756683907067609104) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441222253529727008) (lf 138553095848026) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16040927463) (lf 1044925280483049480) (lf 16040927463) (lf 16040927463)) (node (lf 3342661) (lf 8560136028093227171896) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 878301992559493136) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 16107044888) (lf 56628540153895) (lf 56628540153895)) (node (lf 7583965263) (lf 1564680) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 6936804511016068513804) (lf 16846315731) (lf 16846315731))) (node (node (lf 95118293082253) (lf 13087653934) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 117659019165736) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 1044940127917113380) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980353213) (lf 93469494558756) (lf 16980353213) (lf 16980353213))) (node (node (lf 116558232961156) (lf 1080977171206242382) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639529) (lf 8855446056262632734764) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218653) (lf 945864779774967878) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375389) (lf 134152364916786) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730837) (lf 123154966773776) (lf 121508719730837) (lf 121508719730837)) (node (lf 116561454579844) (lf 1008919572671742024) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807456308923179341512744) (lf 11945787400) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342675) (lf 1098979471933440056) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1006706695) (lf 107212852920344) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 123153356161048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843385361) (lf 738667311078342668) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147447) (lf 7748542315054057996300) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 14631329882) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971431) (lf 1134999473396187176) (lf 131403384971431) (lf 131403384971431)) (node (lf 15034138836) (lf 12819333180) (lf 15034138836) (lf 15034138836)) (node (lf 2023663) (lf 846766895268331556) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 1008926176385433690) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399583387) (lf 116560447045686) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600452128) (lf 1044956066809110620) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162411) (lf 134153036005436) (lf 3162411) (lf 3162411))) (node (node (lf 10551960966120767406094) (lf 8265069165716397735952) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 40136939708425) (lf 131949449314376) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1044936275599491080) (lf 16040943787) (lf 16040943787)) (node (lf 3490145) (lf 9002956967253887303740) (lf 3490145) (lf 3490145)))) (node (node (node (lf 40134926016521) (lf 819744752848519196) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 113260167282716) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605092909203) (lf 945832893937762316) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 93468420816916) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970662170764) (lf 1008906383028650038) (lf 87970662170764) (lf 87970662170764)) (node (lf 133602945163411) (lf 1134999473396580392) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 860290894866645042) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050865) (lf 111061815083046) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 79169669234704) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227884572) (lf 15033172040) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925315) (lf 882786895388639240) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 15570108496) (lf 3359035) (lf 3359035))) (node (node (lf 6509830173) (lf 1008885489422041104) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 8855446074954330406990) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960527) (lf 111056043720712) (lf 7449960527) (lf 7449960527)) (node (lf 3539313) (lf 909835981749305414) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 927836086473162776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929432590) (lf 105014769737770) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952553) (lf 93467883945996) (lf 17248952553) (lf 17248952553))) (node (node (lf 1155085) (lf 94568939323436) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810658) (lf 774711499716657192) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14295916693) (lf 1044916484390510612) (lf 14295916693) (lf 14295916693)) (node (lf 14020102025498824769596) (lf 7748542319452104507412) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 15944596496403) (lf 117660831105096) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 837764093523214380) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 990895278490615868) (lf 68725987057693) (lf 68725987057693)) (node (lf 3457297) (lf 127554758180906) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230805) (lf 8264898028930557345808) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 16107110512) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 828753594659684360) (lf 16040911047) (lf 16040911047)) (node (lf 3162443) (lf 882806687403638840) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 927848735286345744) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 113254932742168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535523123217) (lf 108864469516296) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 8117396131735627300876) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 963877534318641198) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234445) (lf 11275272232) (lf 11611234445) (lf 11611234445)) (node (lf 12618104422856248672278) (lf 860285396771553322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056863) (lf 103365099356196) (lf 1056863) (lf 1056863))) (node (node (lf 1677910023) (lf 963886881576763476) (lf 1677910023) (lf 1677910023)) (node (lf 12416630952) (lf 102266258800686) (lf 12416630952) (lf 12416630952)) (node (lf 1135028616763703452) (lf 1098987173548294214) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3522845) (lf 111063023042616) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939732) (lf 7896044212248988041232) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 47834057990151) (lf 963886874261880904) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033582760) (lf 13288128520) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473751) (lf 7453367414664683094076) (lf 3473751) (lf 3473751)))) (node (node (node (lf 4765048839) (lf 107214597963800) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 7895963154052764991516) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033618214931) (lf 860285394758287372) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 990868890010124300) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 16107724912) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664260774) (lf 8265096200508301541416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1835220) (lf 13557555274) (lf 1835220) (lf 1835220)) (node (lf 9445859000902036996286) (lf 8117477209723059650596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345598984) (lf 1135026965952036954) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 138550679928886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821469) (lf 747674506507681800) (lf 17248821469) (lf 17248821469)) (node (lf 3457325) (lf 115461874925636) (lf 3457325) (lf 3457325))) (node (node (lf 1564833) (lf 8043735258429244735504) (lf 1564833) (lf 1564833)) (node (lf 57729796874309) (lf 8265096221399022469198) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980517099) (lf 990895278289027080) (lf 16980517099) (lf 16980517099)) (node (lf 3260771) (lf 891820483728162884) (lf 3260771) (lf 3260771)))) (node (node (node (lf 79791760605869319544422404) (lf 927848736091652124) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044936279962468516) (lf 10469965852) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929206032956583854226) (lf 1044912086343999500) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599027) (lf 107762072190996) (lf 16980599027) (lf 16980599027))) (node (node (lf 10738606222) (lf 1135014320695902262) (lf 10738606222) (lf 10738606222)) (node (lf 1089971177395601554) (lf 783720901215895596) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 909832140035276850) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 127554489745446) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 981863889643962384) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 123159127523406) (lf 139100905906333) (lf 139100905906333)) (node (lf 1089999768120737954) (lf 945837291111350280) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3350935) (lf 134154512400466) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 774704900767711256) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 8265105231896812109908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 990907372917112840) (lf 16175194319) (lf 16175194319)) (node (lf 3342709) (lf 945866977925791818) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335431) (lf 89619861536784) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 1008900880973791256) (lf 95119098552453) (lf 95119098552453)) (node (lf 131405532684431) (lf 107764958093380) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 107761535320076) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946296333) (lf 954870334929666092) (lf 1946296333) (lf 1946296333)) (node (lf 1417261) (lf 95668786282536) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 882810541331480612) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598973) (lf 1098959680724140052) (lf 16980598973) (lf 16980598973))) (node (node (lf 10182981044251920580612) (lf 123158389325896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 981879282807144492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709890978005) (lf 909834883244310596) (lf 123709890978005) (lf 123709890978005)) (node (lf 3195157) (lf 8117477213021594533930) (lf 3195157) (lf 3195157))) (node (node (lf 88521223348365) (lf 774698305577123856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 1008906380142968886) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 11408850952) (lf 15503777959) (lf 15503777959)) (node (lf 3408207) (lf 9002893914660080746552) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630814725) (lf 963877532305375248) (lf 4630814725) (lf 4630814725)) (node (lf 127005338443943) (lf 8053653528) (lf 127005338443943) (lf 127005338443943)) (node (lf 6510223433) (lf 120959097602056) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576213) (lf 8117414146134136815628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171471) (lf 589859) (lf 1171471) (lf 1171471)) (node (lf 12684992653) (lf 837761894499958824) (lf 12684992653) (lf 12684992653)) (node (lf 14430134423) (lf 891817740988891178) (lf 14430134423) (lf 14430134423)) (node (lf 14093889000144529899614) (lf 11006509092) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12282159251) (lf 1080980471888609364) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 11677925422) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1098989372571549770) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 127555697705016) (lf 3522847) (lf 3522847))) (node (node (lf 270363) (lf 963849490866438160) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 116556286296136) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 16375513096) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 9002893916859104002108) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 117660831105048) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 9297915703657241051164) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222074355730) (lf 882810539720867852) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528440393833) (lf 8560280119092047478796) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7600842263877932630150) (lf 1597560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 8043744278822639026216) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1826896) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067553) (lf 8117513238520078680100) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644179) (lf 131952335061104) (lf 3959644179) (lf 3959644179)) (node (lf 4094124077) (lf 119859250413626) (lf 4094124077) (lf 4094124077)) (node (lf 942183) (lf 76971182751752) (lf 942183) (lf 942183)) (node (lf 3162419) (lf 13288210502) (lf 3162419) (lf 3162419))) (node (node (lf 1826971) (lf 9298113855443775946768) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 8043744299713359953998) (lf 1663051) (lf 1663051)) (node (lf 16913400042) (lf 107757508788232) (lf 16913400042) (lf 16913400042)) (node (lf 3211625) (lf 7748542345840383574084) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033287691) (lf 1008895937198424092) (lf 5033287691) (lf 5033287691)) (node (lf 32438747504683) (lf 954848888547246108) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045651) (lf 860285395295158292) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 120956211920916) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 954865386523361338) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 116559775957036) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1044940128856637490) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260675) (lf 828753596270444582) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 702640711539064848) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135011022429847708) (lf 123159530176596) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564549) (lf 747687700647411720) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 828760193340211250) (lf 3473729) (lf 3473729))) (node (node (lf 15100813469) (lf 819747494782369816) (lf 15100813469) (lf 15100813469)) (node (lf 6241738821) (lf 1080980466855444564) (lf 6241738821) (lf 6241738821)) (node (lf 16040911055) (lf 7231790286609372577804) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 9002956974950468698186) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 1044956066809086032) (lf 155653)) (node (lf 352291) (lf 1080956277062172696) (lf 352291) (lf 352291)) (node (lf 6241787917) (lf 8855446079352376918102) (lf 6241787917) (lf 6241787917)) (node (lf 13577380161132323209296) (lf 8117306059743079727116) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476770955) (lf 878296496611885096) (lf 11476770955) (lf 11476770955)) (node (lf 102816082665643) (lf 7822347314543632957468) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045637) (lf 891817739512496148) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 9002839851673342902292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 1008908582051905594) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968597014) (lf 138550008840236) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6241869853) (lf 105015709139000) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 97867943788586) (lf 3482023) (lf 3482023))) (node (node (lf 51131384569869) (lf 8264843985735028801552) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 14362280022) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 909817289648668680) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 7305757431078695960632) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 774708755769425936) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 14227767320) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 76972189384712) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 127552744914956) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293049483) (lf 1080958479508570156) (lf 95118293049483) (lf 95118293049483)) (node (lf 1351112876580225036) (lf 11274879016) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 16443416773) (lf 945846088077295652) (lf 16443416773) (lf 16443416773)) (node (lf 16980549853) (lf 747687703466000420) (lf 16980549853) (lf 16980549853))) (node (node (lf 85771907383428) (lf 963883583041880142) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 927836089292013612) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 1044942872669577284) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424537) (lf 11946033202) (lf 3424537) (lf 3424537))) (node (node (lf 121508719763613) (lf 9664266256) (lf 121508719763613) (lf 121508719763613)) (node (lf 97926681115941660810297348) (lf 954876376337989704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 990885382684229640) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227987) (lf 945857082321141816) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13221666949) (lf 107212048367632) (lf 13221666949) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 116556286296088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965201) (lf 860268902083624972) (lf 7583965201) (lf 7583965201)) (node (lf 16913440980) (lf 8117450174931155845132) (lf 16913440980) (lf 16913440980))) (node (node (lf 3154239499) (lf 14228676692) (lf 3154239499) (lf 3154239499)) (node (lf 1360147563759878158) (lf 1008898681950765096) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 9076798001593970114710) (lf 1098983323848310826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 6936804524210208047140) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 1008923977362178134) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446281242) (lf 1080959575597318190) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1827031) (lf 1044950569250971730) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 12617121852) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 1134986279256653840) (lf 221199) (lf 221199)) (node (lf 1035945575395639430) (lf 1135024762163740744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925323) (lf 891813885987192840) (lf 1925323) (lf 1925323)) (node (lf 3408225) (lf 990895278289190972) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13745036271621) (lf 878297595318222876) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168335525) (lf 100066027552796) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410819158163) (lf 909804096918732812) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259417144) (lf 8117306064141126238228) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10035389081661512728588) (lf 927848737836482614) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11289920815357025861650) (lf 8855446054063609479208) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139035) (lf 16376127604) (lf 138003542139035) (lf 138003542139035)) (node (lf 8657969249) (lf 101166210285606) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550643867) (lf 774698303697911824) (lf 12550643867) (lf 12550643867)) (node (lf 8389107757) (lf 13825065032) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 765693303332175880) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 134153975529546) (lf 3424567) (lf 3424567))) (node (node (lf 2214830105) (lf 9298122862643030704144) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 8265123242996786741326) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 108857020432392) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 1098986069003206724) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 9003056064037875679324) (lf 1106053)) (node (lf 1400995) (lf 11543085080) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 12818571272) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 6789149493632830849036) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476885643) (lf 11544059948) (lf 11476885643) (lf 11476885643)) (node (lf 129205167038635) (lf 9298140883638609985564) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832804051) (lf 945837291984273428) (lf 14832804051) (lf 14832804051)) (node (lf 14020102025499227619420) (lf 882786896194338836) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14161436819) (lf 1135014320964337722) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 1044940129259290680) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326217) (lf 108863060230186) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736230924) (lf 7600815242275805528080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 175930450870304) (lf 131956428636256) (lf 175930450870304) (lf 175930450870304)) (node (lf 16577798375) (lf 1098968476816801800) (lf 16577798375) (lf 16577798375)) (node (lf 3162439) (lf 9002857885863061717048) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 837759150552727568) (lf 1409359877) (lf 1409359877)) (node (lf 56627600613383) (lf 983064) (lf 56627600613383) (lf 56627600613383)) (node (lf 5436465169) (lf 105015306240008) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 7231952416195958210572) (lf 16846315699) (lf 16846315699))) (node (node (lf 95118293049477) (lf 878301994572759086) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234469) (lf 119858042454056) (lf 11611234469) (lf 11611234469)) (node (lf 134705007206549) (lf 1044925280483532836) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445872513900345000124) (lf 765702101975515172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 954848892909928580) (lf 1080977173353726030) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639513) (lf 1008900882584829996) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 990900782491205702) (lf 139103053717661) (lf 139103053717661)) (node (lf 3391773) (lf 103366441533496) (lf 3391773) (lf 3391773))) (node (node (lf 121508719730829) (lf 131951059927056) (lf 121508719730829) (lf 121508719730829)) (node (lf 116561454579844) (lf 1080977167783411784) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807751456828358694338600) (lf 12348489736) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359063) (lf 8117513249515194957880) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617319431) (lf 94568939094040) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 92369446043676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192721) (lf 860280996711710732) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 8117477196528920117260) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 15033720928) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 8265069178910537269288) (lf 131403384971407) (lf 131403384971407)) (node (lf 15034138836) (lf 12617244732) (lf 15034138836) (lf 15034138836)) (node (lf 2023615) (lf 8117414159328276348964) (lf 2023615) (lf 2023615))) (node (node (lf 84626873552489231146975240) (lf 1080983768276009050) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393259) (lf 119858981978166) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 1098999268176199772) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244331) (lf 108864805060676) (lf 3244331) (lf 3244331))) (node (node (lf 1319067) (lf 927820696129224720) (lf 1319067) (lf 1319067)) (node (lf 57729796874311) (lf 1135039055815114824) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250187) (lf 882808885621522440) (lf 16846250187) (lf 16846250187)) (node (lf 3514795) (lf 8560280145480326545468) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 878301993364799516) (lf 40134926082057) (lf 40134926082057)) (node (lf 101166412513444) (lf 116558702215196) (lf 101166412513444) (lf 101166412513444)) (node (lf 133605361344659) (lf 990896930777956364) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615675) (lf 97866467393556) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970662170764) (lf 1008913531129298998) (lf 87970662170764) (lf 87970662170764)) (node (lf 133603213598867) (lf 95669054717996) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 882810542271004722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050849) (lf 11140726822) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 927820693310210064) (lf 12550627467) (lf 12550627467)) (node (lf 103916399599773) (lf 16107044936) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925283) (lf 891794094777597960) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 16375513168) (lf 3391803) (lf 3391803))) (node (node (lf 2214797329) (lf 9298167898639304491024) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 9298167932724164952142) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449731119) (lf 1098989367538040840) (lf 7449731119) (lf 7449731119)) (node (lf 3178869) (lf 7748542346939895201862) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 954857684640038936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 131405532717255) (lf 105015306608690) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 97865930522636) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 24740957888523) (lf 927836092177694764) (lf 24740957888523) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 8043555127638289121320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206611) (lf 1098983322371915796) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599029) (lf 9002920916466635718676) (lf 16980599029) (lf 16980599029))) (node (node (lf 46730922074131) (lf 119857706909768) (lf 46730922074131) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 927836086473392172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 1098983325056270396) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 134151828045866) (lf 3490065) (lf 3490065))) (node (node (lf 103914386186381) (lf 8855193839290336739344) (lf 103914386186381) (lf 103914386186381)) (node (lf 614467) (lf 16912449656) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 846767993437601800) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 7748515317645549535288) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 954852740864573456) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 116553870278680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 108858027065352) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867093) (lf 8560117989505461846028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774704907479523466) (lf 1080971124630487086) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915460010125) (lf 138549740404776) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248573974) (lf 846770194809847850) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007727) (lf 107763145932836) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 981901280086278228) (lf 3691192343) (lf 3691192343)) (node (lf 1515702) (lf 11677532206) (lf 1515702) (lf 1515702)) (node (lf 1135030266232471708) (lf 945866978798223434) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3359007) (lf 12348686392) (lf 3359007) (lf 3359007))) (node (node (lf 8117414157133615939724) (lf 8264979093723850162192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687883271) (lf 981901273039798344) (lf 56630687883271) (lf 56630687883271)) (node (lf 131957033582760) (lf 655368) (lf 131957033582760) (lf 131957033582760)) (node (lf 3490135) (lf 882808886426894396) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208351879) (lf 13086818328) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 8264898035527627112476) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222141603906) (lf 860288693293219852) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 1044912086343876620) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 983075) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 8855392010868080934952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 13556768842) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 945846087204864036) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 1080987066810892384) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 12482838586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304993) (lf 9395339272) (lf 15101304993) (lf 15101304993)) (node (lf 3359023) (lf 120959433146436) (lf 3359023) (lf 3359023))) (node (node (lf 1269911) (lf 8265096187314162008080) (lf 1269911) (lf 1269911)) (node (lf 44535120437257) (lf 8855392031758801862734) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175161517) (lf 1044938474622779400) (lf 16175161517) (lf 16175161517)) (node (lf 3309923) (lf 8560181070686570725444) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1138699) (lf 954870333855924252) (lf 1138699) (lf 1138699)) (node (lf 127555698237606) (lf 138548935098396) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206034056095482002) (lf 1098983321835044876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 111060607123476) (lf 16980599019) (lf 16980599019))) (node (node (lf 10738606220) (lf 107214866546746) (lf 10738606220) (lf 10738606220)) (node (lf 1089973376418857106) (lf 102266124582956) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817045) (lf 105015306485810) (lf 53332555817045) (lf 53332555817045)) (node (lf 3187075) (lf 134151559610406) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1008885487810838544) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332482716) (lf 131955220676686) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852597349) (lf 990873288056143880) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 127558113624156) (lf 3375425) (lf 3375425))) (node (node (lf 6509830161) (lf 85766739034136) (lf 6509830161) (lf 6509830161)) (node (lf 5436432453) (lf 8265123246295321624660) (lf 5436432453) (lf 5436432453)) (node (lf 16175194287) (lf 1098999263142838280) (lf 16175194287) (lf 16175194287)) (node (lf 3252619) (lf 990902974870585418) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 107212047581200) (lf 1204363) (lf 1204363)) (node (lf 94569275629730) (lf 94566053412888) (lf 94569275629730) (lf 94569275629730)) (node (lf 1071978770998051014) (lf 115461539487826) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 111060070252556) (lf 7718199347) (lf 7718199347))) (node (node (lf 3020038157) (lf 963864889196724268) (lf 3020038157) (lf 3020038157)) (node (lf 33538124898341) (lf 783718698971414568) (lf 33538124898341) (lf 33538124898341)) (node (lf 134704470319253) (lf 882795693293994020) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249050869) (lf 8117513229723985657876) (lf 17249050869) (lf 17249050869))) (node (node (lf 10182981046450943836164) (lf 131954482479176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 1008900880974020652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 945863686705791044) (lf 139103322218715) (lf 139103322218715)) (node (lf 3277077) (lf 990885382684540970) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638229) (lf 8264916043329066860560) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 954865381221662778) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 801734195516096520) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440975) (lf 891813886658396216) (lf 3440975) (lf 3440975)))) (node (node (node (lf 10000375941) (lf 1008895936393117712) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 954876376337989656) (lf 100616656707719) (lf 100616656707719)) (node (lf 7583965257) (lf 120952655151112) (lf 7583965257) (lf 7583965257)) (node (lf 138554908754132) (lf 8560136003903971360780) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1140973579) (lf 1335368) (lf 1140973579) (lf 1140973579)) (node (lf 846771849111306380) (lf 927833887450136616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16577650887) (lf 909832139498405930) (lf 16577650887) (lf 16577650887)) (node (lf 2105595) (lf 120957285662756) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 116561319755860) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 7822239238048180518958) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 115461539381328) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 134152767569976) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 981863889644355600) (lf 270359) (lf 270359)) (node (lf 118211393151111) (lf 981902372551442504) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266891) (lf 990889780730806280) (lf 8255266891) (lf 8255266891)) (node (lf 3490139) (lf 891816085681651772) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 119859854393368) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 94568469331996) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953392339) (lf 882782499154460684) (lf 120410953392339) (lf 120410953392339)) (node (lf 70926621122665) (lf 9003001976861882023948) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (node (lf 32439284424723) (lf 8855401018067335692328) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 14093639762) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056893) (lf 8560235096289913225252) (lf 1056893) (lf 1056893))) (node (node (lf 6107127819) (lf 131954482544752) (lf 6107127819) (lf 6107127819)) (node (lf 4094124061) (lf 123157785346106) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 990868890009567240) (lf 942187) (lf 942187)) (node (lf 3227955) (lf 134153707094086) (lf 3227955) (lf 3227955))) (node (node (lf 1237135) (lf 8043744265628499492880) (lf 1237135) (lf 1237135)) (node (lf 6107553867) (lf 8265105228598277226574) (lf 6107553867) (lf 6107553867)) (node (lf 138554573144236) (lf 945863679390810120) (lf 138554573144236) (lf 138554573144236)) (node (lf 3309929) (lf 8117477227315245695044) (lf 3309929) (lf 3309929)))) (node (node (node (lf 5033385995) (lf 1080953531236483100) (lf 5033385995) (lf 5033385995)) (node (lf 32438613270539) (lf 963856087936204828) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132995624981) (lf 860288693830090772) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 127553281785876) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 963872585778118714) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 119858310889516) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241869909) (lf 1098983324385181746) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 8560118003799113007142) (lf 3285391) (lf 3285391))) (node (node (lf 33537319477269) (lf 7600761199080276983824) (lf 33537319477269) (lf 33537319477269)) (node (lf 1135011022429847708) (lf 131955623329876) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564517) (lf 765702099425329160) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 882803388868755506) (lf 3506497) (lf 3506497))) (node (node (lf 15100813457) (lf 92363808899096) (lf 15100813457) (lf 15100813457)) (node (lf 5033730061) (lf 8265123247394833252438) (lf 5033730061) (lf 5033730061)) (node (lf 16040911023) (lf 666609716033650700) (lf 16040911023) (lf 16040911023)) (node (lf 3506553) (lf 9003002010946742485066) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 8560280157574954451026) (lf 286725)) (node (lf 417827) (lf 92367030124568) (lf 417827) (lf 417827)) (node (lf 6241689613) (lf 9298167937122211463254) (lf 6241689613) (lf 6241689613)) (node (lf 1657395039200723048) (lf 8560027917512914272268) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624254603) (lf 92363808899107) (lf 13624254603) (lf 13624254603)) (node (lf 96218878664843) (lf 8043708243428550230044) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995510293) (lf 909832138022010900) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 846758099175309332) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 1008913531397734458) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 819749695013699628) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 101161445752888) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 101166478721066) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280084) (lf 6346436645261274316816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 175925887434784) (lf 123159932829786) (lf 175925887434784) (lf 175925887434784)) (node (lf 7449927719) (lf 90165322481672) (lf 7449927719) (lf 7449927719)) (node (lf 3260741) (lf 7453331383668640809016) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 14630469656) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465225) (lf 105014366601224) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 134149814779916) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720901) (lf 94568939716652) (lf 86321394720901) (lf 86321394720901)) (node (lf 1351112876580175884) (lf 113260972589096) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14295802005) (lf 990896932388569124) (lf 14295802005) (lf 14295802005)) (node (lf 16980549821) (lf 8117315080136474017828) (lf 16980549821) (lf 16980549821))) (node (node (lf 954848892909928580) (lf 1008919577168183374) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136281) (lf 963864886311043116) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218709) (lf 1098986074036666436) (lf 139103322218709) (lf 139103322218709)) (node (lf 3490073) (lf 120958225186866) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 113259361976336) (lf 103914386137229) (lf 103914386137229)) (node (lf 14228693186) (lf 963883575726948424) (lf 14228693186) (lf 14228693186)) (node (lf 62129453998121) (lf 1044928579017981960) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277139) (lf 990893079265935416) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221798021) (lf 1135014318145765392) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707362447522) (lf 981902372551442456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62128917192777) (lf 666609717040283660) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 9002893890470824935436) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 14362894422) (lf 5301985295) (lf 5301985295)) (node (lf 1360147563759845390) (lf 1080956277062434856) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 15101255893) (lf 12819251250) (lf 15101255893) (lf 15101255893)) (node (lf 2056431) (lf 828752496758816804) (lf 2056431) (lf 2056431))) (node (node (lf 13745439023113) (lf 1080981571400237142) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104750433446215706) (lf 102266795671606) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1827023) (lf 1098993770618060882) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 120958896275516) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 7822347307946563190800) (lf 188431) (lf 188431)) (node (lf 44535120453701) (lf 1008926169741606984) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925291) (lf 101160438923272) (lf 1925291) (lf 1925291)) (node (lf 3440993) (lf 1044938474622943292) (lf 3440993) (lf 3440993)))) (node (node (node (lf 22541666230281) (lf 10940022812) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 102265050841116) (lf 128104447402149) (lf 128104447402149)) (node (lf 133604958691475) (lf 105012756348940) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070710125199416) (lf 8560027921910960783380) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035389081661512728584) (lf 954870335600754742) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 102816619585683) (lf 9298167911833444024360) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 16375513183) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056881) (lf 103365233573926) (lf 1056881) (lf 1056881))) (node (node (lf 14698127515) (lf 9663873040) (lf 14698127515) (lf 14698127515)) (node (lf 8389107741) (lf 14227767368) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 9932275720) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 14093533264) (lf 3506487) (lf 3506487))) (node (node (lf 2214830097) (lf 8265123208911926280208) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 981897976518230094) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 990900775847247880) (lf 7584211023) (lf 7584211023)) (node (lf 3482023) (lf 8117513256112264724548) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 819749693805658136) (lf 1466531) (lf 1466531)) (node (lf 61028331806791) (lf 105012756471820) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657395039200673872) (lf 6936723446222775697420) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 13624369291) (lf 819749701120606252) (lf 13624369291) (lf 13624369291)) (node (lf 129205167055019) (lf 1080949680529866780) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916741) (lf 990896931314827284) (lf 14295916741) (lf 14295916741)) (node (lf 114852675792889672658288700) (lf 8117450179329202356244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7748434236364146507923) (lf 113262784528456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 8264961094718503436332) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 882808887433527356) (lf 8389402717) (lf 8389402717)) (node (lf 3375377) (lf 111062083518506) (lf 3375377) (lf 3375377))) (node (node (lf 86322065875085) (lf 7822176171160722800656) (lf 86322065875085) (lf 86322065875085)) (node (lf 175930450837536) (lf 15033368672) (lf 175930450837536) (lf 175930450837536)) (node (lf 15638257863) (lf 765703198936973320) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 7305793459875714990136) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 107212047974416) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199943) (lf 1008906378532012056) (lf 30239724199943) (lf 30239724199943)) (node (lf 53331750412361) (lf 105015708942344) (lf 53331750412361) (lf 53331750412361)) (node (lf 16309182643) (lf 7453313345080875483148) (lf 16309182643) (lf 16309182643))) (node (node (lf 6346382602072256233604) (lf 927848737299611694) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 123156577386536) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002017000365523092) (lf 12819152934) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1056891) (lf 97867541135396) (lf 1056891) (lf 1056891))) (node (node (lf 116558702747780) (lf 113262784872526) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279021593) (lf 9298167914032467279916) (lf 66524279021593) (lf 66524279021593)) (node (lf 1008927827197329564) (lf 1044943978019749958) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3440925) (lf 107764488110136) (lf 3440925) (lf 3440925))) (node (node (lf 6936696433977169445004) (lf 9664659472) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 113257751363656) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 12616957960) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408215) (lf 9002956965054864048184) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764803079) (lf 1335320) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 756690504137375772) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 12818939916) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 9002920912068589207564) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (node (lf 131403384938639) (lf 8855364989270316662824) (lf 131403384938639) (lf 131403384938639)) (node (lf 1753300) (lf 13154902084) (lf 1753300) (lf 1753300)) (node (lf 1958111) (lf 8560136017098110894116) (lf 1958111) (lf 1958111))) (node (node (lf 10330320810210796666888) (lf 1080983770423492698) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7010609527555859234970) (lf 131953610063926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 666609712007053320) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375405) (lf 111063828348996) (lf 3375405) (lf 3375405))) (node (node (lf 1319063) (lf 9298086833846011674640) (lf 1319063) (lf 1319063)) (node (lf 44535120453641) (lf 7896161339924160348238) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250155) (lf 891816085010481160) (lf 16846250155) (lf 16846250155)) (node (lf 3539297) (lf 9003002003250161090620) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79790579942186610048679940) (lf 837759151358033948) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044936279962468516) (lf 123155772080156) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8043744303020015894674) (lf 990868890211549196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332411) (lf 101165002326036) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731948684) (lf 1080963977066709046) (lf 9731948684) (lf 9731948684)) (node (lf 837769598262853778) (lf 783720897994670124) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 882803389875388466) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 115459861659686) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111115) (lf 954842291477086224) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021037) (lf 983112) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 909808493555515400) (lf 1990851) (lf 1990851)) (node (lf 3440955) (lf 120960372670546) (lf 3440955) (lf 3440955))) (node (node (lf 270361) (lf 1080943083460100112) (lf 270361) (lf 270361)) (node (lf 1053955576127045770) (lf 1080977168320561230) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194347) (lf 120952453726216) (lf 16175194347) (lf 16175194347)) (node (lf 3277173) (lf 990900775847329862) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 10773348921001831055364) (lf 963864884028997656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 105015709261880) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 101164465455116) (lf 1990771) (lf 1990771))) (node (node (lf 1946263563) (lf 927848737165393964) (lf 1946263563) (lf 1946263563)) (node (lf 8633913990596238000266) (lf 8264916056523206393896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510330785941) (lf 12819136548) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067245789) (lf 990873288056635412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944596496389) (lf 119859854393416) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 954857684640268332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 891820484734795844) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 828755795293700138) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230797) (lf 9297915697060171284496) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 7822257256844736544822) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 91264834125832) (lf 16577781959) (lf 16577781959)) (node (lf 3391821) (lf 8117450199120411656248) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 954870333050617872) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 117653516124184) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750412305) (lf 111063492804616) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 7231970430594467725324) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 774704907278172292) (lf 1135014320159031342) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992677) (lf 819747495990444072) (lf 12684992677) (lf 12684992677)) (node (lf 14430134471) (lf 882810541734133802) (lf 14430134471) (lf 14430134471)) (node (lf 974959) (lf 108862657576996) (lf 974959) (lf 974959))) (node (node (lf 5838675991) (lf 1008922875703066708) (lf 5838675991) (lf 5838675991)) (node (lf 12416630952) (lf 116559910174766) (lf 12416630952) (lf 12416630952)) (node (lf 1826911) (lf 990902975072010314) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 115461069619256) (lf 3473695) (lf 3473695))) (node (node (lf 8117414155484147122316) (lf 927820693310603280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 1008922871206674504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249640) (lf 14764703752) (lf 15638249640) (lf 15638249640)) (node (lf 3539287) (lf 8117450201319434911804) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355835527) (lf 113262784528408) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 8855193845887406506012) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 860290892316508172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 1098955282677628940) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 1335416) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664227982) (lf 954855488033030184) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278219) (lf 1564752) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067577) (lf 1044925280483409956) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 123156242038880) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 113262180548666) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 828739301008310280) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408175) (lf 127556503011396) (lf 3408175) (lf 3408175))) (node (node (lf 1269903) (lf 8855391997673941401616) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 954876378753957966) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980467885) (lf 1098981670956531720) (lf 16980467885) (lf 16980467885)) (node (lf 3342691) (lf 9002902928456405270596) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2885787659) (lf 963877533110681628) (lf 2885787659) (lf 2885787659)) (node (lf 127555698237604) (lf 837755297430192156) (lf 127555698237604) (lf 127555698237604)) (node (lf 1744981) (lf 860280997248581652) (lf 1744981) (lf 1744981)) (node (lf 16980599003) (lf 9932767252) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 927843788759089210) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 11543314476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321755) (lf 945860937054306354) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 6936804525309719674918) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 1080943082922508304) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150198956) (lf 13825409102) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047258181) (lf 1044916484389896200) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 134155183489116) (lf 3408193) (lf 3408193))) (node (node (lf 794657) (lf 774711497837576216) (lf 794657) (lf 794657)) (node (lf 6241787979) (lf 981901275053113428) (lf 6241787979) (lf 6241787979)) (node (lf 16040943823) (lf 6051198665889813790732) (lf 16040943823) (lf 16040943823)) (node (lf 3375481) (lf 1098989367538090058) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335435) (lf 734172510832263184) (lf 1335435) (lf 1335435)) (node (lf 774711505958748292) (lf 1135001672419213336) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 999912930287337614) (lf 127556167467103) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 9395896332) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020136461) (lf 981879287706239020) (lf 3020136461) (lf 3020136461)) (node (lf 24741897609229) (lf 8264925063722461151272) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804037) (lf 891817740586237988) (lf 14832804037) (lf 14832804037)) (node (lf 141304224719069) (lf 91270471270436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981046451145187332) (lf 13087211592) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515577) (lf 94566053642284) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 945863680263340100) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293461) (lf 101167015591986) (lf 3293461) (lf 3293461))) (node (node (lf 121506840682645) (lf 8855211853688846254096) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 963872580610621498) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 828755793682972680) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 8560181064089500958776) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074117765) (lf 1008885487811190800) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 981897974504865816) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416017) (lf 127556167467016) (lf 5436416017) (lf 5436416017)) (node (lf 16913441010) (lf 9002857861673805905932) (lf 16913441010) (lf 16913441010))) (node (node (lf 1140973575) (lf 1597512) (lf 1140973575) (lf 1140973575)) (node (lf 1433647) (lf 954855485617012776) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 105014769614890) (lf 14430036119) (lf 14430036119)) (node (lf 2105591) (lf 127554355527716) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 1135023667417153620) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232299) (lf 7822257252446690033710) (lf 67624059232299) (lf 67624059232299)) (node (lf 778319) (lf 120959097602128) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 107764756545596) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 1008885487811231760) (lf 270351) (lf 270351)) (node (lf 1035945575865442498) (lf 1008923970718318664) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 1098976173398310920) (lf 7181262891) (lf 7181262891)) (node (lf 3539291) (lf 909830484191166524) (lf 3539291) (lf 3539291)))) (node (node (node (lf 891803995751956615) (lf 13087211544) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 57728185999397) (lf 774704902646890524) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605092925651) (lf 891817738975625228) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306077753) (lf 9003056020057410568204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44531361882121) (lf 16913031292) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225878470707) (lf 8265123222106065813544) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 14765514844) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034801) (lf 8560280132286187012132) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 138551552344184) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 131953878499386) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 1044912086343319560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309875) (lf 13556645962) (lf 3309875) (lf 3309875))) (node (node (lf 1564815) (lf 8265105194513416765456) (lf 1564815) (lf 1564815)) (node (lf 7181295691) (lf 8855401038958056620110) (lf 7181295691) (lf 7181295691)) (node (lf 16108044460) (lf 990899676335603720) (lf 16108044460) (lf 16108044460)) (node (lf 3285391) (lf 9002920942854914785348) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033517067) (lf 1080971123422527516) (lf 5033517067) (lf 5033517067)) (node (lf 58827831877675) (lf 1008892084880998428) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327135158341) (lf 846758100181942292) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 134150351650836) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570207763) (lf 963877535123947578) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 123156845821996) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 860290895269298232) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 8560136018197622521894) (lf 3293443) (lf 3293443))) (node (node (lf 33537050976269) (lf 7822122127965194256400) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150084252) (lf 14228062292) (lf 138551150084252) (lf 138551150084252)) (node (lf 6778560549) (lf 11006148616) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 990889780731052082) (lf 3522881) (lf 3522881))) (node (node (lf 123156108116112) (lf 927833887449874456) (lf 123156108116112) (lf 123156108116112)) (node (lf 6241738765) (lf 8855419057754612645974) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 8559955859918876213260) (lf 16040714415) (lf 16040714415)) (node (lf 3539321) (lf 9003056054142271029322) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 9003002015344788996178) (lf 155655)) (node (lf 1351843) (lf 1134999473395925016) (lf 1351843) (lf 1351843)) (node (lf 1495245659191148556) (lf 8855446081551400173658) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 1657386792662138960) (lf 9002749775282748817420) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11476787339) (lf 92363809120296) (lf 11476787339) (lf 11476787339)) (node (lf 129204361732267) (lf 8855364982673246896156) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045589) (lf 909808494965243924) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926889558077) (lf 9002857866071852417044) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14161191059) (lf 1080966176089964602) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 7600878308063751618604) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 945860937456959544) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 103365502009386) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 92368640737296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 175930450870328) (lf 14630715482) (lf 175930450870328) (lf 175930450870328)) (node (lf 6912794663) (lf 990882084149297160) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 846777890384609336) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (node (lf 30239321546759) (lf 15033171992) (lf 30239321546759) (lf 30239321546759)) (node (lf 6510223439) (lf 105014769303560) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 6936777489418304241676) (lf 16577880243) (lf 16577880243))) (node (node (lf 95117487743109) (lf 11678277678) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059301) (lf 116559507521576) (lf 103915460059301) (lf 103915460059301)) (node (lf 16443416725) (lf 990882084351082532) (lf 16443416725) (lf 16443416725)) (node (lf 139104664395965) (lf 8560036937906308562980) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 116558702747794) (lf 1008919579315667022) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825541145) (lf 981879284820557868) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 909835989198389318) (lf 123709890928797) (lf 123709890928797)) (node (lf 3522841) (lf 127555295051826) (lf 3522841) (lf 3522841))) (node (node (lf 121506572181645) (lf 116557896908816) (lf 121506572181645) (lf 121506572181645)) (node (lf 13222035588) (lf 981897974504865864) (lf 13222035588) (lf 13222035588)) (node (lf 66527500509225) (lf 1098971775351734280) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293523) (lf 1044936275599687736) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1105927) (lf 89620666875928) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 1080983764853276696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750363153) (lf 860277698176778252) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 9002902897670079692812) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 14631067738) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 92367030386728) (lf 96218744414351) (lf 96218744414351)) (node (lf 15034138836) (lf 12819300408) (lf 15034138836) (lf 15034138836)) (node (lf 2056383) (lf 8560118002699601379364) (lf 2056383) (lf 2056383))) (node (node (lf 18143619751945) (lf 1135024766928781398) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648939) (lf 12214403126) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695248) (lf 1044956072647655516) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326247) (lf 127555966140476) (lf 3326247) (lf 3326247))) (node (node (lf 778263) (lf 7896134284241535614992) (lf 778263) (lf 778263)) (node (lf 57729259987013) (lf 1080987063388209224) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 990893079265738760) (lf 16040943819) (lf 16040943819)) (node (lf 3473761) (lf 8117513251714218213436) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40133852274697) (lf 13087506460) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160359) (lf 10469572636) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361377491) (lf 945860934504169484) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 91269397528596) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512712200) (lf 981891933365026870) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 133603213631667) (lf 9298239969427482083368) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 860288695843356722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056865) (lf 107763280150566) (lf 1056865) (lf 1056865))) (node (node (lf 12550627475) (lf 819734300642705424) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 14630469704) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 846758097832804360) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 14764703824) (lf 3522871) (lf 3522871))) (node (node (lf 270365) (lf 8855446040869469945872) (lf 270365) (lf 270365)) (node (lf 120410416439435) (lf 9298140911126400680014) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 1044943972181000200) (lf 7584210991) (lf 7584210991)) (node (lf 3506545) (lf 9003002007648207601732) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 94562832187416) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 105013293342740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194345) (lf 8560036924712169029644) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624500363) (lf 837764099630121004) (lf 13624500363) (lf 13624500363)) (node (lf 6862972516324592599178) (lf 94569274638376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16443416787) (lf 990873288258060308) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025499227422780) (lf 8560172037099036901396) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1220629) (lf 116559171977288) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 819749698234925100) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 891817742196850748) (lf 6510321693) (lf 6510321693)) (node (lf 3408145) (lf 11409162282) (lf 3408145) (lf 3408145))) (node (node (lf 103914386186389) (lf 8043537100045640073232) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 138553498501216) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 11140382728) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 7453367412465659838520) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 927831143100301328) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 100063611633688) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843434569) (lf 107758515421192) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056519836713138) (lf 828739302619283468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 954870335063883822) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12684992683) (lf 131952670539816) (lf 12684992683) (lf 12684992683)) (node (lf 1761367) (lf 12819185706) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 101166076067876) (lf 1056879) (lf 1056879))) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 12416630952) (lf 1135001672419835948) (lf 12416630952) (lf 12416630952)) (node (lf 1135030266232520860) (lf 1044943972181205062) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490077) (lf 108863999754296) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 138548129792016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 1135020364117164104) (lf 47834058006599) (lf 47834058006599)) (node (lf 16108036326) (lf 13153894408) (lf 16108036326) (lf 16108036326)) (node (lf 3424599) (lf 7305793462074738245692) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 1597464) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 7822176177757792567324) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618231379) (lf 9396019212) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 945832893065330700) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 16107462768) (lf 11745222795) (lf 11745222795)) (node (lf 855780147877691534) (lf 8043735271623384268840) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1835222) (lf 13154115652) (lf 1835222) (lf 1835222)) (node (lf 1958079) (lf 909817290051633188) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598996) (lf 119859854639194) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029098) (lf 12214796342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450596896) (lf 738667307118723080) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3391789) (lf 13153992772) (lf 3391789) (lf 3391789))) (node (node (lf 1319055) (lf 7896161305839299887120) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 8043735292514105196622) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 103359462211592) (lf 15772246187) (lf 15772246187)) (node (lf 3162467) (lf 9003056046445689634876) (lf 3162467) (lf 3162467)))) (node (node (node (lf 79791760605864921497911300) (lf 107212853280796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127554691580068) (lf 131951865233436) (lf 127554691580068) (lf 127554691580068)) (node (lf 8929188018558074372242) (lf 1044940126306500620) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255135803) (lf 103364025614356) (lf 8255135803) (lf 8255135803))) (node (node (lf 87970662170764) (lf 107214598504502) (lf 87970662170764) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 8264925065921484406828) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 891817741525762098) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304157569248) (lf 120957419880486) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 14698373275) (lf 963849490866044944) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 16912449608) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 81369229328392) (lf 1990819) (lf 1990819)) (node (lf 3277117) (lf 127557442535506) (lf 3277117) (lf 3277117))) (node (node (lf 6509830169) (lf 756690501989793816) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173196812426) (lf 9298239990318203011150) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 127550328799240) (lf 16175194343) (lf 16175194343)) (node (lf 3309941) (lf 1044943972181082182) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 981879282806915096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 131405532717199) (lf 105015977697340) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 103363488743436) (lf 7852679251) (lf 7852679251))) (node (node (lf 24740957921293) (lf 954857689941966892) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913991695749628042) (lf 8855211866882985787432) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470319301) (lf 11006631972) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599005) (lf 1044916484390387732) (lf 16980599005) (lf 16980599005))) (node (node (lf 46731190542357) (lf 123156241842248) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 963864884029227052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 909834889686761540) (lf 8389369885) (lf 8389369885)) (node (lf 3178773) (lf 882798990822244394) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730843) (lf 94567664025616) (lf 121508719730843) (lf 121508719730843)) (node (lf 1614019) (lf 100063611781174) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1044926379994693640) (lf 16577781927) (lf 16577781927)) (node (lf 3359055) (lf 8560172056890246201400) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630683653) (lf 963859940119330832) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196615) (lf 131948912115736) (lf 96218610196615) (lf 96218610196615)) (node (lf 62127843434513) (lf 115455096930312) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 846753701128798220) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 774704907479523460) (lf 12483584058) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611185293) (lf 819747499211669544) (lf 11611185293) (lf 11611185293)) (node (lf 16577650899) (lf 882798991828877354) (lf 16577650899) (lf 16577650899)) (node (lf 974943) (lf 111061680865316) (lf 974943) (lf 974943))) (node (node (lf 5838921751) (lf 1008922877850550356) (lf 5838921751) (lf 5838921751)) (node (lf 1515688) (lf 123156980039726) (lf 1515688) (lf 1515688)) (node (lf 794719) (lf 1044946171204460618) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 120958627840056) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615890572) (lf 954842291477479440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 1080980466318344264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16108036264) (lf 15570108424) (lf 16108036264) (lf 16108036264)) (node (lf 3359067) (lf 8560172059089269456956) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 117658683621400) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 756690507358601244) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 846753702135431180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1112522164304265398) (lf 8117513225325939146764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892968591) (lf 983107) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 9298113868637915480104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072629275) (lf 778320) (lf 67626072629275) (lf 67626072629275)) (node (lf 8658067569) (lf 1098968476817162276) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 1135030262339436640) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 116560715481146) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 846753699786227720) (lf 942181) (lf 942181)) (node (lf 3506479) (lf 134153572876356) (lf 3506479) (lf 3506479))) (node (node (lf 1564827) (lf 954842293893496848) (lf 1564827) (lf 1564827)) (node (lf 57729796874249) (lf 9298113889528636407886) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980517037) (lf 891820483057057800) (lf 16980517037) (lf 16980517037)) (node (lf 3178857) (lf 909834882237677636) (lf 3178857) (lf 3178857)))) (node (node (node (lf 5033271307) (lf 981891931620196380) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 927827290380369948) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 12819005460) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 115458653700116) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675923) (lf 927848738104918074) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 113261241024556) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 990896933328093234) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 7231952430489609371686) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069845) (lf 6198808649475800924176) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198940) (lf 119860995244116) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258149) (lf 1098959680723648520) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 134155988795496) (lf 3440961) (lf 3440961))) (node (node (lf 10805813393) (lf 11274616856) (lf 10805813393) (lf 10805813393)) (node (lf 5436432397) (lf 8855446078252865290324) (lf 5436432397) (lf 5436432397)) (node (lf 16040943791) (lf 81373255860236) (lf 16040943791) (lf 16040943791)) (node (lf 3424633) (lf 8117513259410799607882) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597579) (lf 878287698908119056) (lf 1597579) (lf 1597579)) (node (lf 92370051022980) (lf 12214255640) (lf 92370051022980) (lf 92370051022980)) (node (lf 1071978770998050958) (lf 134153237332063) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 115458116829196) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720907) (lf 981891932693938220) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538124898317) (lf 100066832859176) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443482325) (lf 909832139095752740) (lf 16443482325) (lf 16443482325)) (node (lf 17249050845) (lf 6789149506826970382372) (lf 17249050845) (lf 17249050845))) (node (node (lf 117108525670547) (lf 138551552344136) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655849) (lf 1135001672419442732) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766869) (lf 990899676537126980) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326229) (lf 103366038880306) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638221) (lf 100065222246416) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 846770192460890120) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539279) (lf 909828285167910968) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221601413) (lf 1080953530431176720) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 1080977167783411736) (lf 127005875364007) (lf 127005875364007)) (node (lf 7584096337) (lf 127550328922120) (lf 7584096337) (lf 7584096337)) (node (lf 16443654356) (lf 882782498147827724) (lf 16443654356) (lf 16443654356))) (node (node (lf 3154255887) (lf 13826023502) (lf 3154255887) (lf 3154255887)) (node (lf 25841409253391) (lf 963862685005971496) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650839) (lf 945860936517435434) (lf 16577650839) (lf 16577650839)) (node (lf 2105583) (lf 134151425392676) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 981902379597906006) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 954858784151896110) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 134153237332048) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 108864268189756) (lf 3260709) (lf 3260709))) (node (node (lf 778273) (lf 1080943082922901520) (lf 778273) (lf 778273)) (node (lf 963883583311200390) (lf 1080981565829988424) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1958123) (lf 846777889042399240) (lf 1958123) (lf 1958123)) (node (lf 3318163) (lf 7748542341442337062972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 774708756574732316) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112224777) (lf 8264916049926136627228) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211795902611) (lf 891789698409218060) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515496) (lf 90169885884436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10035172900632860393480) (lf 878304194132918326) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 63225878437907) (lf 8855419032465845207080) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 14764728412) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034785) (lf 9003001990056021557284) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361555) (lf 702640708586242064) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 12483231802) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 1098955282677071880) (lf 1925351) (lf 1925351)) (node (lf 3326259) (lf 115462277578826) (lf 3326259) (lf 3326259))) (node (node (lf 8191210140627507527822) (lf 8855401004873196158992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7181393995) (lf 963883578008715342) (lf 7181393995) (lf 7181393995)) (node (lf 16913350828) (lf 1044942872669356040) (lf 16913350828) (lf 16913350828)) (node (lf 3375473) (lf 945863679390908484) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597722763) (lf 107212853674012) (lf 9597722763) (lf 9597722763)) (node (lf 32438747488267) (lf 1080949679992668188) (lf 32438747488267) (lf 32438747488267)) (node (lf 46734814781461) (lf 882810540257738772) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 7231952420594004721684) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 981886984287633466) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 131952938975276) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 882810542673657912) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326211) (lf 1044926379995037734) (lf 3326211) (lf 3326211))) (node (node (lf 51129237020685) (lf 7895909104260166680592) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 138552693194836) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 828752495148040200) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 8117513246216660074546) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 954855485616750616) (lf 303139) (lf 303139)) (node (lf 6241787973) (lf 981902374564741206) (lf 6241787973) (lf 6241787973)) (node (lf 8855513644349823500462) (lf 90169349013516) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3187075) (lf 990907372917112912) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p27843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc1a7434d86fe0d32124c20904910916104824484970824125429584160a52176c20d05d90bc610682f088e70e74239446d873a11b2121c20904850f0e1cc83c28987150c261431387020c4a18bc381062d0bd610682f485df083417742f3841a0bca14bc20b052d0f061cc83c0877b0e641de43bf87320efa1f6c39b07d90fbe1cd83ee88e30e7423844ef8a8213ba275c54109d513a62a084e889db15042765025873640922aac53f0aa9435610590d4a17b081c85e41b7841a06da82ec38120b9447601f83a6a0870824821511b8be6184a853c0fb05c2429c08d511981e2014c1235117829e44563e287238ff21c8a889c1070255444601b83a2a21f129c32147b38f961eca3b1c7f90ec54436141834ca217090c005821ea21318d41d187870fdd441e07d8ab6a20b128409351038e3a1fba880c5d10ae143fe0b6812c859b1b4416681dea1fb034c067802487470e3c1d150fb8a6e1b9c2a550f99cf23d140be8e20a1ef19d429186aa88df0e7423750f58706032c82250f383ce0d6c0aa8184a1e305b406381de8e631dfc39850e783ea439a877c15d0cde113c26c50ed8cee0d3a2a7c5370a9d43ae2c785b4a1d317bc2f685709f931f143fbc7f90fed27e6194832b064627e26abcd571f9206040c18d4c9f9335cc0be8d5a9acf163c2d84d579ace355c0bf8dd0956f0e3c01b811921660e8a237c62d08dd28be55b8a2e9f73058405181ac9d0f3a1c7e4847f1f713dc67ab8e7d08fe3dc2237c10b08dd439e29b86e70a9641ec1c550e5807a0adc05b435186fe0d4255bc32706422ada517ca2f063e2812871c10708e143862cb85930da10b8610282e0a1bf0e74083846ea1bb19dc1a850738dd241ca86dc39d08dd3d8e2ea85708fb71f6c384c7bf0e113d6e1cc858d0781102e7ad8f6308163daa723ce471c9a102c72a4fd59faa3f742058fe28f1708242c782448ea71e2c3a9435386fe0d4a86cc37f0cee0d4a86bc163036543562e7808f0529434e0fb80a901dd0b561c182d4a1a315d42d550cf85a243362fd85f70ae1432e1018075050143261ea85750745431e201840107ee3f6a862cdab01ba385250fca1f06420cac5a74a1f94560c8c50f50c38082048a773cee704b23d52860c37f0c3e188c1aa50bf840601f414042b3840e0acc11047878f7e1e1a85ec045043d42ee07e80350902415c82981188e3b1efc38e47a58af607fc3d287a10fba1ffc39f87eb042a0cb431a4221807a088285cc6a50c7942de35390b5893e190a859c7890e3f1dc438f46838abe1584341502f8b3240ba858c58f2119107e29f80cd083d42be2f38702a15b179c05f82c2a1571b6c1c450a98a6e1b8c225854ca02702a4051901300a60092853c0f30e2d1d660fd908a81e71ffc3ac40ed81e6073c07650a5840e010410f50a3819a03aa850c7070f05427e182902ea13b009481a82e9062d426e01e80b6a13302141f5509782ca05841f550958a8640dc012815f03bd424e4088752a12307440ee80eaa11f1f0c395c8070e55423633986710ae1422e06580f0843b3ae477582511b6502de103821c816702cc00680b6848f08241235089810a0fb2817c209205d421e33c8570a10b055c26d50498a8a035c8245083810a0fba840c67908c213aa83fc5c30bb941f629b81f520f2153483dc77b0f931f2c3e4507983ea0e3283bc66f02ba0d0a83ac37f0cfe41ce2f686d0a0e315041bf86810da106de316810b05e106d60da81cb036d41be24480fb023541b62bb8214a0d7161c02883b6a0d30944109906780de200639e870790021c1a832c6770da1418e3d588110e41418612f8212a0bf06a429846fb8df61fb431b505d8caa050418b47918f221ffc39d505b8c22183c3685059890203f408d50578af6085a82ac11b20a71cfc38dc7dd0e35414609a8647209f0544331904d8e4a1f2c3fd504b894e049a823c1cf039a0b543648318a08b17cc16a412d8cea13aa093c12d001e049a2ffc39b0bfd410e2c782670612015c12445ff8b9e023c1f643ab8cfe0d3a002c5710bfe187c3684003800a000c8234103820604040ef43a9805a00ac01383a9208a410c1cb83ab094a397a821c3a92086411601382b720751d168228744a09317f420f42d387060b4a809c18d0332028c0ef8101041202bc012818d0332404a814c20d2051411e30c82e08e8f151420f47018e021d1a3c6c7bf0f191e2e40887de8de71bcc3c550458ffe1f5a3a4c7ff0e911fce37d87a48fb316041da47a38b561bde37b87d8875300bc014802b004e38641cb8df7094a0ea23c9c7930fe61e8a821c02f005a3aca167c383059d410636e8660a07f129481ec39707511d6e3ff8744874f0e5c1d3474b8eb61fcc3a5503b840e088281cc7c70e231f943885037827604fc0125035827a04e401250338cea05942755031817e0392817c05b049140b63b4881110051c0e3e387030fc61822815c10505e140a6082862305e1409e0e681d3036540960b0816507dd408e0e781d5036540861828332842707fc109501f84121584173824aa03b1b0435d816306a1406680c89c920372f1c22089be939310e421e84251391406621d9017887e10a45d4501580a6404e02b81dea02300fc1d5500f807604aa6a7cd4f201e00a40168df4a01f353c6b080331a99353e0158031006a353a806c1f50711) (ReplayFast.packedGroup 6 0x469e0628410829b2e445388b8306da2d7c0aa81e706ae26b48ae877b0e5e469c0a6844916d90536538915d0ef61c4c3bb872303ce05328d3c4f1235105365388f671456466c07380e502fe05328cacb6d00ce28aa5c1cb8306f9464e34084eea31311145b64b83a3122e348be8b9323122e3453881e90a22469c5c8919306ee44c459c86d922660d5c46c88d50a9a1f343be90ab063a2db45c18b750be203342109195039a287c8d6864f0b2a46be2e98570a35b0c6418b823b05ca03b48d5c0a7014200925c1ca7117262e3428881e90db215343e087970bd60314207841107b20f6c1d78b8717061a040b784ef09da116c2995193a34e2e445388b9323122e3428886d903d244cc1ab89ad06ee110404c854d234a1f3459c877d0be60a0c855919305a146a604c8186a34f29c45c99189171a144436c81e906ae10fc2a687c30f8e1fb43f1868f0d6618228c9c235143d46261be91930dda29c45c9918922660d5c1bb86db03ce467c4d68099234a2ce42f9828305a2184c15c823504ce287c71751a5817e46828d1c03b015d46861c5915101c5467e15c80ec85d719ec175519d819203c2175c16705d60d528cdc06716d946462f39190a333032c8cbc28305a5464e5c8837d172646245389193135a026415c8e1ca32707ec8c98b75019a465615c80eea3271b5c1ab85e5232345748c7d13b0c114636347880d8e6220328c4d189135a462e21e8b6ca31307ec8c382b906f9461e07780cd230b2dd42128b6ca30707ec8c0c0cd01e145fe37381f522b545f621c8b6ca2f72e340fa8b9306ae14348a251798cd61a3a8bbc0cb21a545d628690e6a24344842a651738bae2c028afd03d07423d3a558d15f156145c62c78246a2df04d40a8516d8be203343099129084145ae0b284eca2d316641e140eb83aa03aa8b3c1570a0a459633484daa29343545ba8b3901ae0b4a3f4c7e90efa45248a951638ee2202a8b0c43b16d9457e5158337064e3cca3f3c7e70c111c9e0b7868109d9183639387bc8c0f18343578606a2bb079c8a9515ba28e45663bd87c90a9d455e1ab915583d2143c8a251538dca0e2a8a8c7130ef5453e5b681f50dce0e2c3bd87c90872153a8a6c0cb05a544d62949134a2970e2c15287510ef145260f68a2aa28f1b9c1c5508fa11e061a897c0cb225d4516373838b228741ec2a651418bae2e4289fcf530802388289ec085016944ee3be87e8a27307ec2aa414d838a05323f3c7e70a9d44de392877aa26b07e42aa477f8efe039459c80b901820a0c16985fd16e91f9e3e487e68e2b1c540725133866e2db45588a2b00d60c9c6d5513181960a0c897c5f305a544b62fe82d2a25717ac16251298b1a16d2893c7f30f09449633484d8a247152c890c68f223f1fb43e1510d84b23af2884c7ed0d1d43c63bd87c921f543be334868e8e6f1e1c39b50cf82ca2e1a864c6fd0e6d42ee0e487d2a163038c30487158e2a1fa284ec5f1084142162bc9108a0e717c4309506f9d6615e475f506d88fa39c2834c5f305a1415e085862d05e5411e0058017025540c6404872302a1404e01d9012859b0e0c1664a2f870242724fcc383219d205e0169068902b0dfc88648138a8243c2408c53921dd203e01790c88ce719cc839480793f228ba402c20921611ffe0ff90ba8ff314e484247e583a2411a3ecc3910fb11f2e01a90568f7f07fc83647bb806e41ba108c1ff04210a06101828087c70e4c1f1477f83e240c22a6c5370a990ede1c883b6846708041194231840208c210ac1ff0429085e0ff821685c708141714455872a11521dac3910769114e1ca845288b30e5422c44db8a72136a207c53d081d1cce3bf87328efb1dfc3be47678efe1d9a393c77f0e4d1c563bf871483931f2c0e4472f8f961cba3b8c7cb0f751c4e3e587128e4b1f2c39240098ee200223a1c7710e851c2e3b8870a8ebf1dc43af46fd8f7e1bf23d3c7bf0f4d1f8e3f287e28f3b1f943ce47518fca1d423d7c7f90f5d1fb640388048f73201c3dc4795900e1e523b5c8070ed51d3e403874e8fa320443e846ff90221bfa3dbc8110f6d1eae40887aa8f2f20443cb476990221da23b0c8110ec11f763ee87ec8edf1f743b747cf8ffe1f3a378c7ff0de11e863ff87a08d73205c35c47d590261ae23e9c8150d711f4640786b88abb1f442ae47cf8f9e157239cc7d50ab91cde3e9855c83931cdc0e447358e6a0722399c73903911bfe39981c880131bfc00446fd8dfa002237cc6f900111bd637a80088de31bc400444a9808612a481e44d98a721362258c53b096112ce29d84b2882314f42084457872a115a2a5c5370a95151e29b85468a9314dc2a450ff8a8243fa87dc1f521f543b61bf90ec825b15040965011872e404286ec37f21b9438e1ce90e2a13f166484f4221840e0882854c1f3215141e63739078a17f16f485f50978736425a84cc39b2131420e1cd9082a1130e6c844506b872241aa840c541210141161c1904487570dfc1d550338a4640ca81fc043207d0b461c182d085af0e0c16b421f840e087a10dc2070435108e2a28422851f082c147429384160a4a148c20b0521139e2a084e6874b0e5c1d243f187360fc21f5c39b07d50fa61cd83e8a0570834815441d8a8a107220dc545083510862a28420862b0e0418a431987020c6218dc38106350d561bf8354869f)) (q (ReplayFast.packedGroup 6 0x2ac453881e717260d9436d91210ef61cbc5808b91169e0244303913302a6055c5af8b870a820dfc0b38b6d087210945c68b7503f61bb406685f103be10848388059097a16541e14b4f95622db40b38439084a2e345ba8b3983f6428a580d16102cd2ac63e189ac8fdb145c7a247c3a316059a395c1650a3a06ca120c1f52289059e120816703ee02f47a1872b16020d8c1ac8b9316be058c86c80ed013e171484582928f2b0414094472b8482059c162c0a901d9059e5a787950fda090484c80a702ce2e340fd86eb0aaa14945be915f16d9059e55880bd04821fb43738a7103ce143c2a687c70fc61f0c39587c1212641f418e879521320d6c5af8167167245042f3860b0b3a09cc13a822305520b1486c80b9039603c284cca711c3a060c0be8e75220a3d9a5a7cb4f160133662b3863e969f29c405e83611e851fb653887ed172523662e285de91ab07540784815851246623f6c0bd06ca3d0a3cac0bd1e851dfe6f78d8504a63652387c77109b5181e1c581870e5e1dea203c0c101c509064d680bd11b223541208b0119b233547a1836106c60d645388b9316be058c33b90d921ba101c04185c50526181c2f986e90c261b44313858b2201181e1208b01017a3d0c1b08a7106b22d7c0b1836317264364254c5c50bb912668dc83a288c7179406090b0880f2c0404d8e1c848326b45a780bd11b223547a18499015609045c681f903862e4c1ae8b5f080e2ce440a86070a3a035c5c38b7521324742203c1c317261b6c0fc809103e21fa4387879514562e44376855509e2069c2938e7516fa190c7b58489080d090624c80a3015602440f888d911aa1b9c8dd8f670a1a1fb428384f517262e445be8b8702ca04b48408463004a28ac2ea82b1167215c412089f8893312645c681c303f202f47a18b9306ba2d7c0b190d7035a149c5be84a91e9e0e845b644999c3a02f47a188d911aa1dfc59c91bd16be0d745c985d7172242a4278850709ea433c20281b516fa2e1c0e58f4f093204b2854cf672152148c3e08b870f6e19bc0ae91a909b62dd41ec90488eff07c48578b910bae07c437380bd1e862e4c1ae8b5f0a1a15343bf87c6969f29c405e8f4306ca0d6c5c98b5f169e2ce414190d903aa05bc0b582d3170e17dc2fe83f116ea47461ed8f5c969f26b453880bd1e860d945c991d101222d3c8a051d194e2026470e519985ca00920b3c0cb017a236446a809122662d7c8cc82830d8a0b3c1a9823702ce46aa84ac0a5212905360aa814c82bf057c0b08024a19f02f486751cf8dc61c0c2a650cf89e213d4867414d86be05328e6c51106ca3d128e5c3590e9d1cd638887348f331ee43cc51c98fbe18228e3c16321b147160af811f036146f630381cf2379470e36d835d234120560b188150c0e06c408290fca383041c2488128a37f388470c83f91c3546f60b188150506181c0d681050576010487e47ed8a1a1fb28ddc6e711b2235427881950342153483e87c70e22038c3f480b901822ce45ba83830a8a077c81a8a1ea32b09e4783477f8e2246543bf51b18c9a1b428cdc3db0bd6103a8cbc67b06a2462631386d0a2fb010481d517b8b56455e37b873c8c0f058c303514fa29e10141fe8f4ca29f3d4c1fd8f60a29319fc1a950af8dc642bc2a750cfa19e06ca89ac1d521b144ce0aa835b030d44861b286db07152d3e37281e5145702fc2f390b08fdb175c5c947e9817e038a303c283232e1b141a942db82aa05363358344817b053405e860703ee1fa48c381ab05b628aa3f4c14d0c0e07dc05e87ed0fd228ae5c688d38dda15523f4c14d0c0e07dc3f48b0111a62e4c1b78b5f21162ce413c8f0f11af171414848d38fda14347b347e9829a0d5c1b8836b17262d7c286866b0fd228aa3f6c14d0c0e06ac07647e98db607b4890477583ea1b9c2a74607935a02f40a683570c0e1bb40fc81f10aaa44d4278851d17262e1c36d86690d671acc1c5474f83e2026c8d046b3a2121dd2303c2db17190ea629084c685b70d5c8a740bd9722458405e42a58f5e12ca05ec14d229202f40e1c6eb226902f65c886e506ae02f43f48608817b2e4405e89ad029a17945ba80cd21a6178205ecb91029a44cc126835711ae234c3f6836f06e22d7c58086e503e2026c8a9870d23421dec3b987750ef22ce405c81c3017a02ec06087130ed21d3c3f18b7501ce0a8c15286090c0e17f41d482770f7e1acc16b873b068608d437882db169d1fb6515919b029a45240f883571722454c3bb877b0e262e4c3bc87e30dae18242f28b750eea1fb4359868f09e2144c5be8501170e059429f85e716720e0c06b81f903be28ac09787232266236446a80e70122026c0d78b01021e04848d8814aa2932e440a68357171a1b8c8c4917b06de0dc40fa9153228a1de427887e309ea18245c385e30bca179c33a8165229213b288ac1f300ce2e0e2a7911502a105365c1814d22ae2e3437581fb0d5215528abd17d22ad05364d6918b14e2053458089ad012e02cc70e51b98e861e2281cc06701ce40e42a7470d817e09e407190ad21261c320a6cb830bae05328d4c66f07b6136a0a6cb9116da10ec0a691a9171a2e0c3758b6d03f615542928b7d074246dc81e8f4ea36f029c07651b5871246ce89b8150a3630c7450f8235059e0b5414286c9235b40d418c51a9972246248abd15714e1) (ReplayFast.packedGroup 6 0x1a8c4078475066618fc50f86211a1211dc68343dd8c6230ac01c838f248e34b412f83d5042a1d043c3880f08ea0f7465c9225248e0e041c18c311a1e1a9432082750ac20912618c37f06762d4a1eed2330562318462e83fb1a4d011e9238c3d186233e4023825d244a30b2023c3c7190600e41c781ff0d8e075c1c08383042a1cec3a086f30f0e0e8c23a86430c7e1a8c2b086150ace188412587cf09d6011c00a83b507de0f7461a4cf98702287c1998cfe99e3160412f83cf042a1cf437b85a90c0232ee2ec8c9f8ace18f2615ccbb248e33ec64f8cf919e2097c6154cf19a4a00e467882129a4b0dfc14c923319620a6c9018ce899e30f1c3a08787074611d431f86430c421a8c67a847719ed33be1c0833099d7126410a4ce7809a05240384cbb86fe0e041c182ef05da158400b824a993f0dfc1c08c9e994b0dfc1c08d25245e33aa64fccef245e34c264ec083052d320e9238581186131be01687890e861efa630c37f0706311e2e7808f052d30e613190a4984f0ccc6734c258de21cec10a4243995a32ec1d28243074d30862bb917b0f7d2006400807086870d0c85f49678646259a1dbc0fb20a5090e23a924706fe0e041c1800b001a003c0138043008a00fc121824b049a157c2b0857f0b1e0a5c17a8c21076e34b465c8c83193a33bc2bb829d01f6084c3a0871d023605fc24e8d2a876f32241bf838105ea0e0c14b8475076e30946138c2b053a03ec10887410e3a046c0bf849d18710ede1bf838105ea0e0c14b924907de327c1fe8077188e0edc1e7849d1a8d0ede0ff804d07220dfc1c082f519e21bcc37883b701fa03ec257847319e9311e24e8ca4812b1cec3a086f10e3a025408d4c2186fe0e0c14b8c6f18ba30846238c61079e01341f687bf0812493639d86f30fb145863d3874099e31c1439d806f013647d265dd1610749327e6428d27197630d464f8cf10722080c14e8075009a03ec92591f498c331bc6218c5d18a231846108c4718960e4410280fb009a01f43df924b8dfa1d028b0c1dd0d9e491c21086c103a20e9c01f9091139212742aa49c9a2c227245d4842b1379492636381d7091a1274275524787020e0c922c59900b6092a921c0350292414a920c5c3210548fe00a80aea47b1374841523b82e21a141bc523986fe0e04085862d05e948de2e185d8a4330dfc1c19218a46b011481e4b0f86422c3a919c37f0706235a918c119220618d2917c62305dd48b615b8220a4570d6c5b05229803604a2913c475074948961c08332a447069c80752218d46190a90fc621243b1a8c320521b94ca0d74539521981060a3a829c11920a61efa90bc3cf0b02485602683b6a42700d408c90530429437e25a90dea42312d42c683c2a41f186c07f8454a41b041c094520b968e0c845105209842e18d4903c7dd0e7d48162b085b4a4071a941ba52018bce18228ffc35d16a547f63b08772a34307c48d051b9a372084a8fdc20b04120b428fcc469098547de22783db09f63fda8c4c62b23112d3e01290fd169d47d601a8210a3e702640f28186a3e31bb489c51ef8c72433232fc6470cbd47b62e285d8a3d7191c09a84b2a3d301c48f3c801042947960b7868109d52e4e36c8b92a3c7031c0648024a3c345441c651df82aa19ac1a151dd86da43628edc6530635476627a83db084e3fca203c1f3086a101a181c64b026e0c0a3b6c1350c8e12c23b1c7630ed9475e28b8b74a3ab096c75e51d38afa0e8a5bac35f16e947466d58f3904be3aba847c7c50f8e1ad63fb87e30c07198c35a86028ecf153c8e687670f99152e847854a97070c945c151cd864a04cc3248302a393168457451c78282130a8dec6470cc12e0e0998b82a377116c2674a8b8a1a143c27a8a8a97071b7c0f78b82a367002c00a80b48d671b6c33485010d65466628e8554a32f058c1a9467f8cf619fc2b8518d8bfa035c210518b9d62385c14e8f06a30f020c8c2c5c5052545ce1b791c6a28f07d48a3474d84f20d64151874d0ea2424c3bc82c30d5e0e2a8b0c427088210e44da515f82c643728a2c6230c7d45060f890ad0dca424c3b9838c868b19bc1a2512d8fa24722231c6e303e6118a3b2c1370c9607243b283008e6b1cd4071511f809608ca3aac5fd0ea9435e16781db0635433e0338150a15f173414a50a98f3a1f1a851c10505d92e4e2a5911f0d192e461ce839b09d11d5606b82d4868b09e4856875506891e6e00b8122854b0a943cd479f826a1ccc3cf4b8d8d761afc5c3c4ed16fb07543a3476b901a061a3aac76b0ea92dd60aa866b231a061a5b6c04b0b0643225a7c28505a513660ab84d89603075427649ad846a0b4416786c913592ac611a82d5135b076c18c415982b20d0a3e1c0d72259059e0fc88d2817b1f0c4d680bd14e203340b34a7183ee03c20b3d18502cd1fb636d91b307191ca608181288d5b0dfc8cb43d9a23e152a05ec0bd14e22ac41ec86ad171a07ec2aa86eb17260d943f646ad87b229c40b380bd0d5a2e4c287843f17222df47a246ad87b229c405e91cc87b329c45a78b0117222df45388ab1169e2c045c890a3171a42a4048851b170e055c27881e702ce181c0c38b6d0d5a1ca421287b716ea1fe42f883d9083d42a60fd918702cd428e5a78b01172229c45be84f121cd42661b0860696fb0d848b94b5f8e461ddc1c64b4f89e2))) (q (q (ReplayFast.packedGroup 6 0x31e423a811d070208b207bcce918f211d41bf81d103ae2bcc59880f7167a04745328369064206c429380a90d0e2d6c4d0843922292cf663c80fd19ea181e0c0860696630e0408c822d8642309a061c57d007211d4023837f07062cf46498d13183e03ec65f87410e3a1e1c08d83a302e206040bd817514c6352c17e835b16620d941168b61018614943998b5b0f9a10e42a44b3d98ee332407d86190afa00e459e8cbe972b15f401c8c51188631546618c7301f6085c30c8b3d8e761d0439f80f30e3a1f7459dc2e30f762c261af86368ffb127c67b46a788ea046c07e848f19e90b7623a848f093e341c68485031a2d08be6268c95199a089c23a82f50d4e09ec1178cf707fe33ca117c2b905ba08bc671472d87121ff4330422f81f60ae40238619045e094461446a785722cec64283f31911181e2458cf685bb0dfc9014227844e3332156c01b016109f62bd8619042a0b84079873a84f706ac13e422f806a15ec13d8214844f31d464a82f5044e310c1178485091231ac639827f8d4e190a117c2f518a209fc62580fb0afa00e41c7804706fe0e041c18b4916ae2cd416e8225042a1cec3a1822e84ff03ec156827e876f1bfc3b9427f808e0dfc1c0838316922d5c13f8b34855b12142448c6b216e31ca113c22718ee121413e81ab19b909f61bf8c7e8453079c3034227844e08a4657427b86fe1d0439f871d0fba046c91d863684530ab490c4227998a30b42be8039008e31dc07d822704a60edc10a873b0e821cfc079871d0f0e1f7408d83a303c60f4469f86190c6e18d417185170daa2dd2113cc7706ae089c6168ce2844f03ec2be8039071e011c100837f0706186439687cb042a0a6458482270452089459e827b04fa4322396c61901f61cec3a0873f01e61c743ee82e105c61eec08c86370c6a0be417f833f03c6145c36a81870cc61fdc396427f84fe08b259dc5c30bbe1aa46468c88845b15f401c838f040208941168c2496130dfc1c08383172a2cec13c8b089a371a9415c8cc09a2f03fc30d845698eb332417a81d103ae31d462881ad1a2d08be023820106fe0e0c1174d17808e298c17c922518a508be117822d0e721bc42dc8073052d342e579835b14b5330e14c829b2466312a63acc9505ea31d46664cb185320a6c90c8cb0991b0ffc6464cc18b86177a65fc21705320a6c90c8cae98eb0dfc65f8cc118f22d5c19d8c74998315f401c837f03a2075c5ab835906b60d7410b8af914d62dfc3a081b1015214a438e8787134e2de408e83a303e211043739038997f32fc63c848919f611fc67a8621090a487467b4cbf9a1631d423f8489090a32746618cbf243e330263acc9d18e9342e19d837f07422d4a652c6e10cc20e343fec77d0ff931fe15c8372985b0dfc6164a6386fe0e045a2835b14c530b63528c2c98b307c48e147018e021e223fcc55905c10bd617a87f9192930b615c83748c1b052430642a9855248623fcd22d189918361ea8ab685eb0b6417a857d0af6329217acccd18fe18346168c4d18ee338491c82f508fe122468b8d4485eb00e491c8381244a316417a82150e821c743fc817120b2287c6834c7b802a02c23fcc37f070232f417642f598b200e4107804704460dfc1c08c7b042a1d0438e811b02e232f417a85610ff132f6007801b015d316662c80469953094410a4c2d995230b263dc0f51a5530b66668c7f0c1a32f406d923918f6489410780470446342c6838c2d08fe012c69283c91a0216343fc4c7ba44a31ea68bc37f070248ba65ec24d196b0e041978cc698ff0dfc1c090a298b3093c66347f984d616d2306c37f0702428c63b8c5900720e3c023858304a648e410087bf0e761d0439f871d0f0e1f7463f8489101e0e8c1e88d3b0f4203f430b905902321f3c22a84570c6a18dc0f1813507be19a428187f90cba18340a84c7f86fe0e0463f922f18e531fe01c804704a61efc3a0878718fe32d41bf83810706020c14b856705dd32d691c8cbf08fe0e8c1e88cbc98ff00e402382530f7e48e41bf838118fe48bc6a24c7f808e160c1bf838101fa11fc17786150c460e3c02382010e761e843e784570b7a134c9208d3898b348e468d839518b2011c2c1825305b208041bf838107060bb485182ef194a03d400d8c7f0c2a159c01a8481052e1efc65a873b0f421f3c22b85bd09a6490468b4c9d86fe0e0c2e28c9c9a8f01bc3ed85a89a6316042d44d2d8c42436a67cc4a3207932b607e90590c6e141422b4047995a011c6548cf89a5703f41bf838124720bd43118d449a4f12840944d25805e0e8c850806e9a430aec2e2829699f30e041c1878b04ce331a023ccad008e32a467c8263198d343e130802f0f121e0c38586f700e20c948684cf984120e041c1910a99530e0450f4c998abe177a121c7091879011e1218047195215dc2ba8c98995334842be8ca8808f090c0238cac99e3157c2ec479d8f3a1ec265cc63b1907159c2ec4c6fa09a053a62ec4af099930c62e19088808f32549238047186234b46989247070202f432e83331a0130c667c8c3119c131062449106986348946184c3d809a01c2618c3c70b0200e41c080bd1862013412f82150e761cf437986f7076a16a42148c35943e340a618cc410cba30b2615c65d01790f7601a814904b647a2023ccf9008e0f746708039071e0e0412f8cf118de) (ReplayFast.packedGroup 6 0xf541e48fee9af70f5c1e68fd29aef35dc6f783c71bc535de1e883c51bcd35b68c482f28a8b151406681de9ad707b40a7485984120e642cc908c90af215c42c85709ac7079c0f881ed12bd35861ad8a6c9aaf173c047852307dd352e2fa85709a8b15540e581cf09da1b143a34d3983d21b9c84c4d2b8dce41f268bc08d09c20fba689c0830529343e0fd80ee8e1f140433490ef0d66202c0dc870e830f055c0f481869a13079c8994a4986460c845244d078dbe46f267dc7cd0efa41e267bc0350f4d33d61e3911099e7188c31e4ceb806a415410a4ce982fa046a673c7ab0fe91e363c6874099c700ac6734cc38d520df265fc36f0d550f7612f85772486001c1ee4cb1860a40aa31ac4810c69324e0c086890f4d323612f82149913481c10a4c858eb61c1263fc5670bbd31e601c8cea98ef020c149478f8e161e3a63ac01b0255205e025881698e704140914c6781fe0b8a118c583009609641184c558aee4182628c5770425312e30d82f905c1310e1ea8d0e985b171414a46f9872a11f4407445183ea1b9c878838c876311441d886f087270e4c3ff80ff0df1309e021903c96a317142ed4b3d8aee00cc10b47ff89aa345a3f9c6230fdf041417942278afa089a3d3c61709b6416237cc7f30df11e967e486628ec312741d24739808a0e9a37ec7f70cc516ae18d83328b0b010c25281288abb14fc2a184ce89b7440c31b44ab8d4612ac32143b38df61e121a3c10521850d0e15a821a865b0ad48be43038b860fa216dc647026a1b84195838d0eee1c8c3d787f702a208ae25983cf0cc505e6340816f06a504c615c80b281d7453c8df409580b645a2049c6e920c9013e0e580ea801301141d28009093a361c2018d8480132cf430b83a508ea009c0ff857b012a04c43b7822b05b2002414e87cb0e761d0439f87490f421c743ee845720b218dc31a817302fe1b54334868f1016200c3b887690686136a004c027012a2cf42bd83a508ea04c43b781ff0c2e0e5400487cb0ffe1cec3a0873f0f421c743ee845708aa416431b86350a7204d40bc817302fe1b5433486470d1e202440587af0ee212cc26d80770dfa013c0e440098456009c04a8b3d074a11d409880090c2e00fc021800d05320c0c049871d20b2309c14a8347093a355a049c57b0fde024a115c027012a2cf42bd83a508ea04c40048617001a0b6c14c829d04560c0e14c857b0c2e05fc08d85df0e3a1a143f78636845711d41158c27052a0ce417180f30fd6024a16dc0270af611d43b781ff0c2e1f2c3ff873b0e821cfc3ad80f30f421c743ee845708aa416431b86350a7204d40bc817302fe19a436a864704560b8c170832520a2054439087610ed21eac37f87d106060b6c25982bf0b0a094c0288230845712746dd41318086359204ac3a5008603f424e8d73080635ba049c6370d0a177a004c3a50086170c00480fd1ada0ff424e8d7280130e9459e85c30c2e11d40228043004e002c0048d611ada07fc2bd8077012a1cec04940958abe16e41ca87a10f9e1bc422a84af07661e9a049c217053a17146b14009874a170c0228b51167a15ec1d28009040a16e430b8475004e0e5404a87cb0ffe1cec3a0873f01e61e843e7871d0fba0b8422a90590c6e18d4192809302f21b542c09050812b0a742e28d98801311d402280271886312c2bd876f012a1d0c00487cb053a17146cf4095989615ec0228c430abe16e430b8475004e0e543d4873908aa024c2c083b3012a1f2c10a829d049a16d42e28da48127002c2af84af0786170c6f083fd185900260138c4b0af611d43b78045188616e430b83950e3e1d0c82c81190f9608540bc817f053a024c0048131045615743ee87f30c6e18d422b86690daa0cb4818868e845709342af800b04561e9462885c51b3616ac6c64c519b8e2cc46ce47a58c2e11d4013800b0f4a115425783b3078630b2625c0450b862d42621c1ff040617146bd4b519b060ff45a84c2d893a3792613c49d1b452d4624e8d86967b309c6f580451b16010c6bb80fd074a11d4013800f001a11342e183ef09a630b43a487a108ae345c2ad85570c2a36f43b78dd516a22cf46d390cb06720bca616c3a5008635dc07e80270e2e11d4616811a984f0e941fe8c26985b05fc613c49d1be52cf614c829d1b4e171459e476f85421dba612c11b08ae307e3d087168f4f0f0c6b5475d8f4e1d725cac2a1042d2d462e282af1662479414a4b3d868e0a52598c6a913412c260be905894c719d427349a18b8a0abc2ef47fd8ca215c23b7c17d20aa085a353c5c307d91a1e2e783ee8c0f0dbc17943b58b020f3c02683b48b570c1412444938b06447a1b4c581079e16aa16ec4af099108be18282f0845b19548e342278072085a08ec03b025603de00d80b48187325417a822708ea333401c857d045e030c07b8c511886315466180fb042e1cec3a080f30e3a046c0c0835b18d60b8c249861b18cd03de664811d0afa00e423a8047070232fc39d87410f421c7407b82f918ee03ec08d833305b904762be803918f233a465f87410e3a1a9c0c087fc81ef0dfc0e881d707020472061c57d007211d41bf81d103ae0e045ca80c319d232c467d8cbf0e821cfc38e87870fba1dbc1d180f7023b298c5a281b10a560d745a840f799d231e423a80f7023a33d482c8617161104766748c790c0e)) (q (ReplayFast.packedGroup 6 0x4bae008801d015d4ba61b292a0a47f002c91f4c678c32319a973c1b3094206b295bd2b70999246648c92e5884e10e448642a58d8a1b2415243c7878e34c2971c32310a14b860f3912091df0c844774511821608b21ecc51107b14b7e3708388a5bb04ec26752db819a1072890c6e122414b66064805ca3531b848d452d796de2da427b8b66a5ab16441de52d3819204f402e52d180320054005823b206a01726c5cd8b145d4b3e05e832b109d4b36496842512394b2e106857105d246aa94cc1cd253135866b08b5aa5830cac5104b5d824612b2493c6e10dca2f2248cc927084a2462537ca6f06b62d72366c6cf0d8a1b3435f92c0a593171c1f652c7810201fc0ef52c580aa0f02961c5c905254b06870824aa57f063405a48d58396235295ed1b304954aee24f848b1b4929a6534842514cd4ae60ea8354a5430cac9504549884e152295bc52723e14ad629491f0a56714948f85103839a440a115c32b045540b68169178a56304bc18d52af8b920a42637cc6f0cc5321608b8aa68ecf07bc93187c50fee1b7c0998767190a2e0a956c31d06294a2e290928aa1af082c104820d21ad0ebe21683af0a9e42a48d352ab8412081c13550ab88ce18ba115c1350c8e07b43708365215646d43bb87af0fee08aa954c53d1fde19bc3dc414f83c6053c1c44af795ee0f6c57d414f8eee1dec391872f029d4a9e28f9080a54b109c80652a3a13603b2950c50f21e14a7e18b8315027a091a94ecb0324b6296a94dc16b05254a660ed80f0a52f00ec09147d58412083418a41c18b9231da0a7c1c1029d1ee63dc87d4a52b0f0411652938b1216ba948c5bf0bb9352e2fc8d4a89af135c207528f8daa18cc33050cb8282432c116528d8026007c05a528b88c2369a826d04d1ad5432e316831a961f0cac5874c85990a432a3f2c2350fc94a26105820921914a1e310863ea50b191c3315283813a3422940c35d0cd618cc346527f81b2077a93ec08705251e667f7879920190a9627781d3098504de0628137054920364068184a4f72a8c2128aa48c97002c00a81f701691536213854c87b30f648bc42a5875e192c1525279891613ba93bc4cf24d349a42685275941e49ce2128a10a4e30cac505526f81fa33aa936c48d0985297e1b28a5ea4d72bf457b842d15e949a622d822c8d231b543198690a4cf148c8b5526598de1982931c6df0a9d498604c8a5ca4bf050418d525d80ca2e0a642cc852229418e02692171ca71e3c0374d599ab2394c1ea8e3e882315540e584ea854b0a942084151826a12cc8318150a4b714441b290f0a4b30c8c8655257866609b28a1c10f095912ce09a84b2860304cc18046f580de1c1c37a44ed89da139c0b490da9bcf1b9c8a18de6a4ab1b7c92944b3875e191c259525383de1d9a928c6e30a9d493e3718546a493146c27651e784de08d4199827480db479c03647db809a1f6c69852478c920c9433146918a261a42921c6490266413a91dd20304dd46ee8dd84d0a47300b462a83cf009a419a917c151209a198290cc1410631481e01c82148ccb18cc3324b73935610c45b94da1805a00e46d05203846a0cca8fecf911b8a0f247cd476b83ce0d9485541b9866e3e5a0c5c1570ed643ba0c4c1890372062a8fcc035042507060e08184a3d346f402d85fd1b35477e25784cea3ab1344267848b098547360d5837c933f1b848da4967817a259c192899e9317264c4c591c7886626428dac1ed2369470e04280b0a37f05bc1aa51bd80b6091a8c3c057230d1d162c182310e8a16a28b4c6e103da45a28d4c1ed2241469602c84bd078532160158c84a3371b7c0f7854ea3331c0467a51918cd21f428c3c309049145ee0fe81dea2d347348fe8388a29f0c8c5065133891a08b21a4c34905291e9636f87a4a2430e2437ec6fd0eed445e0fa87a4a22b445c2a750df83ea0f5c86f510b83ea437a883c52b0165440e0ed80e8a1e343ec83d8de6a1bf1b9c8ac8de68fb71f6c03750d1835602ca3d2c7a50a9d432e32486629f933f242a747e18fee1f82864c0cb059d42861958a28a13b032c5385099810602c283ec1a70239081603b8204a0cb2c0c1ae8af2990b012c1188c8500dd418630c80fb05c5415602080b6a0270b24148470f8412404a1c9c6db0e1d081610283928f4f12043d3460d8aea18325a7d1fb169d1d9629d8764945f15b45174c9388f6324a3b7c0330edd414e130924288c710dc23150398dca4642819c1f12349061e27c8186991b15dc6465031806a085267ac57519e9024e1bf8092961300c4584500d818a466a7f7c15d2351362e09e8d8a98ab00b462a449384b2124a7f0c64d23f13f4e1af91de9fa3124486f4df383f246626f5c1e722411cae0fc872a901f0e3c40747cb83fe1f2a6f3c6e72019379615891869bc7033484e4de18a8240ca6efc3751baf0df40b1835499ef120467b4dc789ba0fba6dec5890b161b42180c649060136ee28e81668a9b153485484109b4f05942754da58d921b1431790e89b47158c2d74d9f80b20efa6cec1d3039a06ba6cdc5910781363602a81de93cf10e421e843b13cd362e11d83189b0709848ea4d7b83ee03240ef4d779b1635dc6c183cf1af535de6c58d771bb20f2c6ef4d8b9b1a360c6c58d7a9b1b35dc6eb4d8b9b060f5c7e84d7b9af63f826c1c3d31b05361e07d8cea9b07) (ReplayFast.packedGroup 6 0x1f2c8828c80a6e30674889407f80fe02143a3536f865649929b6c1a522790b8630d82e080df00a40374c438b06012c3c08c430eb6447a9b5c0452075379e0fa8de6a173320c85c4687811e1a1a857c05b215d4da637685f10aaa073c21042ad801e0ab280ad0150495498604d9260a15f16641e0434b869642ba9b0d36105a14d9e2af85b48c532dbc3148b64a41315ec904536591ba230c314c6330179189631486250da14d8e32686d10c52130a868c2b921a1033e06782d2a6c3033c14a535f9eb61634962805b20894d76134821aa6b7187c30e86d0a6b3099c87553578cee0d529aac1f106b20e2a9a9c9e306ba26c2895c0c522554d461c681c50eee1c8c86740e583e203928f0c1db084103968f080e4a69f17c49a6c6ed0c25433e0f590cea26f44dc985534b8dc607cc225854ea6930cac83c53478d5206ba9a2c01d07dd33fe0668a7098a7340c629840119fd4d0e0d7809101854d0623584eea67f15e43dd861909b54cf60658d0ea67718cc5b753398bca0e1a988d31115794b561de92d5266f165436853359b7a16ba999d32d0b6d402604a82d50bfa4b524d2c20905ad10be8049333134610bc4d25333889210dc5b1500996e62daa7fec1f11d05197e0f8838a8c1716842f3860b0cbd13567fe900b09aa4022516c6dd14594cc68f080e2a65f3d3c7b384851ce94cb6135858f0b5d4cae6d893298b1a16ba993caf906b22d5a992c5a10cc54c8e57a932186c62dba98fc56125894c768338f531eea122473c47e1890a3d42305c7e10c154c6e1e180550e8d4c4656a85a115a51bf637e838ca5173d4c7b6847f1cf1499e2e583e8a49f1b848acc1f522b1463e2d6908c870f1b948c78386a49716342d94211a4960842924c17f030639ba90cc48909313c46711829d1e2133de2bd8cf69de3069c7784fc58dd63f128f4c67524910c061928300a197195486551a78bd6469a809c5c9202532360168c8ca37b19e4945515f8cea499a8a7c65524313f862cc91bc827704ec7f04b9786de457a1d8c39107612ad655a8329172d44ee2c991e8972f0c7c5cb4a43864e0ca4521510d880a0ffc71750ff87fe0fd47a6494d928a253422789388b8f171c1f44fad958a10fc561460583da18127b8c43b15c53a8621d8bf697d310ec21c842517d12a1e5438fac8e0710fc3814e779d4239dc7b8506f880641b62028f4ea0cf419c73e84831ce1419e24384851ead13b627686a70036436c87f4fad94ee10a453f479f818a14f480681570f3d2e6618f832917311c0e3718703249d3bee2c982448c0b18149854ab5958e0c8c55a4ec7958e0cac4fd4d979b2e4c2a753c48d207935766d58f3904b23b8a6a8c577079e013483342579aba095c6a84e9f822e053a302d13b0c093a0e6cb91529d033ce479683d51b5539fe2d385a517f10b6e0f682da9b2f44ec8364d8fa1fe1a9a24cc2270afa00e424c4d89893a1aaa6bfce7f1d0611f47404d7984b6363a129ce9f04a636246bc82571afd094e129825d049e365a129c2531b913a7e74f826104aa096c7534e9f9df63a7c12c8ec69df7097c1288efa9b23164c123425384a636427ccd06f0af615f47ab4f939f26122423f8fac9f273e642408f929e9709449884efd8c3218da778c03b092a444a6e9cef11b6e374c6be4ef19de2443474e4ef184be09447784ecd9b6e09746be4ea19d423dc2739ce731cf20fe47384ea1890212247a840f7801e03da6e9c25f04a6363a6c9c6170c6d36067508dd31b02094c6c94ea19dfa3b3412c8ea09dfb094412f8efc9b6336c47a78f4b1b5d36c68a78f4b078a36c28a7d14f1b653d2e1e683d31e954c667718dab04a23aba98bcf111e8e0a6c75e5315845a133a989d3131b663da41ea8f4ea6274c4c1e883d71b5d4c4e6db83d31ea93be694c88d501e215149624ea3887210ec4a94d959df23a8c6ca8d849d47095412d8ea29df33be476282511b893bfe7d38ef904b237123bfceff0efd36561278d949f8b14942aa4e8f9d1e0f4c6ba4eff9dfe096412f8ea29dff3b541288efe9f6f3edc6e98dcb07a2373a7dbcfb707ae0f547d94fb79f6e0f4c7e253118096419a164c2c92585419e016906704294c3e01b848921094bee31692faa29f0f247ac4b119e5a3cbc1e48daa899312d42644a87887610945434a7594ea0d841ad8b1094eb29741ac8a74961f2c3c8a78a1aa4db134493684ce9493004400e80b48fcf10fc3f34a2d8b42182a477ca4911de0cac516530d83da079c4f9485da5c62172985c6e507194c2626184cea5c70cac971427d81f609f2836c6e50c1139de8368e76a60f0e845fb5159a2b241e28adc6e722b518163728604a53743b494d90dca15342a41ff83f51f6142a67e083f31f69117e268845f099d203628090a88d1f19ac0aa880d0d1d23be5248b9890bb23bc42e4fc988c214ca683c3fb1f3d2e4e36f8fc91a0d1426319850917254c1623384cca1531b6c1ae8fef22c645e22a4d00d21521522119c20b040e0aea028c051046540b625084d0829b40b40a653038a4a1aaa980c275061209ba97fc4c309994bf62df85d8a4c707cc9314469856e09d2232c46508d2132a97dc10b08e14be605e832b12c9445e3249116a5ef19241919120a22f1b8488b52f58a4e059a979c60f25254bc60e58554a5df0eec02e41898e5e0622976c3652241)))) (q (q (q (ReplayFast.packedGroup 6 0x7e45d889df13b620dc4b7908112fe4da41f2857113c216341958d4918de06048904cab8a7214ec37686eb17fa0f942ec4ca788ea1332651c227193b14f429d8ba50a7614dc29e8bdb087610f45ee91f1138d325e1cd84e508ce3502648c5b70b6a16349b44c6f8d6e06fc0e386b118dd1ff6262853907ce2fd45208bb306561ff4033918313a1322e69783c51a453076066842084f7352424184871a46309c6484227844e14f429c853b04f6317c60e8bd9177610ec21e8bfd1bc6276a62fc53d0a7614dc5ed8bbd087610f46018de313b9307613d82270a7a14ec28c83a5183a2f345d283a11a2a0f346174c1d844e09ec28c8ce50a360f9460e85f10bb1307629d8421019a2ec4605843d178618cc5e04c0b93c618cc4f04bb1976210f44e7427b844e09ec60584ce981f10ec6014c0b89c2137c26e822708da339429a85190aa615441d28c5f082a104c60e91a503be3064607802f1815307629a858d0b2a30743684c5f8a6a0ef496a858d183909ee11385390a762eec21e89db0b8614ec29c853d17b2105429b8bfb2106343a113c39b08da14e429a85370b86089c13d8c5f07d20fbc006801d01120e9c6918c1919a6322c21087cb0aa62f1421d843d180e27940fb905b0d2e14ba645c5350d7e1b142f89334990f10ec6034c5f844e31162e18c44979f1634210427b844e170c5e7827b188b02341f74bcf8a6e089c2a98ba98a722e123fec6b7037e071c358904e89731b2420984c284f7089c2e183e904f612d425c81dd0d9e108225cc27b0972170c29a81df0112371a13dc2270b86339429c853504f6128484183e9193a11f42008bb3181a0f1462f87cb897a10540ef427b99ca089c2e1827a87cf14f429c853717c613145e7427ba1060fbc0448c9d080215e429a8c45181a00dc0ef9127097a0f1462f42278b8611b467284dd09be13845d4857921c60f9c11384c50aa6154428d851d04f6350c64b846d1a8630741cd85351a6a1f2c81b81df082a105c26193630ff91f2e672857908da009c643427b8736339429a827b1a6a334c3e58027181e4cd42f886d0981f15e460d8c0b07a6449a3e5cd3519a640dc09284c3020a1634751427b99ca15e41cf839b0a6a100413d87cb091200dc1d1843d181e303406182b70bbd303e99a85f10da212fc669854510651f2e29a8c0f19564cd213dc7810f4209ec9bb8c8a84f71e243a187810f4212242298c690bbe0a6415b87cb1945089e87185c31752137c1cd82270942148428f85d9194e09ec655cc0f0a6a1004622905b0976334c6f192ea84f7329c2e18ba919ca089c28f827b0bb215e426f8037224e0f141e98c33181612ec29a905a994f3394113827b094211b45d48579192f324401b8c87a24e30fe1e98c3e84f7089c29090e31752138426f84dd0b860e6c2368d43194e09ec2d792930b1a325a13dc39b194e306c29a827b01b6321a653c5370976334c69483c5122d321e2f88cdb192d09ee60d8c86844f438c1f38ce508da170c5d484dd044e122423e8c8b1a8609ec64ec40118d109ee29b81a7007614cc89e85d71a66329a113d0e319ca11b42e18ba9073e13741cd85350a6e24d4200827b22f631c46a1845326fa1ea414c82b70e86089c655427b8a6e0dfc6068c9d05ea30446098b9f04f60cec60b517b8736170c26f8537126a334c29a905b17ef2fdc21d8bb4a1c7339423685c31752137c26e839b0a7a14d429b83ed211200742008c71181a31a4669847d20b6176428f851b17a13a8e31785709a8336f42b84d35802200840924c75801a31d2699cea3122d329e1cd8cd3206e4ca42614ca1983211b469185350bb21a7c99a4c6388ea13425d4c4df0b860e6c236853d0a6a14dc63184d1093a348c60c8ca1124a2ea4669905b17d1328663184d10a3e170c2ec839b0b8611b42708c6309a212746918537194e245c6698c190a4214d42f88ca1192e036c66dc4bd082a45ea669c58b0c9a15c2653cc6309a2147c2e1843d0bb2328626f8c6309a2127460c846d1a46170c1cd8c878c22321a64bd1e123a9321e2f885350a6e36f4368864d097615c46f1883a98c713141d28cce97cf2f943198be6989f10f44f24bf18a7214ec5dd446d97e211b261dc5c10b86139a61bc5c30ae12fc69138ce517e20e9c02283a5093a123461d8ca71a8232348b0845297e30e9c672803f17e2114c2018c69184712341d24bf1808a00fc61b87a90e8632342018c4888db4de46678ce517e210041ff846d07e6313c15b8c230b86337c91e8cda984715cc8938039192d11b61f98c4f0b8615cc636846d18d2449c0178c2288db13746e3800d003602240468c0d0a6a122c871846d091212e4622937103bd313e627840118c5313e1ff82990ae6024415b8ca10072449c24c85bd891216f25f8cce508020ffc1f98c4f19a615cc29a839b0b86490484485df190e0044013803d0076449c061937d17e248f466f4bf18a7614dc6a08c8b0a36147c2448bf0990f44f4042908919fe02c22decc631a6a34cc7788c8687c714f429c807d0b7a0f8a9bfc5f1083d4df62ee85df0be21ba433a86d10c9a1ff29bdc55f0bb94de61e883d7185e30de1d3911d074a308c004848d186d4b1620a92c4a6db00ec9b650e38a722eca24ac49521c54dde23e8452a24f11f41d1912708a714e429d861708a54dd61eb8c2ea6e7) (ReplayFast.packedGroup 6 0xee429b85bd0cf11d7e26184e508351166364811d03b6106426180450c420e7420b80cd03aa11d422c91e90c7511662f885371505047623a84d108ea011408e864287c748bc1eb91a8823b11640228475023a0e946f986310d6e06fc0e386b10a360fd42aa9139039604b425a842126d20f8c3af844314fe17e451b475f92f225a42fcc11726dd116623a811d074a17e422c851b0aaa44e40e5812d096a10849b483e31792110c4e045f987ea116623a82278c86011208ec413023a089c3a3841d0bea17c41cc8539083e10ec4a58570883f14e45b3422788ea047420983a50a72089c48989dc882717e41dc8420844f0f8c21083b9044d0f8e2f884132526322c1e883cb1a2909fe1e89374844f108425d8c6308ea04740228535044e1b442e5839b083d089e0e8921d0aa904761138539008a2d9c29a811d07c609fc9ad43e38a7217c421d8c08823b1ac40e381bf0a721adc0228b670c4218c429a811d04fe4d6c2f88413045a0f8c932843b148d0f8e5128325169509fe31086230c2a14e429d80471836304c07f8459244a1ea460a875f1895047629c804516ce188c2b3847509a209fc8418b39023909fe08784750a72045c13f831d064a41745a5427f808a18c435b8539038e1ac433087fb0e4a433c13f898121062ce213fc1f90aaa420c812827f0359089e29c90490e8e17c45b3847525260f8c1d2822687c7011431086230c2a0f449138d1919da0f8c1fb8c5a87c714e429d8de5223a346468e8cb701fe11643c983e293bb0e6c61b497d8cf21b443a3864d07ca15c24b8c169004913260ea841509dd107e9a28570823b10f44b84045808a047429e85390a6e107c5f18bc509921d1c48bc0cd189d132629b841f023a14e429e8be3178a17c4643447988361074364846783b6130a20fc97d008a047423c89170be20e7429b841f18be34cc233441f823a11e420f84750991245e29d85370e8e106c06684b513ba10f45de447988f225f408e80450a6e2c041528399122e1d1c33e81d512ae19d4277491792fa011408e847916020a941dd83990a6a14dc36286cf0bea17c4277816d02d22dc448b8bc7004a110c4de91b726f92dc621d80450d8a25f42f885f5023a276420f84750a6e0e949838ca0960314ec29b8c05177a19d427781d508761d1c2f88c029507352c48b883b0892254a51dc53b0a6e2e0251ac41b083a1b1458049d989ce13a43628b7c92fb0474419c53d0a6e2dc2236c16f2325107e08e80450a7a14ec29b883312fa107c5ed8bd117d6116c28f8a62883f11b420f49d5926a2ed449b867d0be23a82236c045023a25f4419853709a246ec2368747083607541cc84e90cfa147c4ab446d92fa04748dd84d1008a11b429a86bf0d8a1b3c2f884e7266a1274113497d823a1e42419c11d0a7214dc23c8b848f2314dc5d44479823a14f429b8b71008a047420f853708f21d1c20d80cd073219f42dec917087a20ea23cc68513a9119e2338d4a883f14ec29b811d008a14f45ed8bbd083e1d1c066843d13b9107e29d85370a7a2f6c2f88c0e87eb1bac23c427b87e60fd468f42279a6e0fcc691411d823a011429e853b044e09ec28d85190b7a2f345d889d5083d16f63c88ce50c6616f23c8c53d0a762f7c5e089d5087a107c4f045bd99ca14f429d8bc317c210f44ea841f181509ee29c853b177614ec29c853d17b210ec21e8bfd26fe276a113c11d0a7214ec1138bbb087610f45fe91f113b5089e0228227171a3512113cc9d023b089c26283a5023a070c375827a88f3146c97891e884f701142368ce508f2348c979827a88f30ffc23e840107e616f213dc04508da339429a8d23183234641fb83f518b6347c34b87911b7a1b4499a8a49251a1934880411d898a0e94113804508da339429e8479023a1afc2a886ed04f616bc2c6841b08760e845f785131a3d19f620d8747096a0ee40ea867909dd047623c84c5074a089c022846d19ca14f429c83a11a4634641fb83f518b6347c979811d0a62069c64084811a3a12d420d8be6823b13141d28c190a6a37cc3c885df023a19f464086d1090212dc68e479185320adc1588c9b196e0f8c3c8937288f333942628628854b0a9420d4227898a11b423c82268cf319e433e857088f311e4262804508da1adc29e81bf0ffa146c28e883312fa28ec5eb8a35150525f629e8045098a11e423687fd1066147428d86b7037e10f44ea841f12da27644be8a3586564bb24eac5f125f920ce5ea843b087a2fe49bf89d688f311b42628227008a0e94236853d087610f44198a3508f2155489c81cf13aa20de2f88746844f089c5dc4833938a47c45e946fd873632441f284790aaa44e40e581d11066275464b85ad210e13aa23cc6bf0dda27542d780cd179d089e35b81bf0d621bf45194045906e339411383ff0806011488e8cce88a70ae49b642178af611e43448d92808b0e6c29a8c5b181a0e9c2e183a5001a0044013804507de0fb423a848d18924df4634857b0532114c8b08216844f089c66f4a359a920ffc6914837906e131c65185390a6e14ec41b8bfb07ca2504113839b08da2ef462f843d13ba28d42b8858d1a920ffc2018d23223a31c251ac8d5210120de23686b7037e1ac429d8837178228d437ec32b0df920de2368ca3044e329c1cd86b70a7206fc29d843b087a32ac2aa91390396)) (q (ReplayFast.packedGroup 6 0x11c25b8c03916e12df65c5844113552dc68dc83a296bf1d542ff4b4b86ca486a148c5c505212c0615791849513033406383ec950b1ba4309417582ea03e408d4a838d7a1b243094291985a0a4404382d494f715f463c4a478d461762522c0cb05a9290606688368f3b17141588d12881f191c09a84370bca0304207879d0961258e221920080d32904034898500d6258a034c06900ce27d2520ca91133201945074a3d8caa497a51dd261133128d62e584df07dd289634387c307d527862b085ae8487090c3a049dd89ba11c206fc17301bd03868a880e093b3191c99249d783ca026451549d586b645724e8c3211b2d062e282818a939f097c91c49c586fe07440eb82b506e64d1c1ba42a98552030a2a1c5432361269623a81272639260621b8e8292ff0274114497d8282195482e831b046a0cda4b8c61701fa48c24b7c57b1729155e00683a6837b07dc0d840e781fa1dbc2ab8c2481c303840de80e68d6b1b743bb86b50ef125b636d81570a0a08a2331c25504b2198a4abd22d01d91b5e36b9178929715d41ea8d2484a33bec3c58612849f093c1288daa926b35e477149179f2635fa487cc990b6920ce7ab8e2508023daa3fed2fb04591f2e19b83188f5307b45af47918caa1332259c8bd017a22fc25988c485c303fc170475f8b860fba396c56b0bbd1bf650f86b78d6238ac71783f31c591ac63588f9107ee3e3a358c4011a0d19f62b585d88c3f15a42ec45fb8abe16ba2fcc20b134916f63708135209a4a122a5c01b001a048a29ac6cf03ba1d1a27fc1ed03e225ca09bc5eb026d13f69248df70302385a276c20300ea1bc226cc57b1912364a233c0fd0902185c22b4419a69641ec985441782ca07e428e81b0882713f4408441180761e521f3c4ff09b1089e1c185fb0da1071e0fb80a9036506fe8748612823b07a42a540458a761ac40e381bf0a7214f435b80450c6204741138bd907ce28f45f284110bf22a12208c53d044e047429c84130a762f6426283f5008909fe2c683bc844f104c113827f098a119a13fc413008a09fc1fac1c30c8509fe1138413023a011429a84110dd619d41fa855522720e6c0e584eb0c42049c1d286a509da1a9c2e184b7003a02142b88417083209fc2f78a870a2a323c0be8c6c8823089c2098045197218ec376861f0c421042233c11d1939089e209851b0a32089a20bc11d0a7a2e8c21e89c482db05b44b84413823a20ca13fcd111a1a121463e411d808a047413f869b0c7909fe08e84130dd60114318862304fe105c2628642882f1adc29c81bf0d6214ec6008bff082e244c39644178a7214ec1ab836506ba2a2480e8ba0882714dc13f8539023a1af435f80450c4214ec5fd827b178a159c3608535087a10ec4f28c07019a1ba43a3868707de023486087cb03ee14bc20984d084ff119c08e86bb0d7e011431083e304fe47946d3841709a1119e08e86bb0d7e011431083e304fe47946d3841708b71bac3214417808a18e420986ed246d104e02286390a6e128c1bb8d611a1a0ffc688427f808a127c13f43e3883613243a342a5813208a213fc11d0aa2134213dc467084104760228537023a09ec13f83e3054a116c24f89d4854b01141f1827b023a14e429b8417008a0f8c24f8045054a0f8c13d811d0a6e104c2f88bf68827187431185350a6e4d6c8388c611822304c5cf833b216e305a152c3e304fe09ec08e80450a6e16f4152849f126a352c33e83e50ae219443af8412854b0e741cd8399054916f61f1827b023a116e02285390a6e105e24f8bf287c709ec3c8827f07c6276425a8a3487c709fc13d83e303aa105c3af86c3096e13aa1f1c3e504fe09ec022853708260f8c30f867513ba16f44ab85df21a621e428b8cde87c714d4022827f08b6104c13d811d0a6e27741f1893488b7188427581d303ae12e49ad43e384fe14d422d84eb03a6075c25c86d10976108213fca3b04f7011413d849f04fe047429d83e32306273a1f1c53b023a09fc06d8bb084ff09ec022849f023a0f8c29c8bf51766290402286310d6e06fc0e386b104fe1ff21f1c27b0f52011213fc32b07ae48ba13dc11d008a18c435b85390a6a06fc0e386b122720f8c262890f13a225b44eb89b706560e94917827b08760f4c13f86fd1a31243e2aa81cf07c6104c26281d10396047402286310d6e14e429a81bf038e1ac448b8b91087a243c2218bb70be225f248bca4117662fd4033894a87c744e402286310d6e14e40df81c70d6214ec1f189db148a2fc4033894b17fd0f8e2aa81cb2272047448b83e292970cac91743e3808a18c435b81bf038e1ac429d89cf12de123c4dc89e1025a4794195935307c5245e2aa81cb023a44e40fc89170a762ec404c843d008a06fc358853b091e04b48f28bc323ae2e7248bc53b12fe10f453d49138a7214ec1958a4488b3187c3108da6883f05bc3408350823b047465344198cea146c36881d10aa9047629b853908b210645e28459023a106429c8537122d106623a83a50832116420f8913185e0f14619491387a60f3468a4419823a073c2aa81dd08ea011429a841926b6487213fc27f187e348a22cc11d039e11d402284590aaa1ea628d864288b3047422c875f096e116408e875f0d86077429a804526b6075423a921d09d51e4e4de8443178d1d7e06681dd03b614d4368875f0732) (ReplayFast.packedGroup 6 0xa945fc81850712248c3cc842512210e2637088110f7a1df41c5418586b6079c25986e102ba0e641ce822d10ba0e243bd872f0ee206147f7811710a90a961ad86e102ba0e641cd82a525b624ac3cc842512350a9615288408dbf11e427884d7038623240a8893910e62fe44908fef0f7a1cc42eb9283113111e627888c9096605441cc839b0dba11e436f87c50bc6179420d89208dbf12cc0a88399073a1b7a3e2c66f0a720e641cd87d125521f7c4908bdb25b622bc4b1883488f312cc36e84f109ae070c464866f0a720e641cd839d0f8a21ac3e387d325521dc4438881108f221d23e3c3990736178c2f2841b10e1182e71f860b1c9d0f9e1ad866f072e0e741f347c586b613c4464866f02a215b41cb839d0d5248748ae877b07cf1cbc3b890f307ce043c2408e868ecf11040f9926301361f1c38887e88dbf191c32488e48cc717942f388f117b622aa330c399073a191c3248c008c13112c30444b38966135e0a884d08967054449d84d70965151e2448e49034e3a42259c4b317f224b40a8893b0ada008c1cb801307320e6c1ce8547129e2fdc5f0863b1faa4b347ef8481024a3a2a2a3c4b317f224b41cb839b07b64b347eb44b382a224ec2b6801f072e004c1ce895b09662fec4ae81c310fe151c42180af088602647278e3f243a182e23e8e548a8f2fec4ae8bf7129e256c0a8893b072e0e641cd92db125a10a41ed8fd709af0e8448e44b392b6054449d801f0026187c3758bf7038644e44a7887f015e210c27d809908863942218c39b073a47da216c6eb0a4a44e20a8c0bd09660e643fd839b073a11e41168431119a1b7c0a8860b072e2464216859d0cc2036c26b854723361f143fb924711ce238c1ed8fe91fae0f246f445478dbe216c42884f50a8e1f143fb92588cc31b7c40d87c50fee1984331925910a1198e1cd924711ce20a441388e28cc3214c92388e0885b10c41cc87fb07360e7423c84b3085a2464300822d119a1b7c0a8860b072e198c40d8d770f8a1f04429882d122a238448687f70f2e0c94324925d24a6491c5c1900d0cc215cc3a24663872e0e6406d8d7709af214c331919a885b0e641ce87fb045a10c446681510966182c1cd8da308f2135c21680db0dbe182c3b3919b0a8e13d442d4767872e0e646bb86638f821e5c3e287f70dbe214c470890d02660c943249253248e2e0c41c866300561d9c83191a689af1b7c29b83970732406440d8be71aee1f040f9885312362454470890d0f2e04cc32485e501821bfc26b87d09037466c931881a907307bc88a47378aea33d42c087368ff7133c218c1510966182c2b685690ac60e6c262893f1222215c3fd92b317f220e44918431104f019c1ed8de88ff7054426289111b462f92216c42d17fe246a216c42d088a24aa3d5c52b09591c961cc839b17a505460a8884e8e431fac6c9460b8a3e298a0a8c7250026008c09188670c8e04d40f1872123be12cc1cb839d0dd614942568631117a054489c882682a3054445f8bdb17f222a430588d08e4312cc3d588cd0dd6149439091390c624b3c41388bd0dc2019c91747ab87320e6c22087ab104d1c96259884f259e1c940e188cd0ff6110441347fb838623341cc839b0f574b6c9724725896614ac39281c311991c9609a8397073a1b7c0f78b93222a18c48a1472180460e5c009839d038614945ae460b8dba182a27bc399073a191c45844b391ba213c05e832b0966233467d84f6896702f419586d50ada18f426288bd118a08ac4338c030e421c943d587fb096627645fc88d098070e5c1ce8527095a13140878c07118913de87d84f724b623246018866980f04d46b54c059e0a3abc14e8e14875f17ac1d74c038a422f5a5f8c399073a191c3248bf082a3019c0f5832b02a123c61cc839d11c608b449148b18c9223c2455c399073a22ac11688b090d70e641ce86470c9221aa600c93f045a239a4c0c5e513012ffe1cc839b08664b6c486461b87e63cc207fc61b01fd2f4e066842297a32fe42ec49d78886275a3a5c5e717a508a604b822883b3076436842e38afa481a07fc0ff06760b8c3a590be9697058c1a6458796962f42109c57d042501462c3805091e323c4116894697fb13d43cc454989f615225fdc6850c3d2fe61cc839b09092fde28d8a6297eb0c2c1244bf38d920b42479c39b073a23cc236891497e323ac116894297d70f6c4904be7905a2f961cb83991aed21ae435822d10e9298e1cd839d14c52f8e7818e13053a3ab25f0c51d17ad2f7e1af917897b717f41cc839b01ae108a5ecc4811d19212628384fb129112162f8841a88ef230c0118397002647c40b3881f10de21240928067090a11dc6ee847f1ae511de23d84771ad112161cb839d1ae237c42428dda97af05945c849318a2613ec4a848e591ca08b44984bd5a022309c0d74bd3887e473a5e8d22b24352f3e19480bc8a130d742844bcd93ce3eb25e2c7551b360b525e1c69f178505361af814c97871a5c3684bc18c4a11c25ded1290c252eee34c8c9897673f8c74c847f20012ec6286850715ad139627284ac8a9b16fc2e086d0818b03142f5854c97534b1c93f4b718afa2dc25d0c5f315092e7e86685710b8a0b4a5cec6bb0c5d2e562df85c522992e3627c90f0969b1d549648b4c959b2b3421a8ae2969b17fc1684a29969a0c845144b818c42))) (q (q (ReplayFast.packedGroup 6 0x1004296402388ee104c0c481510ada0e6c1ce85090046100405a8e49243a14b623e8e4c816b02d423b402387360e5c284839d1fb2070c23b818902a215b40118013243a3f74240812b1d11142620981c308ee06240a8856d00460e5c009839d07e60fdc05a8e41243a391424081251bf111de23b84130732007c1cb80130736431c26b81c323e202bc72583f31c8511de0c484f10a0e13ec23b8a63129111e623f81a71d25113e1cb839b073a3f6c7fb847d1ff5104e209818902a215b423c863f089d11e61cb839b073a3f5c23e8ff0889f0e6c7fa44138312061425981510ada0e5c1cd839d09ae104c269846d17ee18ec48586330a123f8a209c4d707322fe40c484b302a215b4209863b09ee18cc227801f002611e48f88167015d11e61cb839d0a62069c5d9444f872e11e422744f792a20f6c4974413830a0e6426b8bf909ee06240a8856d082614a405a85390bae48741ed88770a5a227a05ac5290732007c00985d7016914e61cc8bf90a5221c40c481510ada175c90e88950a5b027422744f792020f6c47b4413873247c423b818902a2008c00f83970026059c05784130a5a1a9409584f708fa2f62296c3990cee1bb429c86aa88ef0e640c4815109e2145423b4509874223ca27bcfe707f6396a1ccc39911a111e61fd8fe2889f0e5c1ce860a87b311e428983d91101104e1cb839b073a3fdc7f283fb1cad0e660c4818502a215b41cc861f0826298c48084fb0c7e1502209c4f1073206240c284b3072e0e743518e7708261424294844f120a13dc19184508a13054401180130249104e0a8802300260e746f0812487330e64209861f0d46187c20982f7073a0e6c236818902a215b41cb8e770a1214b48158b968a13054401180130a11104e1ce839b08da06240a8856d082618ec4988540882706240a8856d0c7e19dc1ce839b08da150442486eb08261aaa1ccc39d073611b40c48569073214e42ec85dd0cee0db429f86ab0dd621242a0c397073a3dd47b6847d1ea514fe1cb8189073a39dc1cd846d02a2008c009812b089f06241cb839b073a069c464844f1ea23d7c1fd8e1e8a7305442b6863e873305442b6863f0c3e19dc331839d073611b40c48151004615a41cb8013073239dc2ee836d0a7e08b449f84fb0e0614e44a1453f8cc6008c00988e709f61c0c47585398dd61aac284c529024913de1cc839d11fa08b446f44ef9f6a11f47e344318d861aaa209c56906da1772152c1570a060d844bf4185830a06260a888c2830b061429f84b3086223320c2c4b3030a062429f82a510ce2f8420985130c661b5433586470c9213ba209c5130daa4a0440487f725c64a3a152c50908260e641ce822d0a7e144c25986330daa19ac0c4856d02a2061431d853917c221d429d84f70fa2178c1cb83990736106c43882a51fa914e61cc839d045a05442634509882614fc259818910d62f842188bf089df19840ae850909de4592284c56907b62f44478441387320e74116853f0966061430f8bf90826232227bc6d509ed104e28986330daa104c4918fef0f6e13de40192808827144c335841309df1edc401868a886319ac0fa850887b313c45eb8930831314fc1af866b030a05c40a884310a6211e42b6863b0966007c009818912660f6427784f7015e34248f8872f1272202c36b44f78736187c7258bf917d513be04c861f23e220d21ecc53f06be12cc36a8151126e07a41ec41898daa0e5c1cd839d0c663fec8038fe70d1a0fec23f8189101510c6218866b0a7d11e628b8515127910c626b818509660e6c1ce853908621b0c36484ef09ce13c423c84f7009d14e61cd839d0d761544273443189ae0e6c1ce8431172213bc362847909e2061425984f70a7114fe0c288dc89ef024439287590dc2079c6848b750e5e13dc49788b50a7a17ac3e9453982a20e641ce910325fd11e60b8856d02a2061431d84b3003e0e5c0098399073602bc30f8bf908f220d442288310c66391c7ea83fb08023fd223cc1850c3e2fe404c84f102aa15b40a881850c7612cc1ad91f30e5e202c23c893d0daa2f7a23cc39b072e0e641ce8691125e10ac7238e4f08fa38fa218c01f002605c421880af0ada05440c2863b072e4d94419443187320e740e984c303ae075426b8541030a12cc2b485d923e2343c27884e301221b442f186e103ce34248eb872f09ee251c29d87d2881b168c8904185830a2fdc26b43e786560e2e0f6930a854b0e8443741859192135c3758151003e004c1cc839b03860a942aa9139039e02bc20e818510e621c440f84fb07b610ac7f9418582a2140c0c28835124202642158e50830b0d6c28184b30ada15a42b181850712215c218885487131b841958e9e854b1b7c23c84f109ae070c464866f0a7212cc0a8839907360e741528bdb0dc20e2443e892b030a0f6c7f78945129a1dc43238feb1fe210343e9438989660a943708bdb07061b7c27884d70386232429f81510ada1d642f985d70d5248745e1838910e2207c430842b0182472a1c4c339003e15a414a84b30dc22f6c2b6856303ce0d6c0c283e70cae1dec96f831d065226b4441935510410a9623c84f109ae070c46482a51166218c5fc88ad1fde1ef439892830bae2222152c47909e2135c0e188c909660a9443e886b17f221c42f586e125510a9636f847909e2232425981e706b6) (ReplayFast.packedGroup 6 0x2d208ec20d0416062c87688b6816b0834105818b21da22dc05c83591196209444588cf0d1607d41198091072d02b643280ad07b202d408e81fb031600840088fc5024a39bc4268117118102d60c5820d041643b417d40ad815a0834105818b21da007400880b51046198417f40b5823a0834105818b21da02e42b78021003a15ac0088a490b9a223c32b8b3911260fb42b492b323e2225c81e84f10a36227423886a307b61e647d880b51f7d02b619e80db003a0044161867d015a0edc29b81e5111a04cc42541e58a6e055416180b9067a079405f80db041a00741048011015a223404c8e271c1a315c17c836a85870cf40f280db041a082c0c590ed017200741048011147a0f6405684130a7e0b0c29d8cb311f609e444d453f876e14dc44d8135109514de0f280b9017e025c3a643b78316083410590ed076d104e0c5820d041643b40aa83b78a9e223a161c0b9017e1bfc0e487730eae197c35786e10586242413c88a4867b0834105818b21da036c1ec865685f70d6c45b411d841a082c0c590ed023a198c2f282fb06b6187a17dc20d0416062c876811d0cc61b9c0fa8537082614fc1db80b9041221b443d843f06760cf42f38ee1225a0bec6cb467d81b60f6229fc11d076e0834105818b21da02e410486630a6e07d437384130a7e21b4434887b067a179c21f92510f821f343e8877d0c8a4ab483c453f841a082c0c590ed023a198c20986e703ea02e41ad89070bce1f9a209c66f0bc904762f2818b023a19f420988690bae14fc47644138bca19f4106820b031643b4209886d041a082c0c590ed0cde14fc483441388260edc2f2867d03ea10d405c82bf058214dc0c5833f05fa175c345c6e3119d19f608e85e5076e0834105818b21da02e4104890310f223a40aa84350cde254c81c81e70dca179c0228ee5057e0bf208ec5e5076e0834105818b21da02e408e890310f219bc4a985e70dca27543be820d041228f44a0853b0416062c876890312aa191c35c83410869047608e85e5076e19f419f84348cfb0834105818b21da187c436411d8bca062c2eb868b0bca19f437382330122047233ec1f50cfa02e2345c5e50316175c05c81f50a1e19f643d85e7087e3a0a337c5d7031517962e6888a886714dc10682090dce451c3bd8773039210cc3e845cd841a082c0c590ed0cae29242a743b78bca082c1db887906b63c1a1dbc5e503160edc2eb866f06b621ec21f85cc8cdf082c78345e58bca0834105818b21da223c43689030c3f07a4106820b031643b405c85d7120e143c3a545f98bce1b8c85687530c11179614c83b7841a082c0c590ed0cae3c1a0c5c18b05321cb21b5c3b70709062e44588db03160dac30f8233031619f4054836b012202e445b8825017e07c462c86b30882231c6dd88ca83171b6c11980910bca21940f3818b118e05bc8eb88b68bcb0d94432453d83e207b440c80a9108d10d61068f1e8867191495842ff815a153a05cc8a701720bfc94484330a7a10d4337883e85ff229c17f928910490bfe05c81f322b60bfc2e6c20d041615b6791833b1e1d0bfe45380b905fe0834104820b23f641a416786c52572241a29ec5cd0412082c834892885ff07cc8ad85cd06ae17e447a82ff111e08cc048846285ff118c103820b053e0a8475540b98ada229c2e689250cde254c2f2853d041a0824105928923f60b3c41d84330d921b1405c81d521ae0d544748903041a082410586e503e23c8c7878eeb067e0bf61a082fd05fe42ea337c209041641a2335c645063510ce2b688a70b9a19ac219883a8cd715b445385cd089610dc492466390f20d6c481466190560d6c40e4433886620ba32bc65710be0d6c447465786b20d844364633947a13322fcc20d04160d341a781d50d8a17e230fc8db06ba22da305c1f11301173606b85fd0bf115b61058209114e0b3c8fd81cf0d7e41a42aa856d0a4a19f22b6c8a70412082c83491fb0d7e0b3c0e785550ada146c33e456d914e4a24104820b20d247ec35f82cf039e15b42aa92eb0a62081c2b5820b0bba1aa415d456d838619f22b4c56b0bb9158e223924e8a9f081c105918a8317081c10582bb0122062a2a3c43f1bcd150633a86aa86d70834105836b169514fe21f91548a7302a4119430186021d8c7e9441384123b920a5c1eb00ca052a0b7c16f082514b60fc8527035d14262be83d31e9513f625a809489ef0d441a685cd18ed135e9428ce723d512ce0d38085234511e62be85751d7911de23b90ff1ec20fcc7a944779eba3d9c1fc8f4e889f13f487c44199c6e3f0c0bf8e8488270834105868106a90f66975823287472dfc1b28a6a81cf05f4073439d83da44dc6b5439b8af20e8a1ccc1f308310e5e2258a2a85bb11d416e424f843e374a0c4c5071a550616373915882a3403c48b40af849e24d2011c6c50d55007e2a787c10f2e4a92009c18507360e741cc841317f2004c269846d11ee1094479401383120e64209856d02a2008c31d83d909ae004c5fc84b307360e74298801f015e10041cb8ff908f239321cbc39b073a11f42a340af872e0e6c7ee8633125e109448f401f804605440c48399082615b431d83d909ae004c2988bf909660e5c1ce83f307ee13dc3198e45034e39da009c01f072e004c1cd90c7089e47c40b383f3015e390a011c39908262fe40118918816b)) (q (ReplayFast.packedGroup 6 0x21ae34d8804807f00fc058485f803a217a25ec4bd077d21a63a3901890cf0c1492248658096160c6a348538c1e214a431c58f215e025425d8a410fa619e4920486189a211d453d485f8a7a0d4a42ed37b0b5d216e3ef824a90af2024058485585321782429c01d0b5a184435683b690a3041401245cb8cf2172a427ca0d1412283c50881371429213634c87e890973ae470e82a11e85139e33c84e68ab70c642c585ae88af15ec81843f18ab616e422b84d307e1212670e8eb9053a3c3a423c7e705e121165f488448b97172c1f84845a02e2daa26bc4d7079a4142421c7fb2365210670c8f4f07ee3d3241fd11d01d920ee77c8db0827304e408648399bae0d3a41ad19b20f64d22419c58d234920c687791632249015e02b805303bd20be0ea9097204a17d4210482d821618b4117482b87aa097c53d48298c2e061a412c04d04c20f3c4124827806205fc82c4825829200ac03848238af244423ddc4890f7642cc1cd48218116077a2aecf7704be36e21f5c3ed07d6172c27542c38d92165416183c080b3157402c45918aba1642339c55d0ce5207e2ae8ba88a9b15742a6481d8aba2f0240dc55d17851ca62ae8728844f157411348198aba4d8a40ac55d1ad920462ae93349013157496346258aba1892402c55d26b5200e2ae92d49003157480a47fb8aba35ea3f4c55d1b79024e2ae80928fcf15748c446ad8aba1ab2166c55d05991f7e2ae90e0886b157421a47d38aba416a3e8c55d20e900162ae80048207157408146d18aba1b420efc55d03bd1f366c18ecc8f8f157402c83c082e7129491a40f981f205cc08d47c588962b2a3e0c73d0dee34c23dec02d18411ede2bc8c408ecb15e455b415b82b61d923cdd19900a11e6615a936a8f2f002c3cd477d8016091a3b8c57b1df916962d085a514ad1d8e0d7911d09591d5e2b385dc82a7054c5c74753801631ea3a7c4710c4219c435544e58a1a34aa26fc4df09c91d360f680af25ee088c2ce826e8e9706fc2d686608e5f146c89c471588524ce2325d1190c96091a32fc50d1bcd09060f686e1248508a60a48970830f03f423f845482df14342808b8482a729b42828b84812f2094120871511b6025c37080bc812f222c00e8357041a082c32f877b0e5e1d2c4328373012e05bc9ab88c702a6072c0c38229119613c437585548e97222c05c80bf003a0d5c0e188cb08821d3a38ac24111b6175c467801d06e21d2c4324241904a090421e88ba848300441d387151e9e22ec05e83a111821b5400e83570172090481988cb01324bd443247158e2a110c46747158e2a233a120c44104811d2e372801d06ae02e4221809920651cc662a873b0e5b1d6c24982f706651c9651e83328e2b02e42f3801d06ae3ff2120c50d04810d1604c83448e1f075c0e8934280b301646c646df812e468236bc15f035d0a4e04785cf05251ae606a80248d6702ac05183d88d5f3f8482490ae886f10dc8e3469184d2429224dc49b250d0006000800702311a3e01c825b10020b8a346c0fd08ad020604092be8ce70edc33985ae842307fc108468b83d6019c38a8a2c8cff0dc40da45918b224cda009c013173d19f60098f628cf3004c33c466f8026334a0b6c01302d906fe00981be8cd7004c84a415f8026057a332c013231d198e00991ac8cc3004c8d746578026205230fc01325a1179600992ca8b9b004c6a5457180264aea2b7c0131b4915ae00991ee8a9f004c5a745498026478a29fc013219914f6009867e8a77004c8d545398026440229bc01321d113fe00989f8886b004c387443380262012213c0132119001600980048827004c81a43d9802640da012c01300490ede0098570819f17fc51285c7019d0e5e362861283b3075c0ec436b8aca16d21afd22d13890d161b2896c8683095462142bf8ade0afa119c45d046504762b7811c842700e41094033806625ba19fc4a307490cf60fa84fe864307c4985416982d24d02022c04519ad0bfe0228d0485fb004c15e80b921f90bee1af868e85830cac8d442bf8c9e362a119c561252907961e7906283171b54332415d8656267a08ec64f145d02d612f8d50815f0c848b440ad815e3a7475782551af9007605c820b003a04748ca8233016a02b429c8568825f05741a240b5840e082c05a80ad057600740c580b904123c1c77282c1025e20fc0f28e83087e070c41d41e5815a05c429e412f83e2082400e8ee504163c1c21a8ccb012204bc37286e112b104be05c82bf023a0d04160833f003a02b40c582fd025e23b421981c312a504be22190b0816b007421a80b5023a02e410682090416208c45180bf0bce07c437291531e0e3b946658773067e0d0437f82fd0fa204bc335888c816b047400e80b90416465200ec0ad041a082c0c590ed016a00740e181e506b233fc481842711e90796056818b003a070c17d88a1016a109c67f8892803b007430082fb0ad10076056820d0416062c87681c303ca00741ac81f5120500760f280ad0316070c05a820d041643b405c801d0ad633fc1f6915f06b2240c47a88ff23b2152429588f883cb0bec05a80ad041a082c0c590ed017200742b5888f11464ad467f88a111260fb48af8bfd03c90bee05a853901590b0e0668746816b02d408e8359046719bc4454189888206220f2c66f11390496708829b1bfd02d6056818b0386) (ReplayFast.packedGroup 6 0x24c67db8eb11b5a20042bb802d1fc22194772492f87f63d02496c4011c2d05b60b684e892573b2c6e8825f1f9524a61b18a72918b292c4fb80bd118a4ba455649198a1a2462492c3631591248e5ac8b5b23b22d52490c35906c2299226fc4df248105a601286a702d1247e7008ec908063b2a36cc6d92245242656e850314a51f363e691d08fb720fc14c87db03f61d648f886a9193224241469313223224766e98aa28fb720fc3ed8909051a245e3e6833723a11f6e3ed8909051a0d5c48e9313122d2476146838105321ba405c8a8301da235494c8613108636443e5491b900a18ea48cc51714a5245e564917515851f6e1468335100e242430080db1b563ce475787db107e3a023edc577005a1f6c4328f2f205e3b8a328c405080234f22cdc6510b3524568868fa5080238c20aec13502b924467128ebf053a3c4a486ce151e661004796490b9c3a3d3c2028f6692130a64308828d112a2132483ce191d660a74784406d805a01b23edc577005a1f6a432c25910c91f6e12f87da845300ac114490587020edc45587e7253d240e0c28ac2920345fc57244bd80b212f40ef48ff9e8e36b412c8ee491f30d8490d48019d623d1c6d6825f1001223e7588f4704be36b2439d05d143d0a3614680ec8587333461483d519c10a36916888f058609bc111804701da0a3406d8601049a0a6488e88d5072e4c4c438835314ea21cc0fb85991df121c64388de490e74c5c439829b1aee4c5c6d08f0b1b3215dc3ed488f858609bc076828d01b618041268eb1100221866d68f47223a42bc79e918107aa07ec43048739afa3ad44478eb290033ac47a38dad1e7e15dc016887285870b0c076828d01b6093414c85ad04ce43d488e8de511aa217c400829f11f229d40fb918111fb30c447e8eb707e63aca47ec29b1e1a0fcc78448f981da0a3488e85ad112a184400e8299107636c40fd84cf09761f4c2a686650bbd200614c8f431d623b946d68f3d00960f4c2be8d2508ea0ffc1f98f451e82488483e80850b86371c73b42c381da0a3400e827504d616b41118047223a1844307887511aa4a646f2885f11f2200411d887d070a23ac18b85c3058623ee6d8932090030a6440092451b6229d247cd2990c2221d4307911d003a0a647a18f3d11f221f447585c308c923e695e880191aa088c02381f7213a200247bcf431e7a11961f98f4088bf3abc14d8f04853f3ae414d8f0e824b462c09282a1053e3aa2219cf2b1c2a0a8475743858ba2109c467428d81da48b4076828d225e0a64219827504de0824111804711aa4a641cb884308be1ba435286a90ea2184c1c291f1060a0d542b78373013e0294232802488bf088c02388431932092c1828dde886703b414c84330bbe170c88e829910b611da219c60f0c2203b488e88950b5a0a6422f86a923e20a64076860f0866133a47aca670a1e2da242dc1ab19851d4637481be870b088c023824b1776216a151c84108020fcc70d428d86ae09dc07680911bca0a8c3a88779051a0c74065835701e207841c2428d853203b4146822104e90a3614c80ed1bca43d43ac823704721e74919820b051a133a479c57b19d523c6980833291db16b43078097076e27242e1874691d722ac18b48e98cf2150a1a4c1db20860b52045c08b0691239e455831a9177201445d42eb876e0bac2a448e39f9214ba426d3670b6a21342ef48c18a7a0d52400c58f100122b62a685dc90df1a6440840818076020222fc1ab23e2133c0c981a5013e02940fb92991df2210c40c845f0412083439292aa88bf1344012853908be238c2564433a36603dc524889511aa10cc5228de511591f461bf86d10fa22302219c6110b5a0a341bd843310dd0a3629e87d30cde1954125828d225d1d763ae920e8cf719ec1aa47ff9f463de47cf8fa91f4a319c3ae87fe91cb133c8a78a1e91c31ba447086d08cd7027c33546818d0246fa2edcc9f0bb5238e402863c9147005445148e18b220f0c326853891bf40ec13748dd8c4a436a187c30f108d22b61be8373115a17444558092872f1aec1cb48db80b20f0a187c30f060e09ca15ec48d246902e62f982bd01720e0c468c5d10dd21a64467c8ab0da123361c182d105a6014c46145338a6614bc245846c9197442c56148c981ee4a5a463c2bd01720e0c36882d51156165c12448c594b2281c57492a115c9230e3ef8248918319ec1db48bf8a8619441db48bd89a212b425b84ce8cbf2dfc32f8b789177189425648b78cf242aa45ac48f0c7d22ce2a981fc916316441e048af9b8a3e9c1e78f9a915b0dcc1be86a1108e4d5a455c6530c9e0eda454c29105a1229e2e283b69147006c0a148a1887e26a244fc4bf099d227634c86a10da121b6436889d1b9a0f146e5489d879a0f4c7d7489b972a177a44cd05d099d225e6df8f8107923e0a44ac1d103ba03c2449c0f103ba3be226dc4db0235223e01785750fb519c62ef8671076d222e22f93089113027404d897891073e047c283f31f0d13de2a6881b0bbd0a3e04184f7051d220604686a690ff165c5fa487d8446011c3f3830f0a9a0eda43dc52f0a6619e493c43f9a1520fe47d9487983aa073c0d8487786c60d845404875803a032c00985f3225e2354356879c90e70f3c3ed487197424c821fcd0a907f121be2a1853887f33f0c1fc8fbc90db3eec6e783c91f65))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23541a94301817a2dbc5108b4716a60c0453342ff90f60bfc0ec43558cf218ba17fc4e30a5d09461d1865e8483467c00f416994ce0d945b7405d87b212d402e40c5902605a200fc28d0316031412885a9003e0d542d6860f255619ca062c2510b5216b400f83550c1e20fc06291f103f64acc29486a923021f2c266801d00d60dfc67e8d03199a34041e28a74818b007c128860f0b5216b42ce8355051a0ebc12082ff24d6340c06242ff84a2183c2d485ad003e460426781d100d50906103801d111a22941ab874c831749c405e40c5899e01ae3748539084e150a00fc89b06d60d54146801f23e207ec272806b0f960bfc95b84cd0a32062c062824103da0cac5788b23164a29843cf8b2684831b6c50d8a1d1412284450a89f1142e244c2f586470cd20f6c3dc9166818b031419592748317007c8f8835506d601ac0fd84e50f960bfc95b87610b3a0a341208f911f36062c1e48dc484830d541b5801f00d607ec27287cb04820bfe1c086ed229e195482e84c5045a08242c792fb0c5a19e429b86d084830a3400f84e524ea07b436d80c506d6167495b818b09ae1094590418b91f623da035c355051a2c3c799828d003e1bb427280c506d607ec3e5835523e21d84587806b05fe16740f6872f098a062c324877d048119262128b0683171b6c5768b1f16262c14325818b0bd619246f987f523222c623e5d19d1eb51cbe1468355003e47c41b5876109ca2c3c03581ed0db603142ce92b704fe192c397877d87a60f347c6472f83da09048288b0a8c9723ec43a40c5963a1094591406b941e49cc4278f91098a0e84509401f851a01ac06284e5003e1cba062c64b1431007e3f687fb141224c4508801f0db607d4062464b86562caa035c72f07020dac1aa806b051a20fc3be8f9109a2133c23a914f0412163c0768dc50c9609947628b710792218c7cd477d851a1394935472f851a0d5458784e524d63cca1d7cb0f14321f2c3be401f803e49a41d7436b86d60d5439747fb865602f23f6c7cb06562c7421c8b2a8f97283c21c8a1886d70dac0768c990c951cbe4ab82748a2322fc368435586aa16a4133825086ab0d54374836b066e16b419983810a2247c40fd92b30e5e14a40768ef9099a03dc11690cb08e114461b5833706660d5418e85ad0a220074307867387021ba41c24511870216b414683570a220dcc33b867301da16b441f91b314921f2c1e08db08f97378c2f888e08ce70e042ce889111b623dc3228a3d05ce19ca288c357051a07dc67f883f24d620ec432435586d60cdc2d6828d06660e041aa91f103f603b488e8ef925a6473400e851115ea21b43d2c9351605144695b861b0a2228f21aac33706660e041b585ad0b3a0c74146835525322354076828d03ee1fec8c08ef924d6282c05e8afd221607bc1ab87a5003a1914445861a8efb283488b8a1a86d70dac2d4c06b051a2a3a1b5c95704dd03161d680c486ab4a7457e42eb9d823b4c7678eab01fe3b22109c5a922ae084a112c2eb041a0d5205bc057048d01ae05b86e900d60e04126929906d61b242f785f3044a07ec39792b322323be426687fd0635089612680ed016e0dac84d828d0be617bc374916d0c9608921b5c24d016e1ba494c806b0c260dac9b390eb11561f2a30dc09f014a009205bc24d121e186c1268c99016e245a335c4cf09a2124411640b791361df405b461b9ba6093410d431fa1ca03b2128c28d063e2bd2112d26b043902be09f866a80d701ac1268335015e1ba414682251e664d9c8b6926b23e21cbc3b083e90267186c79640af8dd209345d08251026501ae126806b051a089419a87590dda094412687ec80d701ac146824d066a089479988f908a101ae035828d11fa02ba3f6d2a3263113966608a4080d70a34112824d03ee0cd403587590dda37cc1289181107e04cc9b383e90d6e426c98c4133849a04ca035c1f723020a34935806a82674a8c129406b844a24cc0c284e503da2c34596806b02661fb218fc83f26250896193831f141902be1468a1916562c340578223044a43d4577493586ca296a0c5cb1d03162c5247cc4390a1a2c7a00fca091432284450b86e703ea007a1d7c3af1431139647c8b1b09ca2c7a499ca1908a224c62868a1c91fb297c59646db8dc21b6c59743af83ea1b9c50a8a09075e283a47dcb1f06ca29721d7c3af142123e61938a0e91ef2c7446d8647162d236e58e92e114b921d658e92f71609091611182450fbf011c3ef4865a2162c6a430ca3d1fc208b22b7c59111b51196246856e851b0a64146821b08c92006193832914711f6e2b988648a133bdc12c8dc088cb0a343ed80ed223a200423285090b6a37942c68861053d21c678483d51b31119640080ed223a11943748613262621c42f888fd053d2006076911d08ca1ba43ed828d199220042da858d0fd223dc6f1867524cd2006076911d0fb60a3430080db1e8e200449848619bc623f2232c0ed0fb6218488e85091bca119447d80ed0fb621842848de508ca225446a858d1df2217c0fb88f88a13184487a858f10e911963ed80ed223a3cf47a18eb1051a44bc2848de318621192284cdad1e86036c7f085091dc9218607689351bca24cc400d0f501da1f6c30080db1d6236b47a3880104be218249ac0ed223a1f6c146860101b644bc98b8931126703b488e93132641) (ReplayFast.packedGroup 6 0x7c87283d30b060a647968f33162204cc08583ff0965160e05981c30bbd0f4e902863f21ca160c0c4801f08ea4bd4059829907a61f7a482cd770bc923f64628a8e91ef1d1c40980d5078523960c28a9491b704fc47b482ba58202f23b3ce2307aa354a0c4c8e5031108966d98eb91ed220ac7a7418983123a040c482731aba089448682138c024394109422583123574139801f0c023a047968dab1dc63ce44c48ac3158e15d43b3822487a73cb446d8daa83132434308860f003e160c1e98299056e09ac5de8189119e47f20c4c989158606243ef4583849a439498c43d38c1e007c7968dab1e660f4c4e4807f016200f498c826b1081084e7968ee31e723abc23c8583042512ce2598f368cc7023c33148f99d02240a47bc0d525dd236e1e98f32919f10f421c8990888f259c47784472415094e12690e504a5022604481de918b0d8c55948bf817a0cac51341f3823e063402c802483d307cc0f4895e915b18e41db47df8fbe3cb2119ca430465229614583b691434c6c13f489b8dca275a44cc9891576182c56240b7860202da448c1a701652236857859490eb3ae46d9825b1e6521968628f3290c71fa41db484f91560c622cad14f077a367c2ca8318813b027404d897685af17f416b48419312110456142d781ae0b5a12bd149076d0956420825704c2095470745098a123e5a420ce331aaa0964705483b9f4e371412f8ec4875f0ebc48a8f90902f110c45048138b9a106a1aecac906ba2ae2400d1ff16dd1f562a887d50a6114ce34d86930db5074e2ec86ef0a99068e0e98532832f068c0cb81de8ffb10e47b847f588722e2a3f6c01d034a34d23efcb711d5d16f62de85e08fab19e436847cb9cde3cf47a484d71e3d1f1633b87e88f7b06145b447bb94160c9c54747b9948e1a8c64f479f9d622dc479e478b8f164c72174c2e906351e362288b788f17137473b477d88ea2dc23a6caaf08522a923a2cf4f1d723dac90c8e748e5f089c8c382cc8dc71dc478e46df979e1fec4fb465f8cbe0a4a1fece1d1eba0ff47b346db8702233a367cfc31ca205f474a4663969a139a2e7c78d20d5107e2e78297083e1a1a143ca350da108fe143823e8cbf46342ff4657830a2f1a325ce75090e3daa273c687083e311a230c46109cd19260e881ac8b4f4dec2d945a58b4a2a342d38a54886f262c566898b086e1f12304c53f05a917b633b8d208bd7387473a817d0b5117964008ec68b7b1a6c45645a99e9e3c8c7b584d71ce915c626b8eac826704cc799423f847e0eda29cc8ab078914ce0e681ac8a5300b465444ff84be1ef2272c3610dbd08a6240822880270dac00942a383da0a8a271c9211a15135e01b87ba81f300c407c44ab865616f2235c489267d0e8e1b584fe86bf0aac5a840398072474a196c32d06bd0dae94480968627174400f8097076d0c0611187de85cb1b7484742a38bce2742120c6e30c11039e01a80e6844b09643a24137841a195a085ce6d1e5a3abc90c8f3a81b3397c734829d1bed031615180a790823d741fd8e1c814303640ef401f803e175c05091f103f61bb400f810b269a0e5c36785f10bde17b441f80ed01e2235494c82411df202a405382b10192089400e8d77037e0314298857105b21794180410b814247c40fd86ed01e2460444a80ed11aa4a643e583a3003e028407682b7056202a40fd91810f96174c0788a890192090494c88d5112a20fc3ac86ed0b6a45c42c587e902160d348ed8333100e135a085c01f014203b405381fb01e200742a492990216130c00f80a101da029c0fd80f1003a152405491810eb247c426685190d060b9419988072632220c0b48a9f15322a94554927b026d0a365138327155904e618b87d5082502860508139051a0cdc44c42ff91d6082418942bf88060ffc71a423395aa0cac4ff40a1803e03b4158912f051a028410680a70826174c4558139066e0c64119860f0c22163c4824233803e03b409c82b9066e0ac405485d721ca0dac3e68587118904e614682bf01da090400e823314820bfc00f80a70142104c2e9924111560c6c11e823b11aa198433c853b08d613ac09c84ab0c5d0bfe00e801f056e0e04810826f0b5a183c30887e70cc108ce00f828d048200742e988ab01da447461882b70bae029c05482bf07021344119902118e609bc2d6860f0c22198417f88ba87e7098c4734233899e28f4104823d04761984267823309a10afe146801f0ba603b405380a105720afc00e8661115608f433143c58faa198a146c28d078a03b426884cf003e029c05085ad0666174c15882b9056e44bc00e866107b219bc22e84c3248a09aa1d7c915075e100c71543c5803e0a3419983c482a72a2c0a943c98b0e3e1a1e2c46901d90a3600f85d7003e03b4271880707920a3400f80ed05620ae4054833309ca30c488e84d702f214cc1e28fa11f2a0fcc7d244e58c2245b21e4c0ed003e0a3415b878b0666365427283c915691396199828d01da007c15b878b2631138e89791310f39135e2c38882879310e45cc428d84820a34076801f05620daa1e2ca8b12110dae1cb836a863f29341b28ac8851b0ccc00f828d01b603b4054831f06ee201c3e68aad0b0e3b0c7c48dbf0aee273c7c1902f1dea437c40b43af922a3e521d1c01f014e0ae4307801d0e96152440c87e70c4a043425084cc86d7)) (q (ReplayFast.packedGroup 6 0xe2670b892f1e790336002816b063a0e240fd80ed015205a407880cd16c61c545b543898cae0c741a3c90312690bae5b7851714cd0a1e2a88286800b001419b42a3958a08642218988843327ec56289091535001600282b90d522552002c16b0dd6175400e8219056e09bc11180470732070c15187b90d26412c199913906024c0418585330cfa22b4002862105d6133425c8e73068e4a2a151c2b704de1bac1c49139126608f4151438983860adc13782b1003a1bac27885250d2e0c0433e833312860d6c5108a67017a0e245b2439984320adc91d434788f61f8210cc2190f72255210cc39904c60aac10c801d0baa05ac07681c3066622ac1a389550a4a13341758a3d111a39da1ccc219003a05ac37585d504de088c02383990f721a4c19983010db64c04185867d000a22b431084cd097203aa1ccc6eb053203b40e18333047a24cc882895a843348ec155821884ef0ac4076416b82d60ac4076816b055609dc18e839909de141c20f8dd28a0f2b144c49141153513be1cc816b055609bc20fd1ed05620abc4aa80c50d461a5c34f808f0d0e107c6ab83010a3e0c14175824b208e1e2a1ccc33702d60aac91d40d581aa092a15fc93b208d05ae0b582b705320c7415f80a90b9a17ac65d895b0572088c02385eb197602a418e8435034e06340838105023e0d341cc880109de141c5b445eb857200743bf42bf857e0c740b4854796d62da447a8546857f05ac15b85eb057e1e4c0b5477f866e1dfc2684793a0420ae4876835a8bd709bc48e435b96a60d6c53342bf89a20a640b582b7057217ac18e8793057e093423a879e8eff175419984cf204222ac11e867d115a117439242bf863a1dfc15f840910891e4e1378dd31f5a232a3bfcfe1089517ae2f590c90caf480c19b45eb82d60ae418e8f431e7a0ffc3c9444b9d623d1c6d68f3f18aa0134926416b81da05aa15fc657030a1dfa0b5c2bf02d648844aa42bf82d60afc2f584f1063a112a473c4b508dd17ae18e931d07310afe0b58127057e06a44aa40a180ae0c2405042bf857605ac18e82bf111a239c73b839887471f0c85783a3263e0b3a15fc31d057e0aec0b58c390bd524fe131909e91cf01043ca47258cfa109c31745eb8e4a132a15fc2bf127e17aa183cdff16e238620b5c16b19760c1c15a895c860f05ac2ec92fd0b82252447386ef06661b44183834f128925268cb880112c525162c38962927f25243c9416b82d61a8c4aa416b92b2257415a895f063a258c49f817923ba05ac4a8493f927e25146b04963863a0afa4afc52b0cfd0afe15f8f4292bb256414c895b92061d124acc4a112ab252489f8f66929341bc70c83ff1c391c063808492868f0d1c8618101063517366e9826f0b99239e4a48cc885d3327c47383328027004c0d6c1d5039e06b210cc337066608641318bf305d1254e75c8f6904be36ca4a8c75f0189253e75d8f7304be36d24a6c9390252104c082831a85d30e8c16781db05d20bf24a4c37f0b0d251e5e5836514fd182e5b189a30c162daa15fc2bf0f251dfe5a0903914f91ae606886b88b9b3eb43bf405380a610821dcc5cd0771251621f8a6e92870b9c8764941884203443af40238d7e008a014c02909b124160c28b8b120a2cda49fc1851ac110c635e84308b37363c18143b98772166a49ec3010cf9112e5b48b6b1346112c695493596662dac49a89a2870f179c1c348999346112c5b442a392060a8a16bc2d7113124ee0ce819103bd240e5b5844313451dfe3bf89028f7b21143de4939801a48a2490c43b087a264a44dc58b10350bae53c8bb7167e226c4db40ff92420bac5b880fe8f2711443c949379a7e11f469d45b18fd216c249ac1f112090e665da8bb7073226da151ca2116662dac1518b469267007421386aa9263428c815862b232d2496209831a8d6b05f472c438b8d6a0e2a490cec909323eca48bd1c915cd245628a851314b122666c0889889df13bc7e6491389ea2dda487ca33157a01944db490983da24162f38d9691f705bc5c748a58a0e13ec5c2488da5f605e482b40ff9e2e3dec7eb80ff1fbd222636186c90d96144240bc81716f9215e0cc885690ef06840ca881e904307540ee856e902b00546164323817a0c8c5a442138d5a229410947df80b2077c3e380d10049142653a8e1684e3385c7a180dd1b59095e0ea842084a7021c41042138d5a095a0c4c1051029042e085818904e6084c37686130be2094c48242298cba15cc1144253911a201a109c10b04e6007c74082530a12042c1298e8104e209cc14c821284e3042c740810b04e609c22cad0d914ea38a2138c2710216094c00f850990ca2622138c10b04a60624376801f016637cc0e18167248243444418255245a09c212ac9251521094e129850904aa100477f44b390ee23ea1c2c8891475042e0c486ed003e025c307810b0b5a12cc1c285d30cc2287c36d88ab0c560c521c2c189021616b4135922d0966183c376801f012e1f7c6d889090702453c1c285950266177c63f83e511ed24265878967013610f470e47df803e025c9058381070a160e66080c48967042c13584b3056e2432259c10b04d6183c0c486ed003e025c91683af0d6e170c2ef8525099a314c33784f687a7019c21e8dd882171b7c085413384fe0f0c00a80d50ebe1d1a085c90d26ce0624376860f177a) (ReplayFast.packedGroup 6 0xae446440f181da03c400f85fb0bba007c147d11d000909f65b48a67171a2d9a0dec43b0fe903c607688ed11ea070c05280a903ee255c126801f04de235494c909d01e208242a2854901ea23cc0de84f1003e2354137831d06664084422827d051e0a7c43e48f3838605c40d588451ed60d6c73a88f31d7123d600f88ed015217823decd770f7923b647a88e311da255c13788d520420ccc86e84e304f923d647188ed12ae23541378373066640849ab82351bc923b600f88e30bc109f617b824d1e3e36b47378f4904fa3ac21ffcf431e7a0ffc7a248e3803e20fc00240b59ed23ae46d980b51eb118ce31980bc9197007c42248bfa64e0fe237ac391009a1bd2453c263213513a64a7928b09d116462c883c2914b278431f435f9cf60d7c6b24383a62239fc1c143eda1ce2ab2046c08d07d9130e2f684c2911336b4772804b1e7a36b44a58f4689f32da45b38af514ce13e469c47a591121e921d9c5790765226653f851717951ff63fe8fac912b025c20980a10635224e12c8f7688f311e475985771ea9173e2e782e2911b3c4475e488b8e2a04923aac2350ea922261b08928908f194463583ff18c92036156880c87330e6442344e989d23d4a42bc0b30076215a2b8c5711d6639c46c38f208ae329ec2b88ebe89d329ec75d43eb87d613a243ec45115f921be22889a88fdf1d5c3f748519b5e037470c48439cee1e32329ce591ab6097c70142278ca6089a41dc2591dd920d66a982591c1115c653d85711cbd035606a842290433ccc70a84031e6d05be0b788fa901b00ec09447e1894648d20b7c16f09ea2e2221ac919086a2962297c9b113b6278c40689c6886b143c572411f823e10d21aac52f11c60d52277c4ef1ecd0406094920d0201097641d87e11bde09746c247e184c2096c76a47b98aee33aa3c9c709000e01c23c5c6390d261a6c49e407580ea01dc78c477f90861d4a304c6eb260517261b586088a5315ec29442cb8b920b2a3bec20d10a11d9e10588a6861f1af4187405d801601723a2c01f11d91cde106887c8d171124345472587221cda0d9c15f0365058649c816125cd1b3e090811f0049060e0c186ce8203040426147158b8a4a6c46b46b994f637fa2a0c74505df0a7c7a141e983de07a2084c2f105de042486c451b8dd6146c2a0467d96be0a4a165c2cb24f9022662280890ebd195e452891316f1192e325843f08822672325c99b08862ca2319ca0b106a2bf229fc5610c9e4a7a17ec2fd0a7e0b4a2b6c56d1e85182e24e81b0886b088c02384348bdb1af444445eb917e110497c44999e360cec7be441d9d8612647c0431f8836107435f831e8b9b40fc4af4551839e20822a3c3cf1fd914ee67b8f6486bf0964733435b8c963d9a1a3c9c705b625aa102ce3907ee3f020e9c1d30b6e00140e984b9012e09341338269223a0e9c1d285fb0b5e4bcc6a7800d08ea17642b0858d0b161a1424e848d040a0d1c1af86eb102e3dac75c84d91ec90d1e350835a840b4bcc1a4834724d9074e19b80050e7209bc2838475012e0014131911d06660c1411e81d30a7648dc97e8c83093a123426288f7012a10bc102453b86660c2c1828507012e14ec00241d386660c2c1118047012e1dfc0e9453b891a1c9213ec02b04f9109e6cc8e1101ba3c3a20cc6eb084e4c0a0c1c1830831141e1d2800489df36d406e8e20840b36cc75c8f591ece3c8c7ae8e1d1eca00b40268204897340fc002447b8c660cca225c4912629107e21d8b7287471ae4210439986fe0bb21c4c1690f3d0e0e5db85a317710db692082ba86bf17b4355435d8aee1dba1adc5d50d320d6a002c0051b624ca4989800485af1d9c70c428784de0cda0b5c6eb2271035e1d1924481a7402406980d7077d031e7458e9707aa35ba002c005050605ac0e180c681d3253419940c7800a16dc063816b0dd6001497985af0b1644e444a881a818f031c65e800504d209340b586eb053216bc979858b05ae204440d8675248211da063c00504d205ac375828703f6424499e80e9018e21bc690867710210a1e002816b0dd6175404b82870d324bcc1adc6db06650a1e0028269057605ac2d792f30b1603144aa8c61011e0a1a1a3c6eb0706182440d831f839e15520b5c00502d60a0a0f9c19903e50b5e0488ccd018632543be900e850717ec2ec41838302060c6fd416b82d616dc002416b800a099c0b58283057200742d7858d0b164a6496c888b0a750b3e349869b10210a0e076816b82d619dc1418371232e0ac44aa8d57018905ae14180050b6e05ac14c824d04d24bcc2d785610b160b5c1678eb91e9e3d9c5b8848308ea18fc7b542d784d2099c1b882bb05ae16bc2c580eb063a1a5c34f8227068d0b3e048881b034e030a141c0050b6e0c7c1b68005063a099c1a38283226a0b3a18fc31d06b6151a16bcb5f188d086610c8b6885a312247a742a39dd63da412c8db28433288405e9255168d05ae44c901a819b0e8c7f04005800a0ae4076831d068e001415787c306ae182a002c0cd000a05ac14c831d06be0adc158826f1ba60a8c0fd80a9219233c410c8ac5063e10a4449844a854703341af82b704de0b446e9831d05450b46066835f056e374c13782b1000a0b3c16881d50d8a0d4c1ae82d686bf0cdc066826f000a0d7c2ec92370b820e648cb880107110e66002923702d2))) (q (q (ReplayFast.packedGroup 6 0xdce00f80970b5a0edc01483c906e6118c22e84ce88c700a4267801f012e16b41db860f0c2219bc26181d908330f042ef83f98c1e22741f7853486e70f2400f80970b5a00a43078611098e19bc3e88372879316b430882eb0bbe0db600f8097115a1702175c4d1005316b43078611003e025c2aa8167039607340e781d10052133403583f9040a33040b386110aaa072c0e681cf03a200a426683f9040a007c059802904270e9407542058b5a183c308801f012e174c3a582130ce2144440c867903c21d1c7ad935f002a48fc69041e18d0e0db2014c6110aaa07440b3860f049a007c23a81e1040a0bac312880507921a142eb84610ce23db47108f751b6a00a475d43c98c1e18442aa81d102ce072c10282eb0fce31fc15783c885d716b4308801f012e1d2c189837c840b07847b381670b5a184400f809705d61d2c1db83130f4a02cc2e1820485d70784308855503a2072c0b385ad0c1e007c04b88050d5a10642c38f4483c3007c04b86110aaa074417586c307f2118c32281cb03c2059c2d6860f0b3a12f42e982131156161c50f8498897b059c00f80970c2215540e882eb0d860fe423187a50c8a07842d6859d0ce231fc0598767024a062c24cd1210179118e167860887f3059c2d6860f003e025c1fc837d0ce60ccc50f801f02ce02cc4104461a23a062445d43f98c2215540e881cb02ce183c00f80970bae1d2c15787e7079319ec1bb42eb898a18442aa81d102ce16b4307801f012e15343e886d1076e19941e483f911760ddc88e86110aaa183c00f80970b5a19e433281cf02ce161c47a82710e8e14bc05e8a6905d626bc115896487f3007c04b85ad0c2215540e8860f0da219943e884c502ce40fc1bb85870f2e152c1e193690b960fe21e4c6110aaa074430787e7039a0f249ac85aa8793007c04b86110aaa074430786d10cca16b43e887e70ace07340b388eb06ee287c1e441d98cf2076484040f18b5a007c04b83b7062603c2225d05d0e6e453a1ecc56121022204230434d894e13441fa812683130214059416d87b2130a042c4a1010a070c0b385e0810b00ec05880850942247442b81db213206640d2818d094e1294048816d004601fc25e89c903124dec2d78d7716d6268c5b1846316d1062622591730942129c01186e90312124423a8333143e1ffc7c3416d807602c404284a1012e12443a9816d123a215c0ed9099034a178441b89c912660d34498816f124612647e14933923a215c64c91a508951ffe78a87ff06763de2497c62926463e2a396c72d0f0124a60d384a1197a488a19ac04704460e0481f83350215247633682b722f919b616f8381100e32d416fd225008e088c13541598cda0b7c0ac42cf89b60b3a48dd2930c4214da1b1c6ed22350d661b18b0306b22d821b1c68506c6419227ac4f50a022b921a6c16312620d3248cc081066d244e21f88e49213321452548a39146094a31ac6170c6923ee4db8441176921de3a98877016523de04a918d00a523d6099886592820c0a338c7390f79170621386ab0bbd109e2e0867084f32e6c58a89b7167e09e421348638c221fa42da484f8f9a163c05648238912208a3fdc2651acd1f062db90eb0215096e2bd802d04b6085234ac02b04be1362207c3691a620ed490b840f187919fe2bb825f18aa0f3c3e046498aee1f048fc458b812a417406b449584d244a21e2c5110b210c8624f86950c7503860708320858b1fec51141a3803a1acc0d141098bae173408480050baa0dc400e81c3058a205c1e280ab01460adc1588275092a14e44038f32878b0b142e68109078912560668d770bca3cca1e2c5d7000a4c4c415886513450c8e0e1852b09a104262eb837103860424351869b0d260c8c40b8cd510210c8e054902321a5042616285cd0a8a042405581c3064619fc09084d08647070c2eb8371102e175400e86970d3e16bc2c487e90db630d2084c3710386175c40b83a70a8a16bc2c589e125e604242ea801d078a14ac29186970d3e206c36d8ccd0c92340c24a893706450f162eb8371074e15142d7858f0386205c2ea801d204e213c2a28a1f1e6504261b883a70a8a070c2eb881701460ac48b985af13c2162c2c783c5021215b47918eeb1e661a7617c8b448c93075c32445cd8b9a0e9234ac69d0d2a201443145cda23a1732479d0a50f7b09a43de406980d236aa476d0af021515be25d856e91c74c742b8461f8666187c19b408b8f3a022c0d7412f96f604bc5ab40af803a02bc813434b86960b2c368444f824a113c52d468b817a282c57f8af515d61a2c4cb45f984f217e204dc09b134521ae351891a89b71ba434985d10c1e21ac43141b18a561eac0d8836f20ad112622480e4864f186407d84da830b0c9c0c248c983da191c1958ca48d1702fc2f3868a87170cac1c540e583d6019c370832b26a20392228c451178d1fd620d842103b602223e2c3770a6211b42ff86808f7b099408545fb876e1f146894053a48a014c12545458bae001225ccf271b52097c756429f9be200246ad40f19876054a074c05710fd027e35e8b9c810303b4078801f00760a7c00e808104ce235494c84b911921dfc2f0809f034e1b3c21880e88973007c25c4081853e0074078831d003e238c46480810bc24dec0fb809f034e05ac94c877f0a8a1b3c808801f0f8e1ef214fc0f1034a) (ReplayFast.packedGroup 6 0x64c0cf81c302e244744e49313036216a2012c01f0bae02cc04b86e90a5611843a8801b803e009c00d807f004a175c883402580fe006c04880270ec219c400f8929018643442d6860f0c22093404b808f0532174c3a582b1004a48fc06881cb039a073c2a9887b040a42241e1842081a3007c91f892921a2183c0488761018618443f38475012e034436188ab078a0d3c2c38333143e21b420e40d1803e434424f89290c1e02443b080c30c221f9c2458475012e1f443e983550b0e19e426f84c5026621b43fa89a301fe10ac5b140258122434449480c30fce122c0d081950a4e3ee4055802525ba0432012c097004a01640b684ce811f009c03f801b01221d84338801f1252030c86885ad0c1e184404b84f70166109c2ef8c7f0342065429085270b8a45242b7816f113e1fd443b88a9046a088c1ac886d043101fe00d8091004e1d84338801f1252030c86885ad0c1e184404b886b099a01ac03f84f70166177c25d8655032a17148a48a1f06660d6444b892e80ff16b400d8091004e1d84338801f1252030c04b860f099a01ac268855300fe434430885d30e9619bc3f387d5032a068c055810d0fbe206203fc01b0122009c3b08671003e24a4061860f0c22025c312874b09ee0ab425b88dc803719c416f8027003612843078611003e025c03f87e7020a1d2c27b8791073101fe3078611004e006c25087610b5a007c04b807f0e960edc3b3831309ee034407884cd09760d6404740f183520dea068c3ab0d02417a03fc0270036128403f84cc811f21b4042c271134501fe3078611004e006c250886b0b5a007c04b806b00fe14c400f80970b5a009c00d860f0c221894326806b205a023c2a987d10ce202142b38761032231fc15d80d1103208b407883490df903c615d856702c20a5a068d1a50f8e094c8248296811f007c04b86110c1e16b401386710036021431286a903521284298846d06ed02162b384a110d6345c04281a916621aa44608376810b159c04284270bbe144447a851b098d021615d81e1010a01fe32688b6803701fc01387610b5a183c308801f012e03142e18d17076e1f9c0478b310d52230400d88f506ee14741d4401b8fce2014312864d0a8622dc9338a3504f6003400d80d1234a1f7c0cb855306a9023e308807f0c1e007c04b85ad004e1d8406285c3076e19c43f38d17011e214c078868711d20212078c2bb15ea265c579843d0ad9023e14c8427018a170c1db85df0a221f9c3548125010b198c27385ff046a23da03fc0270ce21d840618075999a00a62008cd4804f009c00d8015001a00a42d6860f0c22007c04b8671074e01d42eb874b0a9e02140a989c900fe03441d1874707864844047864d05761f44078838103a21b1c1bb82ed0dae443c31740f1802a0f0c3f380f082a7007c04b86110c1e16b40148027002a01d400d800d0a9e02143a583a70ce23d9c0a98ccd108e101448e80c282a71f9c00683a7099e03c651e8333021501d6013800d074e16b400f809700ea0edc2e18476810b4d64125844b099d01d6042801f012e16b42138027001a0e9c014860f0c2231fc03a8cd518fe007c04b806b0c4a131c2cd846101d501d600d8015001a007c04b807f00ea0e8a042c01f012e16b42138027001a0e9c00d80150052183c4e4816f00fe0e8c63f807591c2211c6664027805216b43078611003e025c0138085084e0bac078856718fe0db403a83ef02a627241fc8747090a17b42a841538ace0fbc00f80b307f901d630885ad01e2159c17580290c1e007c04b807481e30bac00f8085004e02cc33880970b5a109c01483b70ece0c4c2e1816f1ece21240a980f114b61c9c2488379030505be3a281dd035d021601484d1003e025c2d6802703b20edc2e180850052007c04b85ad004e109c0ec867102de1c3c3e983130c7a22f20d7c7d3003e025c2d683b70b8618443a289c903aa073c2b7848482df007c04b85ad084e0edc2e1916b062600a488e816f0e8a07540e781ae82df00a40b78f6683b319c400f80270c1e18442b391bd07de0214231911d074e36740058372810b40fc04280ea804f00a42d6860f0c22007c04b85d30e9619c401382eb237a0fbc0ec81e700160e9c2318491099e05b4857810b06660e043f38a3c83cf0f043678463223a12346ce84c3099d07663078611003e025c24285350e8e228425a83bb100a07540e786cf0ec5009e01484d10ce2184400f80970e96183c013911d23461172013c6710c22007c04b874b0ba6183c01485ad049a009c1e4845c80eb0764030c5ed099d009e2e9860f0c22007c04b848d074e002c01386c30d960f1403083d904ae13aa030c5d30c1e175c00f815307de3d9c20d89c8804f0e9c013848d0946174c30785d70532184400f80970fa207640a983ef1ece0a7c27789c9090a14d482488a10a22348414b866706ae07a441e898313ca27a44b989eb136626f40f3815700c21b545ba82fb106201d41fb80fd04223b420f4c43903d21b644e1445d9176030c3288ccc8793183c00f8097076e184481f84cf0cde07641f780ea86e7007c2d680290c1e18441b9911d0f7a02cc88e8091003e025c1db84d108c21b3c06143738052007c04b8373079206d420cc6cf09a10f2601484d106e6007c04b85ad076e46f41e4866f08ba106426144638e1e22ea1e4c029099d)) (q (ReplayFast.packedGroup 6 0x3ccc4538eb883cb00bc2ba804d01b6349416e81e4887307dc8c081c31195023635f83ab01190fa609381c310e6132a123c8fb087210f44e9408d8b86177c2f892c9002a170c1f4808d09ba003414c82b5074e183c2f893131b3617bc2f9801f0c02125c4e48dbb0a32091c137827504960c143e24247848e087c13b44979d723da47ac867f1b6511b62f9853f1df6042a046c5f10b86023436283e909d64b2400690891d4e25521d5c5c3003e025c35483ab0be214dc1f492c9011a4224953800d207a25521d5c5d701e20eac30944658d761ba46ef436b8b1a118a167c48f06d504fe083803b22261fb40c681990c36152409f81de85070b3c14144638b6a006c2d743bf85422cf21dec579073642143c185590f450d0e00f911d000a4cb202cc059077a0d0c0b1868283e307c4998405980b20efa1fac52707e9118659a875909a111768f5802b089d116e02b8398889f0ed40268e52859f1a9400e82ce85eb08e417a444b8c6e15cc2bd8edd1c0a39944138eda848726fc4f6897505b6277a10acdab1d5e3cec016857b09b2085479a873f036e1f743714197991a00b412140298052065a20ec0291145106e0148918859f00a4167410d805204321a5c02906950f1601483c4864300a419044058052136a1fdc02910c502be01480ae810300a404043f9805217ea1fbc0290b210f660148894879b00a44684089805202221e5c0290b610176014805c857f00a415f43c9805224ea05bc029016d0f1e01485bc80d700a403543bb805222721d9c0290a2107a601481e8875700a442643a9805223821d1c02911610e6601488c280af00a402b438180521dfa02cc02900b10dfe014881e86f700a42a64379805220721bbc02910350dce014872886db00a4408435f805220221a1c02910050cee01487e8866300a43e941038052040a196c0290da1077e01481de858f2e8c21589b683430684457425580521ba433a87e881071f34196810b0106070c74082551e55020e00f875301061f3479588c50661020e00f86e90ba23cac198845f01061e746f282c7059219dc46343318f9a261454a844111c90cb62f081c3065a060c795845f152a244c54b432d8bc2070c5e688f88603481431d412f966a04bc4d342f5a6c217220d1c1a310890a8e19592de84b300a43f4830104e5093e57c8afd0a1613cc52d8de115f5087e6e9821f049e48b4711424f849e09346e990bd1dce1004151421f849a374c10f90a506bd087e1278dd304b2087c9168e08843f0cec17a824f049a374c85e8ee70662203c3c4871f04b20fec2028ee91dde0d0c2e1821f11fe00345848dc706590cee127824d1ba642f47738331101e1e2438f8259005e086c8728835066a3bb407e82b519d223fa19ac62111690cc623a824f06620d7c244847f05ea4a1c19643319ba60934852432d90763dba127cdb71ba6093c01e8835049a42f46d784011b65093e126824e85eb36e44498ef28587098c10f41d78a8a45f209bc1370476075a154d1a50ab50a2e57a836114cd07862f881e109090a2622d855483af0a2c144853883a33da47998c2b1ed5030e7b485811eb101d6033898c808f1ea46b54029805219b491a866d065a011c01486c706fe1b0466480751b12161a03ac02903a2075c252860a808f19b43f080298052331c1c0920b199a01d41e88cd4805301d40238ccd0b3a030c1118381066209bc110802881870a6402380750b3a0dfc2a282c3185220046648731065a325203acce100ea011c1bf8381066a024448e82a905ea030c6578cc506da0cec34e8cc6866b3334014c029189901d603a8cc88553024448e82a880eb0cd403a8c4d0566030a1b6c26919dd0cd6670891d189a0cd4666840507f6337466886a9246d0cd600d833486d712d469643558c5a32c21a7c1490ec90d2685e854504350c4e24b9286861f127c8a242fd8d1229ca17dc04b09d9055601b848902dd05360aa917916ea053440584ed00920722178cf6b01ba389213dc48904f50bae48b8ac885d30ba40c0817f1c750ba635a8fca85bf18648534297830205f472d427b8af203ec30c8b3a84ef26242158aba84af23fc444416f87660e6a063c0c71d1e031c1eb816e82db05b4730802b1b09094e01a845724261e4c3a0406da426001c036423f8b9a4daa00cc015003108b68459118843315d41e340e98d9603a2105c91d10ad0826104878a840b0ae442d4183803e060a0f9ccf305d102861c080a083d31b24187405d807607ca00cc01900b9079e1b582fc836700740d941e18b1a22820eec20b047d07663aa83328363110c2158baa835f007c0c182ba8347007c4e4409d813a296c04c8984834306847ce83cd1b9106861e583d71b85065e040832e81a712ec0694195a1ce2da20c8d01f076e08f4178418384ee12a20b7cd7507a235a20b6c02d006a35ba0a9c5e10eae0ab430380b2826702cc70b40d5993231fc2ef87670b86035c3e180d4821b4bcc2d7889b19e1023e24e807f80364c4a012c02500361ce41378275074e002c374801f012e184c0df8ba10c721b341828464804b023c28f802500fe17c407fc5c7018903c600d861281a3003446f408f804a255203fc01b1509009e0da844e804b175c012891d003e02cc295922d223a1c3a012c01f0bae02cc29585d10dd2006c04b80250bde17c4456836d034a) (ReplayFast.packedGroup 6 0x1b2435f85f30bee008c05b806b135a1f9411a808b0fde0c52035c069007e17f42f9807d0386287c04340698026042405280690dd202dc001807d012e070c01288a9047201ac26540b78cee32fa052c013007e000c558823508620dbc4544087a0323cca034c03f00fa070c50f88171e65004e00180130dd217cc078401380d2412408486a90a56148c03e81c30d0a05c480c8087245a4dec3ab917d0025021e7ae8af7109641f415680a50eae11c2034c5231aae1f0c067403f810e01a41b8803f00fa070c354907f0127205c1fe408780d200fc03e81c30d521744043809711560cca034c03f00d206d427880b7063a01f40e1809303a6205c425887c812700fc03481b50d3e13c405b831d000601f404b81c30bae006c309875117420ccc43e812511160b9c957403f812601a418e807d0386032401f86bf0d4221e407482d3067a205c48240e99bca1e7416a9021172d032603e809303a602dc03481c30d0a05c4291852b055a1d5c2388817014900fe03e809303a600fc2188202807f01f404981d300d2070c34281710d32067c074832d019200fc1af830d066503a603e809303a64a42064c153102e02e67918f6b1cea11ac7a7409380d2000c03e809703861ba42e88025202202e404986990192023423b40c98766131a049c003004a40442eb807d055a1ba4218802321ee49043a780931cee22fa05cc003004a404403e85d700361ba405b806903861aa407885f10be6070498989c90a8102de05b86e9047e000c134806900fa070c3098ba1245a151401285f1262640ec4e4800d1ed639d47a79185091245cc13c40b7800609a4034807d038605c40e9903b26d6003c40b8757095245cc17993130b51021e1dd808d0be227241fe4069800601a481f854503ae021c0cd818f03be02244784087a07e075c00180870a8a09bc044c01b10b9021e0018069207e099c0eb807d0a8a025c810833323ce0c2411e87150792082c09280230ce61a2a034d03f03b6151403e820b039e01a4044852312a901a603e81db0a8a082c0624003866e000c08487bb00fa042403480038212000c82a8337016e02e41b781a50336063c1dd808703be12fc0648c2d05220c4420e408781720dbc00181a5066e042482a80c9010e30b205cc3370212000c03e80e903b6082c05c40e98006042403e80e9007606640c4837281d3042419b80030173415436f8432816f0424001905500fa16fc05b80231122067409282cb02c24b0c16490450bb902de19b8109000641541b781a5033606a405b81030b0a02e4064c6df180902e686a80ea816f000c0c7819b034a1b1435f86c9066e042482a81db059602dc6028319100d02de16680b68007000c06486a10d320cec2d9800301921a641fd400381921a84084821b00060794064836f021201f404b81c30d0a05c40748159030a367446b80b903261b2480985fd063610dc82b80a48327171434c86da830b1aa4064415981d2000c0f280c9030a1aa406c891105ee353c064836f06ae070c3428171155a2a848a387730ed209040ac82df090e0fb2074c00303ca0bdc0c280c906de04240b8821f01d2404c48880d90d52353c4a7848705be1f3418284b881d3079410f80e906161f32074c3bb0191000e0f2818501920dbc084807d0386067c84d8193042a000c07480570d921b146c8872f0f9903a600181c300fa0424064836f030a07940cf82150326426c04b86990f3a0f341dd80b701d21f0c80c825c800706140f281092136070c064836f0356024417b83570d0a05c45568aa103ea1b9c8a387730ed209040ac800308ea404498e4003848a39f472f8e7b0ee21fac3f880f30e86000c3df424581f609147bb87b91d7d091616f8035229505667948e6b1d5a3c942bd848708ae33ac39f81590df509061b78aa106ae0b6482b90771bc22aaa10ac21f01220d5c04b8aad130e2a8412081f511520f3454c8bcd0e1a2aba0f2c0c906ae01f40e181e50d8a0854048819f0326116c10f82418bc62ab44c391470ef61de438987e3080e090455285f1155d0856084821b01921aa40f286c5030a0dbc3428171048a08541cc90131a9e005c488888d01b20bb42b98487064e2f8a10ac685043e0cbc40382151e76121c7364245865e1b7c79b41e5830a03241b7810900fa070c30986990776079410f88a9155a261c5578aa10bf22a620f2c2450b2e092440a88cc830b03241ab810900fa070c4cb8afd228e1dec3e481c315fa11043ba40c98192042403e87bb132e2a3c5058065066e36aa064c6df019201f40e181e505ba40448338a23154e269c5bc844103090b760f284f10862008c43c80c90212086c3428171066e3abc79d8e6d1e5633dc22f8f350f3a3794246809305aa359c041420386f617720f2c0c903ca14ac19b8f3683cb042403e82ad038640440f28203263a1e32101d0110a461a7c97d847106f21d5c19b846c83cb404442140c98212086c0da81ad024a14ac34b869f0b8a355c062903d0016003425491850be6231a052ceb91cea14ec7b5407d81da060c53880a5003e10e40548cff0ad2152407a80c903ca0e9c7ad82dd003e036c7878db11eb23d3c6d98203005e3d7403e86f5049a169a16ec0a9003e41fa0f2ca71019233fc054801f03ca4dec1e041e58872070c88e80a91aee3da47ac8f4f1b66079410f8bcf04be)))) (q (q (q (ReplayFast.packedGroup 6 0x14b4417804f063e10ba037c43b084a2f745f68a3f04562fba01acf651ed63ae401a8e7480db39d47998f691b663dac1148f64809337b42a39002806713d405c8ae080132ec4572851315a1001e88e876106d640fc6118739067e0e941d3800b000e00cc004829f00de012403686ed09de007c23a8e791ee63aec07e905310dd01261d3800b074a00cc004806f00920dac839836b1b36184a037c6a10d320fdc1d184bb098a0eec2f880ed102e3d9a024ccf10bb20f0c25d837a80130024024406d99e20f0c26286ee80931ce475c84031bfd002619f903f009239f40198007074e003400587391a9e0e941b5806d00122c044d082af01a62f14350834a8013157407e8395122238940048f7718a21cec78982fb1de501b623a8095215e12bc25d806d04ea01bc3e180d710ce0bdc0a98f2880df17144d082af004a1772024c033000e0e9c00583a508ea0dac39c8049006a09343e6821f10fe01b689d80cd07762682024d03f1bee40fc2018e748067001c1d3800d0e7240fc6a783a508ea0dac611833f009201b403780790af6085c3448c930fe213643a180331a9a097c6fe40799cfa0a5c07e811b0e361cfc03c808901ce0efc269875f09a902266af825f1cb901e68fa87bf05423972037c33f0e7240fc1b580071846012403683a508ea39bc07e806f1c7a3f3c6ea817f0aee097c675406f88ea0dac39c888f006901b6037806d123d01be70384031dad01b66a7806d1cca37d42b9840302d901b664985731c0a100c76a4049872a0e9c00687391a9e0e9423a829f0092380c7658e631dbe3b7458480fd0c2e15cc38b87a108ce115426984af0ebe02547688ea500ee0f7c0b040499a9e0eb40248e6f12563f347e580fd08ae136430b857b0e761cfc90987a10fba119c22a86350cd247ac32d91090f5901260248e7d2016396c07e835c8093353c1d6857b1cf203f4024876f0e36396439f8c8c8093185c1ca80fd20b22c240ba811905d205ec3298145191a1a5439d83670f424824233845509a647ac3af87b51c9601e404340079846061472b903f1d360cfc80387391db20e9423a83a7053e0dac8028c8d0e821c7407c873f0fba1c2412f8573001e3ffc06e83d700da0f740378f4b028e05147d5800700923c0467580890ee61dac76c844b0ee218541178f7e830b308c70f8c2308063d920b6c16d1cc2324c7644079809201e4108416184022db20afc8cf1081056600185e082af1d6c07987f9223d054e3ae82e0829b018419641338bc2007c1c2813282871114928412b8c324c3a08bc12b022e27ca07fc0ff029a133a07fc31d016e1b7c0a184690dda4d3c97a8df301e20e9407f414d803e050c2f58003063a287c82e8cf303a102de0a18003016e05341ba83591e9230ac7a3414d82c6287c36f831d0286000c139823d18fe1d9c42f815326d633040a64153863a09d20a6c0c5239a11da0a5cd9d24d902de36f80030c8602dc31e414380361b7a097c3290656281a090c1f7238a007430d81b5024206ca06fc06503c61ddc3bd87230e26022c06f814a822f045c510412b822e299a081c57304be094a074cf6904c236ca068c0410c82000c09540cf803609ba064cb6709f2055c53340b98a1a2b7205bc02518fd02c629083e3099207f427081de806b00d422b87410e3a1cec3d084d908ce141482c40ab846a02ac05180970476104c0af837e80af063c0cd80570831020e47988a480fb4084143406b82fe39d2009c01f012e14da001c013066e000c352808300260424035807d012e02c436f87cd08662a3a041c01300061a94035810900fa025c05b80b10dbe447404140b780260cda058c6930d3610141e5406b8026042410d40138212000c35186a5002645f491681b4802702c4001810900fa070c009802500d5004e31f818b0c42004a058c0030d4a1a4c34d86a3021201f404b80b1036a04942e280b70c4640a43b385330b12164c11380d1258502de2e280030d4a1a4c34d810900fa025c5cb8715052a02dc196856b127102de2e286c90c3a0bd43b340b180061a94084807d012e070c05b80b90076470c0678753055a082c05881db028603a426086c90bda108c2e880c8819f000c05c807d021200ec349869b041602c4074830d019d03a61e380251271033e04b88ab062217441b6826c8193406417740b9816e000c35286a3021201f40e1887901724a4483f886905dd02e601290110036009400186a3038618fc31084592626195c27440b780061a4c34d810900fa025c6f2879d0b8a2e5c311876707f208e41139256808b01140a640a5808a44b2049c0450e69022e02281c88113011437f4087808a1cca035c64b0c6500fe7998e75018636cc7ac92150f1e338a009c24f10f9000e0848323007e000c03580130047006c13a401380fa070c009907f223a024a009c02300fa004c043931d0112415c6f087ab15f22ddc993812e8113008c03e806b1f32000c12681c30d0a05c447189e7017101ae9b5801300d600fc00181c301121a8434c922d2076002c12c83af049623bc0858a29241611144854089804608840da406b8046004c9b5806b010f45cc1b78de5036901ae011803f245a40ec6ce800f00d61eac98e82c5075d01ae82b905d062e0bfc32785c322be11ca034c77d0271008e01f8003011245f413a4013802600fc001810900d2) (ReplayFast.packedGroup 6 0x3d3c75c80c5014e037c5b840a7853219f4424409180e63dac0488f651e9e11f40008f6906d636c45b2402f9eca3dac30b8db31e9e00bc23e895501da05bc0538db10b8616348d28d17258a077c1e488b2812302440b98e74812301cc0489235006d02460398f6b1eca12047b49235000101ce0488f65069a39d423f80728123024412680dd01a70874069895281bb0d3473a90e501ee0422048c091069a39d2048cf6501fa36cc01580911e66052408c87190e361c1c39f80dd1ed218346468f4f246a3ae206ec3a506d602fe06e8db2812301c4039c3a51e9d01c61cf80711d7200047b48269154d01c61cf820f00d329ec06f822480a33ae473a8f6724de255423b81811a363d0a01ac0351ecd012e75c8f4f10ea29ec27e9313021609ac92540459ed21a4479980451ed640a425383e90c8501160258f690d223ccc017839b0f021e243ad870b00e2011417c83251e46421430a902a808b3da488f857f08c500f67758f4f1b6600bc17b803d07361e043ad8051223e3d642bf82a8807b36c4419855a800336cc1038f4f0b3a203c3c08749000239d4020803d1e4604140228f3301d20d0477580911ed645f4852862320521fcc14c813703d2079c11d80690672064478780730b720a02048c3d5005e053a022c0411e9e203c161872d1dd500f60008e751e9e36cc02083d5005e2d941a68f6b0c3205bc04884a11ecd00066d98f4f021e0004791803d01f6183479940019e9e36cc40787890e161c7c1ea859d005e011479980e90292000403840459e9e011440787810f421bcc1ea859d005e3dac05f8f590186013490a87d901e63d942338617117203f420487a107621c9403983e107e23d72079c59d036e20b417b8eeb043e1e6a022c30f02a500f673a8f4f1b66203c3c087a102a239d479180fb1e9e36cc40787850fba1e2438f878101e600bc2ce9313071e00f430c812b09ae1edc830827b09e2055432d814503c6011205fc80f0f121c2c3c087a10eb60c74017859d071e0b6449f81571dd6087c7b28201022a012c11880fd08ce20a44a586f100e202fc0f5815a807b3d9c73a8f4f1e46242c30c803d012205520abc1b7127e0bdc2498eea82a33d3c7b58151093e054e0a98f43056603dc01841539ece0604916810882a33dac19a8f650c7e18540c384af244233648a2820709960a2419b8333039a0fca0a7c65d07790456380880e806304247b58e1d0062043c7b3835b022a3d0c0da8a6b0d120bf41a482691ed215cc3d38f65091a41b208ac79912a9042608487e112a9042619a8f65093e42d40018a6b08fe48d47a740f79c3a043c035817d1ece42dc7a140e79b623d3c07b8f64806f037c7b58f651e9e039c01b80f79d7211fc53d824d01df43ac10e403781fa36cc7a78037071e4d74134849521ca36c47ac8e1d104601343c0878909da1c7c7878b09054e3d0a073cf4f1eca11fc07e8db31e660d3c06fc36b1b6103766d88c3d1eb101b618e806d01b709d4064c01b266501b60648eeb04ca036c7b48db3029200ac791831d01f6043c91a847502321c6438388251eb2128c27e806c81b73da46d993131e4603ec7a7860d08ea043c99781490f6e3dac23f921f1ec90326791831d01f6093411182f904e636cc135801b0056052402581570e0a1c5c038811908ea48d499540918d123d0c15a903a80c31a5c34f808b003e018441580bd2142168421d8f6880c31aa406f8091003a175406e84f10192149403083770bc611443818b688193024408480df024e39b408b8b648123000c04880df01b6149428f80c881b71d8404884d101ba1d5c06f86a90d46146c07380db0d6e03dc238815081cf1aa4351851b01be170c8418d170d0e1652048c0df0122000c1c2876101ce13442a986b10b862a2407740e781be000c292851f051609f206ec5d7003e037c00180dc81bf1a7c34b808b0ec23a0206ec0b3070a385206dcb1514f20d8444140d38b1e118a035c06b1c3902e62af846281170cec231407980360cda032c3a5009f4474246849d009e007c03c81a3098a059c46981cb011602e40128065087a10941a389ca80cb007c0d181670172007c13b8065137627044bc86e1054a175c4cc4065885629dc5d38a310132140c0328d5a817302e406989b51376270c4bc83db06ca0e4a069c42b14ee2e9c1a28bae817310f421289cb138e25ac4e6822b12f5022e2ab83ea80f3013c24e848d000e17c49b4842100f2075427586c303b6001c9364079809e001c037c4850be22192027c04f00de205a027d11d091a1274003806f03464b6c60e86c50bea013c275855707dd01be24e911d000e131403c808b227210b436986bf183a2a1c06d806f01722eac5e48a37177e22644a3930d06560e3446481350c8e46d4160814f0ee600ac3ed9093267a44ac5a140b988522ebc5d28a31175a145c6f58365026a191c0f1832b0eee46d4160814f081a1ebc22e408b80f2131439c849d223a001c6b180890812463406982990172022c1218979138225a44dc86dd026a0cac1c6839d0eee045439187af0fee45bc8f592850b46113a045c44316862f2451b8bbf14fe249c195838d017e04d404c87770ef6037c02387af0fee022c8f5928502ee192470140d3800e022424e907f063d02e621e843b04850226262841f036226d4214824280f3129424e911d000e)) (q (ReplayFast.packedGroup 6 0x562007c06102d5003601b8041008600ec008800f001a002c002801f007a0cdc1998079019e479c11e802d031e066c050934f00ad00f609384a1008600ec4aa40398346000201bc043005e1f040178041019100be0219313005d00d67598d7d07aa3af2017c0410f9a09d401d800101da09dc4c4884108864d3c562402d857634842e281630a7a06441a84021902e12144e44001800200b481f8021003600bc018848b1de2031491b85c31b8e000c63a402d806e00d4000802f004209d4137834d06aa00b201bc035005e0004018803d09163f442b091a52422015415f4035805e00e4000c02f006a0af401a802f0062122c73a802100023ccc036846f096a3d642578db3029200ac12680bf1b621c1401f86f304ca41ac77540359b6600bc018848b1cea00840008f3300da11bc25a8f59009a052475c80451e9e36c43474001808a00c4010800100360432000ce75000200d47b5822500ea01ca01acf4f09120892000c021005e09a419a8f691ed600dc7a78489000100c60178031057a0144018c02101b600bc01a8f6b091e00c4010824d00963d3c9978070809700d47b58313005d00d601a8045984600ba01ac0311cea3ae47b38487004209340348f4e80633d9c018802f0922041c01e92351e9e012c2418034807b0084017827504de0d341aa84fd005b3dac7918619005900c6018834d1ed500c60188eb9207e3d3c01784911ece00841268483008a099c2668eeb095e12d403d40318042006c81f802f09223d9c3fd80831ed6037c01840359ed6188406840319dd61a4481f8f4f0042006c2ce824d1b66120c01e4021805e308c017803108ea00d4010806b1ed63d3c24484831cea3d9c03b803b240a2774062407780623d3c0178475006a00840358f6b0912470473a406b88c60c045c082550b6d00860178077006211d401a806b001e0084083813b1cea02e481e8f4f265e12247b5891b064101ee7ac8f4f1b62173a03bcca7006101ae25a9211002e481486d4035806201ac73a803500ea3dac24480071e9d01d623a802f0c420b3c00783a7243a4cba01ac06b006201d401a8e7500623dac01b82d080eb39d4039cf691d7215dc0ff89531b663d641e7804d072200ac017844d191a02d40cb873b0e821cf40f58113028a1bcc38486f70de2103c05d807b00ee024a035c07312a601ac0219313154500b66d98f691d72323439e86f70e821c2439d86f30aee00b40ff8953005e11347ac80c3016a0e441e78369076a34c43e7840f0cb2196c2f485bb014901ce017803980824702018c0311cea00e4025804300d74704017404b80e63da2022c02f008a012c6d840459e9e3ae443a8a7a807300c473a903f005e124424d8f6b007236c409380030c5100e69028fd0806300e41b58db300d60524799810f005e011485e803121ca36c424580ed121d01166d9806b02923ccc01c802f1d7201d47a78db1008a29ea03ac48d202243ac076821d00ea243a01ccdb300d6051c0a2802f089a3da40538eb90072024438d8f5901860f3c64680b509fe1cec3799217076a1db406087b10f6a1c4404380f901c5029e85e8000812300bc25a8225091a1332039c001044901ae6d9802b005e01cc38d806b1d7202447b5811901f63c8c0538f69044a037424688e71eb1029e0178db3005601cc38d806b023203ec791862d041a03d407380d31d7200bc24680a681cf163425a924b076e11cc13f83e503c1029e7a78db1014e29ea06ec3cf0205034e55380a7836e08741828874812300bc24780730e3636cc015811901f64514791406b805e00dc0008f6900d600dc6d88a33021e00dc0008f69005e122c3e08031a1ca00c2039c07300731e1439f802f1b663ae40488f6b091e188401c8c8d1ed233e42db863b001e118c12a8b80807336cc7a7880f0072037c7b440919d721cfc053845680e71e146d9802b005e00d47b582bd005e3d3c000839b1ed236c4035c4fd092a042c9254037857a00ba01ac335005f00bc01a8f6b094600dc24f8051a45a255201bc02f006a3dac25384a31e9e127c23a8f651d7215f401b895300a100de01780351ed6129c2518e7506d6039a01ac02f006a00dc75c806b094a034c73a406b806e00d40178475044a36cc75c825b1e663d3c1718045a6b2087201bc631005e11d439c8036807b00f40224035806a1ce403940319ece39d4035803080e700d4318802f08ea00de0008f69006e39d4250917d056e255201ac73f0fba1d043c38631005e3d9475c803500e600dc73a84a11ece255423b821708a63d0a039c57b1b6600b439f87dd0e821c7439d87a11eca185c0178475094a127473a8cad1ecd00d601784751b663da44a9880f1e9e129424e8034805f3d946d980731ed6185c0488eb9005a15ec0178e7501fa120406e873b0e821cfc3d0871d0fba1a3408d8d9309a605c428286850a623d9a06ec02f1cea024475c80731ed6034e0698456814f03bc4a9402f9b66024475c802f1ed232340178f6900e63dac7b28db30e821e1c81f86f91e9d00be6d980911d7201cc7b58f65207e3d3c23e802f1e46029c77585290e761e8462e920e814f3d940398f6b012240fc7a7847d207e3d3c75c935910ea037c53d402f9eca01cc04880a70b1e1044106903f018a170c1db86270c560cc491b8685005d029e7b5903f1e9e11f4208821d207e) (ReplayFast.packedGroup 6 0x6c2f88613072e002c0068003019e32641258305002100562e2829324fa20da008c01f08ca20e4092835904e2265a005c01500160044353805c8023004419b8005001640ec0678237047600340018c990be2014a008c33300160e9c002800d002a000c00f8097066e08ec20981f3019e0ad40088055004a236c00c8039002e002c19b80050036007c262812900024c4c73b82c6804b000c00d84cf0dda4d3c0fc872b00b1004600b800b0c3e408c69381ac801b0094008800d000a007c2e98097066e006c639854b02460ccc08388ab124a08f43308397069a18ba008c005004a0044000804f066e006c1cb84750ba6175c01382b704c60aac15a80c512aa345c1a98587006f010412b4027800a00940088001009e0cdc00d931308ea0a6400f824d004e001401285d705320cdc12682b90711009e0008307080221444d14011800a007c0128011074a0cdc00d8027269e4c4c16380008023009400283a50bae007c04b83370036004463186ed037e269473b93050a61009e00285d7003e0c741238250804b001419b8027004a0e943748127003e02cc00d80f10be24c4c0008385058e045c6fb4033925a3cf2013c005066e009c00d931309660df40994027a6d64474002801f11b21e941be8271024a265a008c0570c8500160028061066e0204076911d051e060c00888d50bb61a9486c86a309c60ffa00ec561047a0142002c01d004e00142f086eb0d4644e2013c41b003b00cc00285e1038602cc2ee85c309520074351834d004e1ce4075401d800a17742e185e10066070c059801d26f6109c30483a5018900160198337051e001439c81af03a600fc19b8033051e001439c81af074a0aec13781d3041247b2019c033000a20fc01b81d2806717842ee92910dd6070c35485c302d6155409881cf0e8e00040448212805f133c0039132801300bc01e80330bca00246bb4033807a00bc19b801f034201249a780328093057c799403d805e0cdc3e68739056e35dc2f2890c805f001c017403384ee0002017c5d7072e007c01e8fe1205e0334857913b012a016c3578363050a07744be8141144a0cdc679811d005e00ca004c0090ec20194024405d874e0312026c6ed0071011e96b8194808b0f341be4041819e0ad4138403f80360a0a01ac88d05ae00d414e88708077159c2e188128067134427e80b1095900ae05e899715fa158c57a40098076000c01d84f1005600cc004803f0082144c503899502ca07e45ea8ac907420f4a020c033154d00fe019803f15ae13ec570403f8a261404567403395661434556802b00662abc4fb8987017a11245514033a5ea00ea015c03b09e2007c015803302ca00fc5728ae7087e011c480403f805600cc01d84f10a1a00fc0b28046807f007c3fe8ae3007e2a54146838722ee2a7201fc01f10a900ae00f802b007e010428983828083007c175403f817a00ac00f803f0a26118456989ff0466179c302403f805613c401d8ad7025e13ec5708165159207dc00f83a10b6e2f540dc402b803e02f40158ae7140e2b24175843b071500ae01d80bd09e2007c0b88501008a00fc1958041098a0594023804d0eee1c8c3d787f700ba2afc56281350c8e05743b690411ad600ac82c8c1f08cd017602687770f5e168456d815d079e47aa020c0411581011655580bd003e13140b2804713ee1b54026832b008a1ddc3bc8abf15b61fdc3f1843b0c05011e1ab81c711f9011632381ed065612ac890810f06ae105a01dc04500762454527851715ad011601d8435008e27bc02280bd05b62932023c03b0a2e2aca01dc05d155a1bac2789139007501062d08ade807701a428a8aa713ee13c403485150a061314020868500ce2b144c48885110e2afc22186e5013204d405e85e507ce191c464838b01c207c4023877b0b3e018c02f80bb022200ec378872080cf01a427885150a06010403389211f8a072c2db812d091e1234248851b018e04c40bf8d5880832a9c033806b13f6258421e84c5017a1b8402089fd018213942eb89f480d7019c4c384c500d610f4020827680d702f40728aa280cf2b3c560898f1402019c26280bd15b201b40ae806b15bd01b65008449017901ae1b085d7152501a602e84f114a601a409389ef1212293c52683a10dd644e41d28977087a3a2a034c05d14a610b405e8a4d12ee10f407289ee80bb143c4f7805d003e175c4bb809d016629340338d5280bb27bc0f78a55087e29340a18a55017a169419582e4808b131452840439bee38942448e1880771ecc38984b1038a06ec0714029805200ec2664029894e00a49168189023e074c06783368053129c0d281a7031a02a40908381027a00a201dc045069a00ec20d818880770d340d281a7031a066401d879500ba010c09f81df0102032c430802880bb2034022c05d007613140548199031a069400e86b303be447405181a70089017605181a5003a134402e866b0665011626885550d7a13343ca8333066e040423d8235008a105423b4061902e000202bc5d70a0d010e0e6804280a315941dc401181520042026c1ed0545012e7cc88e2808b0f6409c404383b602ba020c01f099a19d42f88b8700820f9404b8639115a09543a840418dd20eac355403f940628142d089fa807b0cdc0854031874a1d840278030806f1a9485c402d800602dc2f04011803e))) (q (q (ReplayFast.packedGroup 5 0x11a400886ed000203c40188033011a0312008c009000b007c04b80030062004437680130116001421340138062001c6bb80110dda007c00980b30032184c00f83850166001c062865f011a05e428440198062005400bc30301890056003806e8027004400f81c3012e31fc37681be8023004400f8001000e025c0d1803b0bbd00460008007034617c400f802110ca025c01d86e90cea0532005c24d1e5a3ce479782190fae1bcc1da8daa800f000c00590af000e042a005c0030026006c13980130016166402d801b0022007c04b8003002a0ad41558661056e001c06b89ad0b16407c00b85870032200200ac00b26d6004c0018015245a006c008801f002e4c8c3d2801981fe3a0200bcfb701090056005922d0be2004400f80970006001c2ef80d50b86011401686b68017002c009c36b0006004c7f080310215004e00880090031004600f80970006001c00885f10216016c42c83a88023001c00188ec801b0d0c13a400b8006008a002c58f0215000e00b800d0006326463f876700160034001801718fe3264002801f012e109c0098337003606fc03e80108017447400a800d0006005c64c800b000a007419b400b802e001400f87530015007618e8af50036007c6bb83c1269e00aa00ac0bd001a000c00b8c7f0c7a004c19b80050036007c12680150052241c48880352676009200ac013001a000c00b8c7f000a007c19b8015003a0ab411780ce803b0034001801718fe18f40098337000a006c00f824d120e223448880d909120074012c09b0d71005619b800500fe005200ec3d10001005605e800d0006005c63f863d00260cdc002801b08f205c400f824d009615c404d933b00863c4c75f820505361f2a009c017000a48b4006800318fe004c19b8015009a03c200cc8d90f85005e002800d066e006c5418017223a0e9481f8761000e4bd40a54017866e001400d8397002e174c00f8097003242bc06782b70016366c02683c48033001400b800d0666000c00f8097066e006c6bb804d00721d2c0fc8dbb02ce4bd418183f5099a18a4865840b1b7202ac17889b4802f005c158800d000a0ae488e82b700320cdc00d934f0532000c1268397232e134423a88010f3d006619b80050036005c88e9312802f001419b8017207e006c9a7895909a1005e19b8333000a005400d85f10c264d3c0068003003e025c00b8661003a00640da84d1091642d423a808f013e0c141738801006d007601783a4803300541ab8005003e025c00b8661066e006c9a7800d000613448de9313008d005e19b8333000a006c9a7801d099d005619b81d9002a4dac00680030b0500560028015066e) (ReplayFast.packedGroup 2 0x3400781fb045a213c005400f815a09ac005d183003e1d340004009800a2daa003c01f001e1782002c0030062001400d87c0800b00c40008007003e180400180050346102400a8011001649dc2234005800a002400986ed000e00140188d770bae4d3c00c81691be6005a00cc00308d1004e00280030022)) (q (ReplayFast.packedGroup 1 0xa003c43d0876001a001c0031205001e4d58003800600240038001087e10ec5b44009803e001c00081bd0011001e003800b056e03b2005c00701da) (ReplayFast.packedGroup 0 0x1000600140034003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27843 : (runProg 6 (evenMask 217) (s27843,get4 s27843 0) p27843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h68 h76 h88 h90 h96 h100 h102 h104 h108 h114 h118 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R Z7822 u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4932 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1937 38),Z5856,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),Z4188,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1048,(R Z5156 u100 100),Z1048,Z1048⟩,⟨Z2146,Z6131,Z2146,Z2146⟩,⟨(R u127 Z3166 127),Z7112,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4496,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1364 u31 31),(R (R (R Z5338 u26 26) u90 90) u124 124),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u38 Z2356 38),Z6458,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3328,Z7384,Z3328,Z3328⟩⟩,⟨⟨Z690,Z4763,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5573 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6753 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3632,Z7633,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R (R Z4969 u26 26) u76 76) u90 90) u100 100),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z2028 u104 104),(R Z5954 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z276,Z4298,Z276,Z276⟩,⟨Z1093,(R (R Z5223 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u108 Z2175 108),Z6203,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u118 Z3218 118),Z7177,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z503,Z4624,Z503,Z503⟩,⟨(R u32 Z1400 32),Z5391,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2381,Z6558,Z2381,Z2381⟩,⟨Z3432,(R (R Z7491 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨Z712,(R (R Z4814 u26 26) u90 90),Z712,Z712⟩,⟨(R u38 Z1723 38),Z5693,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2664,(R Z6783 u68 68),Z2664,Z2664⟩,⟨Z3697,Z7663,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z962,(R Z5037 u76 76),Z962,Z962⟩,⟨(R u38 Z2045 38),(R Z6026 u68 68),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z3016 u90 90) u114 114),Z6995,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4394 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1142,(R Z5272 u100 100),Z1142,Z1142⟩,⟨Z2235,Z6334,Z2235,Z2235⟩,⟨(R u127 Z3252 127),(R Z7220 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4678,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R Z5469 u100 100),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6659,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3495,(R (R Z7514 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4866 u100 100) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),(R (R Z5777 u100 100) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6819 u68 68),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3758,Z7708,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z150,Z4128,Z150,Z150⟩,⟨Z990,(R Z5086 u124 124),Z990,Z990⟩,⟨Z2115,Z6070,Z2115,Z2115⟩,⟨(R Z3094 u44 44),(R Z7046 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4432 u100 100),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1259 u26 26),Z5306,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2330,(R (R Z6390 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7307 u24 24) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4734 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1514 32),(R (R Z5531 u26 26) u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2531 113),(R Z6731 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R (R Z7542 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨Z758,(R Z4892 u124 124),Z758,Z758⟩,⟨Z1886,Z5827,Z1886,Z1886⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),(R Z6848 u68 68),(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩,⟨Z3828,(R Z7751 u104 104),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,Z7841,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4937 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z5866 u124 124),Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u54 54),(R (R Z6918 u24 24) u88 88),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z233 65),Z4256,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1057,Z5178,Z1057,Z1057⟩,⟨Z2156,(R Z6142 u104 104),Z2156,Z2156⟩,⟨Z3196,Z7129,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z449 65),(R Z4506 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,Z5345,Z1375,Z1375⟩,⟨Z2360,Z6478,Z2360,Z2360⟩,⟨Z3357,(R (R Z7401 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z696,(R Z4774 u100 100),Z696,Z696⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5580 u26 26) u90 90),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2621 113),(R Z6761 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3641,Z7640,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4000,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R (R (R Z4976 u26 26) u76 76) u90 90),Z926,Z926⟩,⟨(R u38 Z2033 38),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2955 113),Z6971,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z287,(R (R Z4316 u26 26) u90 90),Z287,Z287⟩,⟨Z1108,(R (R Z5229 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2180,Z6222,Z2180,Z2180⟩,⟨(R u118 Z3223 118),(R (R Z7188 u24 24) u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4638,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1412 32),Z5412,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2390,Z6579,Z2390,Z2390⟩,⟨Z3451,(R (R Z7500 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z716,(R (R Z4822 u26 26) u90 90),Z716,Z716⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5764 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2670,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2670,Z2670⟩,⟨Z3706,(R Z7672 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4052 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z967,(R (R Z5052 u76 76) u124 124),Z967,Z967⟩,⟨Z2049,Z6035,Z2049,Z2049⟩,⟨(R u63 Z3025 63),Z7010,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4404 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1168,(R Z5276 u100 100),Z1168,Z1168⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6358 u24 24) u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3257 127),(R Z7241 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,Z4696,Z579,Z579⟩,⟨Z1481,(R (R Z5514 u26 26) u90 90),Z1481,Z1481⟩,⟨(R Z2476 u44 44),Z6691,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3517,(R (R Z7521 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4879,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1822,(R (R Z5786 u100 100) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2739 113),(R Z6826 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3762,Z7722,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z160,Z4138,Z160,Z160⟩,⟨Z1011,(R (R Z5107 u26 26) u90 90),Z1011,Z1011⟩,⟨Z2125,Z6079,Z2125,Z2125⟩,⟨(R u63 Z3127 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4454,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1277,(R Z5312 u124 124),Z1277,Z1277⟩,⟨Z2343,Z6406,Z2343,Z2343⟩,⟨(R u127 Z3292 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4741 u76 76) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u26 26),(R (R (R Z5547 u26 26) u90 90) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2535 113),(R Z6738 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3589,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z762 15),(R Z4899 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),Z5832,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2820 63),(R (R Z6856 u68 68) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3832,(R Z7769 u104 104),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u26 26),(R Z4944 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2002,Z5895,Z2002,Z2002⟩,⟨(R u118 Z2896 118),(R (R Z6932 u24 24) u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z247,(R Z4274 u100 100),Z247,Z247⟩,⟨Z1071,(R Z5198 u100 100),Z1071,Z1071⟩,⟨(R u108 Z2166 108),Z6159,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3203 u54 54),Z7146,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z460,(R Z4568 u100 100),Z460,Z460⟩,⟨Z1387,(R Z5353 u100 100),Z1387,Z1387⟩,⟨Z2364,Z6519,Z2364,Z2364⟩,⟨Z3395,(R (R Z7408 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z704,Z4780,Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5584 u26 26) u90 90) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6767 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3661,(R Z7645 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R Z5013 u76 76) u100 100),Z940,Z940⟩,⟨Z2037,(R Z5994 u68 68),Z2037,Z2037⟩,⟨Z2965,Z6978,Z2965,Z2965⟩⟩,⟨⟨(R Z296 u102 102),Z4348,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u118 Z1112 118),(R (R (R Z5233 u26 26) u90 90) u124 124),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2212 u44 44),Z6298,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3235 63),(R (R Z7204 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4652,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R Z5419 u26 26) u90 90),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R Z2399 u102 102),Z6598,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3458,(R (R Z7504 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z720,Z4843,Z720,Z720⟩,⟨Z1783,(R Z5768 u100 100),Z1783,Z1783⟩,⟨(R (R Z2695 u114 114) u124 124),(R (R (R Z6797 u24 24) u68 68) u88 88),(R (R Z2695 u114 114) u124 124),(R (R Z2695 u114 114) u124 124)⟩,⟨Z3721,Z7689,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z973,Z5067,Z973,Z973⟩,⟨Z2096,Z6050,Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z7018 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4412 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),Z5294,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R Z6370 u24 24) u88 88),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,⟨(R u127 Z3263 127),Z7268,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4708,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1496,(R (R Z5520 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u108 Z2492 108),(R Z6715 u68 68),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3531,(R (R Z7525 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z745 79),Z4884,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1830,Z5819,Z1830,Z1830⟩,⟨(R u118 Z2781 118),(R Z6835 u68 68),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3771,(R Z7734 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z165,Z4160,Z165,Z165⟩,⟨(R Z1020 u68 68),(R (R (R Z5113 u26 26) u90 90) u124 124),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2134,Z6091,Z2134,Z2134⟩,⟨(R u127 Z3151 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4468,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R Z5325 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,Z6418,Z2348,Z2348⟩,⟨Z3317,(R (R Z7317 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4746 u76 76),Z671,Z671⟩,⟨Z1546,(R (R Z5562 u26 26) u90 90),Z1546,Z1546⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z6742 u68 68),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3613,(R (R Z7556 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4905 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1923,Z5839,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R Z6870 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3849,(R Z7797 u104 104),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,(R Z4948 u76 76),Z902,Z902⟩,⟨Z2022,Z5915,Z2022,Z2022⟩,⟨(R u49 Z2921 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4288,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1076,(R (R Z5208 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2171,Z6194,Z2171,Z2171⟩,⟨(R u118 Z3212 118),(R Z7157 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4576 u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1392,(R Z5377 u100 100),Z1392,Z1392⟩,⟨Z2375,Z6539,Z2375,Z2375⟩,⟨Z3413,Z7464,Z3413,Z3413⟩⟩,⟨⟨Z708,(R Z4789 u100 100),Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5648 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3682,Z7651,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z950,(R (R (R Z5019 u76 76) u100 100) u124 124),Z950,Z950⟩,⟨(R u38 Z2041 38),(R Z6014 u68 68),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2997,Z6988,Z2997,Z2997⟩⟩,⟨⟨Z300,(R (R (R Z4381 u26 26) u90 90) u100 100),Z300,Z300⟩,⟨(R u118 Z1122 118),(R Z5248 u100 100),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u108 Z2219 108),Z6314,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4664,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R (R (R Z5429 u26 26) u90 90) u124 124),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6626,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,(R (R Z7509 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z726 15),(R Z4862 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,(R (R Z5772 u100 100) u124 124),Z1808,Z1808⟩,⟨Z2700,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2700,Z2700⟩,⟨Z3735,Z7696,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4100 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,Z5072,Z980,Z980⟩,⟨Z2109,Z6062,Z2109,Z2109⟩,⟨Z3073,Z7031,Z3073,Z3073⟩⟩,⟨⟨Z349,(R (R (R Z4416 u26 26) u90 90) u124 124),Z349,Z349⟩,⟨Z1235,Z5298,Z1235,Z1235⟩,⟨Z2318,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2318,Z2318⟩,⟨(R u63 Z3267 63),Z7279,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4722 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 Z1502 32),(R (R Z5527 u26 26) u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2515 49),(R (R Z6724 u68 68) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3553,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z750 79),Z4888,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R (R Z6841 u68 68) u104 104),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,⟨Z3794,Z7742,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4174,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1025,(R Z5150 u100 100),Z1025,Z1025⟩,⟨Z2142,Z6118,Z2142,Z2142⟩,⟨(R u127 Z3162 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4486,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1343,(R (R Z5333 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2352,Z6438,Z2352,Z2352⟩,⟨Z3323,(R Z7336 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z682,(R Z4758 u100 100),Z682,Z682⟩,⟨(R Z1550 u96 96),(R (R Z5568 u26 26) u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2549 49),(R Z6748 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3617,(R Z7571 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z788 79),(R Z4924 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1929 38),(R Z5850 u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2849 127),Z6891,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3861,Z7807,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R Z7827 u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4934 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1939 38),Z5857,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2880 u54 54),Z6913,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z226 65),Z4192,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1051,Z5165,Z1051,Z1051⟩,⟨Z2153,Z6134,Z2153,Z2153⟩,⟨Z3175,Z7117,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),Z4498,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1366 u31 31),(R (R Z5339 u26 26) u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2357 38),(R Z6466 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3335,(R (R Z7398 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z691,Z4764,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5575 u26 26) u90 90) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6756 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3633,Z7634,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R (R Z4972 u26 26) u76 76) u90 90),Z917,Z917⟩,⟨Z2029,(R Z5955 u68 68),Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z281,Z4302,Z281,Z281⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R (R Z5225 u26 26) u90 90) u100 100),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u108 Z2176 108),Z6211,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u118 Z3220 118),(R Z7181 u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4628,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 Z1401 32),(R Z5395 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2384,Z6559,Z2384,Z2384⟩,⟨Z3434,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z713,(R (R (R Z4816 u26 26) u90 90) u100 100),Z713,Z713⟩,⟨Z1736,(R Z5761 u100 100),Z1736,Z1736⟩,⟨Z2665,(R Z6789 u68 68),Z2665,Z2665⟩,⟨Z3701,(R Z7667 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4044 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z964,(R (R Z5040 u76 76) u124 124),Z964,Z964⟩,⟨(R u38 Z2046 38),Z6030,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z3017 u90 90) u114 114) u124 124),Z6997,(R (R (R Z3017 u90 90) u114 114) u124 124),(R (R (R Z3017 u90 90) u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4396 u26 26) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5273 u100 100),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2241,Z6346,Z2241,Z2241⟩,⟨(R u127 Z3253 127),Z7227,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4680,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1470 u31 31),(R Z5470 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6663,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3496,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),(R Z4867 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R Z5778 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6820 u68 68),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3759,(R Z7714 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z152,Z4132,Z152,Z152⟩,⟨Z998,(R (R Z5102 u26 26) u90 90),Z998,Z998⟩,⟨Z2116,Z6071,Z2116,Z2116⟩,⟨(R Z3096 u44 44),Z7049,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z377 u24 24),Z4440,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1260 u26 26),Z5307,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2331,(R (R Z6398 u24 24) u88 88),Z2331,Z2331⟩,⟨(R u63 Z3272 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4735 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1515 32),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2532 113),(R Z6733 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,(R (R Z7545 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z759 15),Z4893,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,Z5828,Z1897,Z1897⟩,⟨Z2806,(R (R Z6849 u68 68) u104 104),Z2806,Z2806⟩,⟨Z3829,(R Z7753 u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,Z7850,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,(R Z5875 u68 68),Z1978,Z1978⟩,⟨(R Z2884 u24 24),Z6920,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4258 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1058,Z5186,Z1058,Z1058⟩,⟨(R u108 Z2163 108),Z6147,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3198 u54 54),(R Z7130 u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z452 65),Z4512,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,Z5346,Z1376,Z1376⟩,⟨Z2361,Z6482,Z2361,Z2361⟩,⟨Z3359,(R (R Z7402 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z697,Z4776,Z697,Z697⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R Z5581 u26 26) u90 90),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2622 113),(R Z6763 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3642,Z7642,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R (R (R (R Z4977 u26 26) u76 76) u90 90) u124 124),Z927,Z927⟩,⟨(R u38 Z2034 38),(R Z5978 u68 68),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2956 113),Z6972,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z290,Z4320,Z290,Z290⟩,⟨(R u118 Z1109 118),(R (R Z5230 u26 26) u90 90),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2181,Z6223,Z2181,Z2181⟩,⟨Z3226,(R Z7195 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R Z510 u90 90),Z4640,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1413 32),(R Z5413 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2393,Z6586,Z2393,Z2393⟩,⟨Z3452,(R (R Z7501 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z717,(R (R Z4823 u26 26) u90 90),Z717,Z717⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5765 u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2671,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2671,Z2671⟩,⟨Z3716,Z7674,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4058 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z969,(R (R Z5059 u26 26) u90 90),Z969,Z969⟩,⟨Z2050,Z6042,Z2050,Z2050⟩,⟨(R u63 Z3037 63),Z7012,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4406 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1171,Z5288,Z1171,Z1171⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R Z6359 u24 24) u88 88),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u127 Z3259 127),Z7244,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z586,Z4698,Z586,Z586⟩,⟨Z1482,(R (R Z5516 u26 26) u90 90),Z1482,Z1482⟩,⟨(R Z2477 u44 44),Z6698,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3521,(R (R Z7522 u24 24) u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z742 79),(R Z4881 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1824,(R Z5787 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2743 113),(R Z6829 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3763,Z7727,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z161,Z4140,Z161,Z161⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5108 u26 26) u90 90),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2128,Z6086,Z2128,Z2128⟩,⟨(R u63 Z3128 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4456,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1280,(R (R Z5313 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2344,Z6410,Z2344,Z2344⟩,⟨(R u127 Z3293 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4743 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1534,(R (R (R Z5548 u26 26) u90 90) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2536 113),(R Z6739 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3591,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z763 15),Z4900,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),Z5834,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6862 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3842,Z7770,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R Z4945 u76 76),Z887,Z887⟩,⟨Z2015,Z5903,Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6946 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z255,Z4282,Z255,Z255⟩,⟨Z1072,Z5203,Z1072,Z1072⟩,⟨Z2168,Z6166,Z2168,Z2168⟩,⟨(R u118 Z3208 118),Z7151,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z463,(R Z4570 u100 100),Z463,Z463⟩,⟨Z1388,(R Z5374 u100 100),Z1388,Z1388⟩,⟨(R u38 Z2365 38),Z6530,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3397,(R (R Z7410 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z705,Z4781,Z705,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5586 u26 26) u90 90) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6768 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3665,Z7646,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4022,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R Z5014 u76 76) u100 100),Z941,Z941⟩,⟨Z2038,(R Z5995 u68 68),Z2038,Z2038⟩,⟨Z2977,Z6979,Z2977,Z2977⟩⟩,⟨⟨(R Z297 u102 102),Z4360,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1119,(R (R Z5234 u26 26) u90 90),Z1119,Z1119⟩,⟨(R Z2214 u44 44),Z6307,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z7205 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4656,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R Z5421 u26 26) u90 90) u100 100),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R Z2400 u102 102),Z6607,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3460,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z721,Z4845,Z721,Z721⟩,⟨Z1785,(R Z5769 u100 100),Z1785,Z1785⟩,⟨(R (R Z2696 u100 100) u114 114),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3722,(R Z7690 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4084 u76 76) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z974,Z5069,Z974,Z974⟩,⟨Z2104,Z6054,Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z7019 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4413 u26 26) u90 90) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),Z5295,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2295,(R (R Z6371 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3264,(R Z7272 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z618,Z4710,Z618,Z618⟩,⟨Z1497,(R (R (R Z5522 u26 26) u90 90) u100 100),Z1497,Z1497⟩,⟨(R u108 Z2493 108),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3536,(R (R Z7527 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z747 79),Z4885,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1831,Z5820,Z1831,Z1831⟩,⟨(R u118 Z2783 118),(R Z6836 u68 68),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3773,Z7738,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z194,Z4164,Z194,Z194⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5114 u26 26) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2135,Z6098,Z2135,Z2135⟩,⟨(R u127 Z3152 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4476 u100 100),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1286 u90 90),(R (R Z5328 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2349,(R Z6422 u104 104),Z2349,Z2349⟩,⟨Z3318,(R (R Z7319 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z676,(R Z4747 u76 76),Z676,Z676⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5563 u26 26) u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),(R Z6744 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3614,(R (R Z7561 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4911 u76 76) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1925 38),Z5843,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2841 127),(R Z6880 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3854,(R Z7799 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3976 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z912 u90 90) u114 114),(R (R Z4950 u76 76) u124 124),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R Z2024 u104 104),Z5931,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z263 38),Z4290,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1081,(R Z5212 u100 100),Z1081,Z1081⟩,⟨Z2172,Z6195,Z2172,Z2172⟩,⟨(R u118 Z3214 118),Z7159,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4580 u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1393,(R Z5378 u100 100),Z1393,Z1393⟩,⟨Z2377,Z6546,Z2377,Z2377⟩,⟨Z3417,(R Z7470 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z709,Z4795,Z709,Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5665 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z6780 u68 68),Z2645,Z2645⟩,⟨Z3683,(R Z7653 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z951,(R Z5029 u76 76),Z951,Z951⟩,⟨(R u38 Z2042 38),(R Z6015 u68 68),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z3012 u114 114) u124 124),Z6989,(R (R Z3012 u114 114) u124 124),(R (R Z3012 u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4382 u26 26) u90 90) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1123 u88 88),(R Z5269 u100 100),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2223 108),Z6318,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3248 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4668 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z5436,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6630 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,(R (R Z7511 u24 24) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),(R Z4863 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1809,(R Z5774 u100 100),Z1809,Z1809⟩,⟨(R u49 Z2717 49),(R Z6814 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3739,(R Z7698 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4104 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z984,(R (R Z5074 u26 26) u90 90),Z984,Z984⟩,⟨Z2110,Z6063,Z2110,Z2110⟩,⟨Z3082,Z7033,Z3082,Z3082⟩⟩,⟨⟨Z353,(R (R Z4418 u26 26) u90 90),Z353,Z353⟩,⟨Z1247,Z5300,Z1247,Z1247⟩,⟨Z2319,(R (R Z6379 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7280,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4724 u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 Z1503 32),(R (R Z5528 u26 26) u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2518 49),(R Z6727 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3557,(R (R Z7538 u24 24) u88 88),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z751 79),Z4889,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),Z5824,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R Z2801 u114 114) 118),(R Z6842 u68 68),(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩,⟨Z3799,Z7744,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4178,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1031,(R Z5151 u100 100),Z1031,Z1031⟩,⟨Z2143,Z6122,Z2143,Z2143⟩,⟨(R u127 Z3163 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4490,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,(R (R Z5335 u26 26) u90 90),Z1350,Z1350⟩,⟨(R u38 Z2353 38),Z6446,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3324,Z7340,Z3324,Z3324⟩⟩,⟨⟨Z683,Z4760,Z683,Z683⟩,⟨(R Z1551 u90 90),(R (R Z5569 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2550 49),(R Z6749 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3618,(R Z7590 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4927 u76 76) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1931 38),Z5853,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2850 127),(R Z6894 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3863,Z7814,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z7837,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4935 u76 76) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1942 38),Z5859,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6914,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4213 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1052,Z5167,Z1052,Z1052⟩,⟨Z2154,Z6138,Z2154,Z2154⟩,⟨Z3177,(R Z7121 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),Z4500,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z5342 u100 100),Z1369,Z1369⟩,⟨Z2358,(R Z6467 u104 104),Z2358,Z2358⟩,⟨Z3351,(R (R Z7399 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z694,Z4768,Z694,Z694⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R Z5577 u26 26) u90 90),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u49 Z2607 49),(R (R Z6757 u68 68) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3637,Z7635,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3994 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R (R (R Z4974 u26 26) u76 76) u90 90),Z922,Z922⟩,⟨(R u38 Z2031 38),(R Z5962 u68 68),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u113 Z2952 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z284,(R Z4306 u124 124),Z284,Z284⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5227 u26 26) u90 90),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u108 Z2177 108),Z6218,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u118 Z3221 118),Z7184,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R Z507 u76 76),Z4634,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1404,(R Z5406 u124 124),Z1404,Z1404⟩,⟨Z2386,Z6566,Z2386,Z2386⟩,⟨Z3437,(R (R Z7497 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨Z714,(R (R Z4818 u26 26) u90 90),Z714,Z714⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5762 u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2666,(R Z6790 u68 68),Z2666,Z2666⟩,⟨Z3703,(R Z7669 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z965,(R Z5042 u76 76),Z965,Z965⟩,⟨Z2047,Z6031,Z2047,Z2047⟩,⟨Z3018,Z7000,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4400 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5274 u100 100),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 Z2269 108),(R (R Z6350 u24 24) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3254 127),(R Z7231 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z567,Z4684,Z567,Z567⟩,⟨(R Z1471 u31 31),(R (R Z5509 u26 26) u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6670,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3498,(R (R Z7518 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),Z4876,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1819,(R Z5779 u100 100),Z1819,Z1819⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6822 u68 68) u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3760,(R Z7715 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4134 u26 26) u90 90),Z158,Z158⟩,⟨Z1000,(R (R Z5103 u26 26) u90 90),Z1000,Z1000⟩,⟨Z2119,(R Z6074 u104 104),Z2119,Z2119⟩,⟨(R Z3097 u44 44),Z7050,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z378 u24 24),Z4444,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1273,Z5309,Z1273,Z1273⟩,⟨Z2338,(R (R Z6399 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7309 u24 24) u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1516 32),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2533 113),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3578,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z760 15),Z4894,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z5830 u124 124),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6852 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3830,Z7755,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4939 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1983,Z5879,Z1983,Z1983⟩,⟨(R (R Z2885 u24 24) u54 54),Z6921,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z238 65),Z4262,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1064,(R Z5190 u124 124),Z1064,Z1064⟩,⟨(R u108 Z2164 108),Z6154,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3200,Z7133,Z3200,Z3200⟩⟩,⟨⟨Z455,(R Z4560 u100 100),Z455,Z455⟩,⟨Z1377,Z5348,Z1377,Z1377⟩,⟨(R u38 Z2362 38),Z6495,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3392,(R (R Z7403 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z702,Z4777,Z702,Z702⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R (R Z5582 u26 26) u90 90) u124 124),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2623 113),(R Z6764 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3649,Z7643,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R Z4987 u76 76),Z934,Z934⟩,⟨Z2035,(R Z5982 u68 68),Z2035,Z2035⟩,⟨(R u113 Z2958 113),Z6974,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z294,Z4340,Z294,Z294⟩,⟨Z1110,(R (R Z5231 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2187,(R (R Z6238 u24 24) u88 88),Z2187,Z2187⟩,⟨(R u63 Z3232 63),(R (R Z7202 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4644 u124 124),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1414,Z5414,Z1414,Z1414⟩,⟨(R Z2396 u102 102),Z6590,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3454,(R (R Z7502 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z718,(R (R (R Z4824 u26 26) u90 90) u124 124),Z718,Z718⟩,⟨Z1765,(R (R Z5766 u100 100) u124 124),Z1765,Z1765⟩,⟨Z2680,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2680,Z2680⟩,⟨Z3718,Z7677,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4066 u26 26) u76 76) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,(R Z5063 u100 100),Z970,Z970⟩,⟨Z2083,(R (R Z6046 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u127 Z3056 127),Z7015,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4408 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1174,Z5289,Z1174,Z1174⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R Z6362 u24 24) u88 88),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨(R u127 Z3260 127),Z7245,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4700,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1494,(R (R Z5518 u26 26) u90 90),Z1494,Z1494⟩,⟨Z2478,(R Z6713 u68 68),Z2478,Z2478⟩,⟨Z3527,(R (R Z7523 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z743 79),Z4882,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1825,Z5817,Z1825,Z1825⟩,⟨(R u113 Z2744 113),(R Z6830 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3764,Z7729,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z162,Z4142,Z162,Z162⟩,⟨(R Z1018 u88 88),(R (R Z5111 u26 26) u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2131,Z6087,Z2131,Z2131⟩,⟨(R u63 Z3137 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4458,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R Z1282 u90 90),(R Z5317 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,Z6411,Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R (R Z7314 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4744 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1535,(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),Z1535,Z1535⟩,⟨(R u113 Z2537 113),(R Z6740 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3593,(R (R Z7553 u24 24) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4901 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1920 u102 102),(R Z5835 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R (R Z6865 u68 68) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3847,(R Z7778 u104 104),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),(R Z4946 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2016,Z5907,Z2016,Z2016⟩,⟨Z2912,(R (R Z6947 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u38 Z256 38),Z4284,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1074,Z5204,Z1074,Z1074⟩,⟨Z2169,(R (R Z6178 u24 24) u88 88),Z2169,Z2169⟩,⟨Z3209,(R Z7154 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z470,(R Z4572 u100 100),Z470,Z470⟩,⟨Z1389,(R Z5375 u100 100),Z1389,Z1389⟩,⟨(R u38 Z2366 38),Z6535,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3399,(R Z7427 u104 104),Z3399,Z3399⟩⟩,⟨⟨Z706,Z4783,Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5591,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6772 u68 68) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3672,Z7648,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z948,(R (R Z5015 u76 76) u100 100),Z948,Z948⟩,⟨Z2039,(R Z5998 u68 68),Z2039,Z2039⟩,⟨(R Z2989 u26 26),Z6982,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z298 u102 102),Z4368,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u118 Z1120 118),(R Z5237 u100 100),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u108 Z2217 108),Z6310,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3241 63),(R (R Z7206 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4658,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5424 u26 26) u90 90),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨Z2401,Z6615,Z2401,Z2401⟩,⟨Z3464,(R (R Z7506 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z722,(R Z4860 u100 100),Z722,Z722⟩,⟨Z1788,(R Z5770 u100 100),Z1788,Z1788⟩,⟨(R (R (R Z2697 u100 100) u114 114) u124 124),(R (R (R Z6802 u24 24) u68 68) u88 88),(R (R (R Z2697 u100 100) u114 114) u124 124),(R (R (R Z2697 u100 100) u114 114) u124 124)⟩,⟨Z3724,Z7693,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4092 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z978,Z5070,Z978,Z978⟩,⟨Z2107,Z6058,Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R Z7021 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4414 u26 26) u90 90) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R Z5296 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2300,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2300,Z2300⟩,⟨(R u63 Z3265 63),(R Z7275 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4714 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R (R Z5524 u26 26) u90 90),Z1499,Z1499⟩,⟨(R Z2504 u104 104),(R Z6719 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3538,(R (R Z7528 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z748 79),Z4886,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,(R Z5821 u124 124),Z1834,Z1834⟩,⟨(R u118 Z2788 118),(R Z6838 u68 68),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3774,Z7740,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4168,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5128 u100 100),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2136,Z6110,Z2136,Z2136⟩,⟨(R u127 Z3153 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,Z4482,Z406,Z406⟩,⟨Z1287,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1287,Z1287⟩,⟨(R u38 Z2350 38),Z6426,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3319,Z7332,Z3319,Z3319⟩⟩,⟨⟨Z677,(R Z4748 u76 76),Z677,Z677⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5564 u26 26) u90 90) u124 124),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R Z6745 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3615,(R (R Z7563 u24 24) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4921 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1926 38),(R Z5845 u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2846 127),Z6884,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3858,(R Z7802 u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u114 114),(R Z4951 u76 76),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z2025 u104 104),Z5943,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4294,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1082,Z5218,Z1082,Z1082⟩,⟨(R u108 Z2173 108),Z6198,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3215,(R (R Z7174 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4584 u100 100) u124 124),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1394,(R (R Z5380 u100 100) u124 124),Z1394,Z1394⟩,⟨Z2378,Z6547,Z2378,Z2378⟩,⟨Z3418,(R (R Z7489 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z710,Z4796,Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5666 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R Z6781 u68 68),Z2647,Z2647⟩,⟨Z3684,Z7657,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4035,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,(R Z5031 u76 76),Z952,Z952⟩,⟨(R u38 Z2043 38),(R Z6018 u68 68),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u124 124),Z6991,(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z3013 u90 90) u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4384 u26 26) u90 90) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1129,(R Z5270 u100 100),Z1129,Z1129⟩,⟨(R u108 Z2224 108),(R Z6322 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3249 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4672,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1456,Z5447,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6638 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3489,(R (R Z7512 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),(R Z4864 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),(R Z5775 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6817 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3741,(R Z7705 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4116 u76 76) u124 124),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z985,(R Z5078 u100 100),Z985,Z985⟩,⟨Z2112,Z6066,Z2112,Z2112⟩,⟨Z3086,Z7035,Z3086,Z3086⟩⟩,⟨⟨Z366,(R (R Z4420 u26 26) u90 90),Z366,Z366⟩,⟨Z1248,Z5303,Z1248,Z1248⟩,⟨Z2326,(R (R Z6386 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u63 Z3269 63),Z7287,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4732 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1504 32),(R (R Z5529 u26 26) u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2524 49),(R Z6728 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3560,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z754 79),Z4890,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1874 38),Z5825,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),(R Z6844 u68 68),(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,⟨Z3823,Z7747,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4180,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1032,(R Z5153 u100 100),Z1032,Z1032⟩,⟨Z2144,Z6127,Z2144,Z2144⟩,⟨(R u127 Z3164 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4492,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R (R Z5336 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2354,Z6450,Z2354,Z2354⟩,⟨Z3325,Z7350,Z3325,Z3325⟩⟩,⟨⟨Z688,Z4761,Z688,Z688⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z5570 u26 26) u90 90) u124 124),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3619,(R Z7614 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4929 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1933 38),Z5854,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),Z6898,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3864,Z7816,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,Z7839,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4936 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5863,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6916,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4215 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1053,Z5169,Z1053,Z1053⟩,⟨Z2155,Z6139,Z2155,Z2155⟩,⟨Z3190,Z7127,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z441 65),Z4502,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,Z5344,Z1371,Z1371⟩,⟨(R u38 Z2359 38),Z6470,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3352,(R (R Z7400 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z695,(R (R Z4770 u26 26) u90 90),Z695,Z695⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R (R Z5579 u26 26) u90 90) u124 124),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u49 Z2610 49),(R Z6760 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,(R Z7636 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3996 u26 26) u90 90),Z35,Z35⟩,⟨Z925,(R (R (R Z4975 u26 26) u76 76) u90 90),Z925,Z925⟩,⟨(R u38 Z2032 38),(R Z5970 u68 68),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2953 113),Z6960,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z285,(R (R Z4314 u26 26) u90 90),Z285,Z285⟩,⟨Z1107,(R (R Z5228 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u108 Z2178 108),Z6219,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3222,Z7185,Z3222,Z3222⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4636,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1411 32),(R Z5410 u124 124),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2387,Z6570,Z2387,Z2387⟩,⟨Z3439,(R (R Z7498 u24 24) u88 88),Z3439,Z3439⟩⟩,⟨⟨Z715,(R (R Z4819 u26 26) u90 90),Z715,Z715⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5763 u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2667,(R Z6792 u68 68),Z2667,Z2667⟩,⟨Z3704,(R Z7670 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z88,(R Z4050 u76 76),Z88,Z88⟩,⟨Z966,(R Z5048 u76 76),Z966,Z966⟩,⟨Z2048,Z6034,Z2048,Z2048⟩,⟨(R u63 Z3024 63),Z7008,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4402 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1167,(R (R Z5275 u100 100) u124 124),Z1167,Z1167⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R Z6354 u24 24) u88 88),(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨(R u127 Z3256 127),Z7235,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z576,Z4692,Z576,Z576⟩,⟨Z1478,(R (R (R Z5511 u26 26) u90 90) u100 100),Z1478,Z1478⟩,⟨(R Z2475 u44 44),Z6690,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3506,(R (R Z7519 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z737 15),Z4877,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1821,(R Z5783 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2738 113),(R Z6825 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3761,Z7719,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4136 u26 26) u90 90),Z159,Z159⟩,⟨Z1005,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1005,Z1005⟩,⟨Z2121,Z6078,Z2121,Z2121⟩,⟨Z3124,(R (R Z7054 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z379 u24 24),Z4452,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1274,Z5311,Z1274,Z1274⟩,⟨Z2342,Z6402,Z2342,Z2342⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7310 u24 24) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4738 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,(R (R (R Z5546 u26 26) u90 90) u100 100),Z1520,Z1520⟩,⟨(R u113 Z2534 113),(R Z6737 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3579,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4898,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1912,Z5831,Z1912,Z1912⟩,⟨(R u63 Z2815 63),(R Z6853 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3831,Z7765,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4942 u76 76) u100 100),Z864,Z864⟩,⟨Z2001,Z5883,Z2001,Z2001⟩,⟨(R u118 Z2886 118),Z6929,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4266,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1070,(R (R Z5194 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u108 Z2165 108),Z6155,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3201 u54 54),Z7134,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z459,(R Z4562 u100 100),Z459,Z459⟩,⟨Z1382,(R Z5350 u124 124),Z1382,Z1382⟩,⟨(R u38 Z2363 38),Z6498,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3393,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z703,Z4779,Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5583 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3651,Z7644,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z4989 u76 76) u124 124),Z935,Z935⟩,⟨Z2036,(R Z5991 u68 68),Z2036,Z2036⟩,⟨Z2961,(R Z6975 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R Z295 u102 102),Z4344,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u118 Z1111 118),(R (R Z5232 u26 26) u90 90),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2189,(R (R Z6294 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u63 Z3234 63),(R (R Z7203 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z512,Z4648,Z512,Z512⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5417 u124 124),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2398 u102 102),Z6591,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3456,(R (R Z7503 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z719,(R (R Z4825 u26 26) u90 90),Z719,Z719⟩,⟨Z1770,(R Z5767 u100 100),Z1770,Z1770⟩,⟨(R (R (R Z2694 u100 100) u114 114) u124 124),(R (R (R Z6796 u24 24) u68 68) u88 88),(R (R (R Z2694 u100 100) u114 114) u124 124),(R (R (R Z2694 u100 100) u114 114) u124 124)⟩,⟨Z3719,Z7688,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4068 u26 26) u76 76) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z972,Z5066,Z972,Z972⟩,⟨Z2084,(R (R Z6047 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R Z7016 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4410 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),Z5293,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R Z6363 u24 24) u88 88),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,⟨(R u127 Z3261 127),(R Z7265 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4704 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1495,(R (R (R Z5519 u26 26) u90 90) u124 124),Z1495,Z1495⟩,⟨(R Z2479 u44 44),(R Z6714 u68 68),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3528,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z744 79),Z4883,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,Z5818,Z1828,Z1828⟩,⟨(R u113 Z2745 113),(R (R Z6832 u68 68) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3765,Z7731,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z164,(R Z4152 u100 100),Z164,Z164⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5112 u26 26) u90 90),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2133,Z6090,Z2133,Z2133⟩,⟨(R u63 Z3140 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4464 u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1283 u90 90),Z5323,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,Z6414,Z2347,Z2347⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7316 u24 24) u88 88),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4745 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R (R (R Z5550 u26 26) u90 90) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2538 113),(R (R Z6741 u68 68) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3602,(R (R Z7554 u24 24) u88 88),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z765 15),(R Z4904 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1922 u102 102),Z5836,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),(R (R Z6866 u68 68) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3848,(R Z7779 u104 104),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z889 u26 26),(R Z4947 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2019,Z5911,Z2019,Z2019⟩,⟨(R u49 Z2920 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z261,Z4286,Z261,Z261⟩,⟨Z1075,Z5205,Z1075,Z1075⟩,⟨Z2170,(R (R Z6179 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u118 Z3211 118),(R Z7155 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z472,(R Z4574 u100 100),Z472,Z472⟩,⟨Z1390,(R Z5376 u100 100),Z1390,Z1390⟩,⟨(R u38 Z2368 38),Z6538,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3412,(R Z7446 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z707,(R (R Z4785 u26 26) u90 90),Z707,Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5615 u100 100) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6776 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3680,Z7649,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z949,(R (R Z5018 u76 76) u100 100),Z949,Z949⟩,⟨Z2040,(R Z6007 u68 68),Z2040,Z2040⟩,⟨(R Z2990 u26 26),(R Z6985 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4374 u26 26) u90 90),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u118 Z1121 118),(R Z5245 u124 124),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u108 Z2218 108),Z6311,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3242 63),(R (R Z7207 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4660,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R Z5427 u26 26) u90 90),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6619,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,(R (R Z7508 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z723,(R Z4861 u100 100),Z723,Z723⟩,⟨Z1789,(R Z5771 u100 100),Z1789,Z1789⟩,⟨(R (R (R Z2699 u100 100) u114 114) u124 124),(R (R (R Z6803 u24 24) u68 68) u88 88),(R (R (R Z2699 u100 100) u114 114) u124 124),(R (R (R Z2699 u100 100) u114 114) u124 124)⟩,⟨Z3733,Z7694,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4098 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,(R Z5071 u124 124),Z979,Z979⟩,⟨Z2108,Z6059,Z2108,Z2108⟩,⟨(R Z3068 u124 124),Z7023,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4415 u26 26) u90 90) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1181,Z5297,Z1181,Z1181⟩,⟨Z2315,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2315,Z2315⟩,⟨(R u63 Z3266 63),(R Z7277 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4718,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R (R Z5525 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u49 Z2511 49),(R Z6720 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3542,(R (R Z7530 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z749 79),(R Z4887 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1837,Z5822,Z1837,Z1837⟩,⟨(R u118 Z2794 118),(R Z6839 u68 68),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3793,(R Z7741 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4172,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1023,(R Z5149 u100 100),Z1023,Z1023⟩,⟨Z2141,(R (R Z6114 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u127 Z3154 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4484,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,(R (R Z5332 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2351,Z6434,Z2351,Z2351⟩,⟨Z3320,Z7333,Z3320,Z3320⟩⟩,⟨⟨Z678,Z4751,Z678,Z678⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5567 u26 26) u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2545 49),(R Z6747 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3616,(R (R Z7565 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1928 38),Z5847,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2847 127),(R (R Z6887 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3860,Z7804,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3980,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R (R Z4966 u26 26) u76 76) u90 90),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z2027 u104 104),Z5951,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z275,Z4296,Z275,Z275⟩,⟨Z1084,(R (R Z5222 u26 26) u90 90),Z1084,Z1084⟩,⟨(R u108 Z2174 108),Z6202,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u118 Z3217 118),Z7176,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z492,(R Z4588 u100 100),Z492,Z492⟩,⟨(R u32 Z1399 32),(R Z5381 u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2380,Z6555,Z2380,Z2380⟩,⟨Z3420,(R (R Z7490 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z711,(R (R Z4813 u26 26) u90 90),Z711,Z711⟩,⟨Z1712,Z5689,Z1712,Z1712⟩,⟨Z2658,(R Z6782 u68 68),Z2658,Z2658⟩,⟨Z3688,(R Z7660 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R Z5033 u76 76),Z961,Z961⟩,⟨(R u38 Z2044 38),(R Z6019 u68 68),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R (R Z3015 u90 90) u114 114) u124 124),(R Z6994 u104 104),(R (R (R Z3015 u90 90) u114 114) u124 124),(R (R (R Z3015 u90 90) u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4392 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1141,(R Z5271 u100 100),Z1141,Z1141⟩,⟨(R u108 Z2225 108),Z6326,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3250 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4676,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R Z5466 u100 100),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6650 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3493,(R (R Z7513 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z730 15),(R Z4865 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),(R Z5776 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6818 u68 68),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3756,Z7706,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z146,Z4126,Z146,Z146⟩,⟨Z986,Z5084,Z986,Z986⟩,⟨Z2113,Z6067,Z2113,Z2113⟩,⟨(R Z3092 u44 44),(R (R Z7039 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4424,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1254,Z5304,Z1254,Z1254⟩,⟨Z2329,(R (R Z6387 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u63 Z3270 63),Z7289,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4733 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R (R Z5530 u26 26) u90 90) u124 124),Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z6730 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3561,(R (R Z7540 u24 24) u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z757 79),Z4891,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1879 38),(R Z5826 u124 124),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),(R Z6845 u68 68),(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,⟨Z3826,(R Z7748 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4184 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1037,(R Z5154 u100 100),Z1037,Z1037⟩,⟨Z2145,Z6130,Z2145,Z2145⟩,⟨(R u127 Z3165 127),Z7108,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4494,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,(R (R Z5337 u26 26) u90 90),Z1356,Z1356⟩,⟨Z2355,Z6454,Z2355,Z2355⟩,⟨Z3327,(R Z7380 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z689,Z4762,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5571 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R Z6752 u68 68),Z2594,Z2594⟩,⟨Z3620,Z7619,Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4930 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1935 38),(R Z5855 u124 124),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2855,(R (R Z6903 u24 24) u88 88),Z2855,Z2855⟩,⟨Z3866,(R Z7819 u104 104),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27843 ok27843)
