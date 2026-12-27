import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s9564 : Store4 := (node (node (node (node (node (lf 57349) (lf 2072826) (lf 747687702123823140) (lf 57349)) (node (lf 8191210140627507527822) (lf 3219847) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9076653869361651925158) (lf 1135007172595253302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489179290) (lf 105561169854508) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1171595) (lf 8658067521) (lf 909817289648865316) (lf 1171595)) (node (lf 1351842) (lf 10939072536) (lf 1351842) (lf 1351842)) (node (lf 12416630964) (lf 12080775184) (lf 12416630964) (lf 12416630964)) (node (lf 1925283) (lf 864791192066850870) (lf 1925283) (lf 1925283))) (node (node (lf 1187983) (lf 3440927) (lf 91266713714726) (lf 1187983)) (node (lf 32438747504683) (lf 102265520603176) (lf 32438747504683) (lf 32438747504683)) (node (lf 68723839311917) (lf 864776894657396764) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846250187) (lf 14966128722) (lf 16846250187) (lf 16846250187))) (node (node (lf 12550643867) (lf 3195211) (lf 12550643867) (lf 12550643867)) (node (lf 16107700398) (lf 10939531308) (lf 16107700398) (lf 16107700398)) (node (lf 614467) (lf 5771722792) (lf 614467) (lf 614467)) (node (lf 137455464243378) (lf 91266444738568) (lf 137455464243378) (lf 137455464243378)))) (node (node (node (lf 1335435) (lf 2105591) (lf 6789167521225479897124) (lf 1335435)) (node (lf 6509830169) (lf 3359103) (lf 6509830169) (lf 6509830169)) (node (lf 1515577) (lf 1080966176089964602) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 16912449580) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 13624500363) (lf 17249050865) (lf 909817291930681380) (lf 13624500363)) (node (lf 1035923583015338118) (lf 102265520603160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 33539064422427) (lf 100059182333976) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258149) (lf 119860592590926) (lf 7047258149) (lf 7047258149))) (node (node (lf 3691192343) (lf 3359023) (lf 93465468174378) (lf 3691192343)) (node (lf 59926403964965) (lf 119857706909736) (lf 59926403964965) (lf 59926403964965)) (node (lf 516151) (lf 1134992876326191132) (lf 516151) (lf 516151)) (node (lf 13429734148749317144620) (lf 765702099425329160) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14698373275) (lf 3318163) (lf 14698373275) (lf 14698373275)) (node (lf 102816619602099) (lf 98967724777518) (lf 102816619602099) (lf 102816619602099)) (node (lf 128656686538890) (lf 1474600) (lf 128656686538890) (lf 128656686538890)) (node (lf 13872528070710259417144) (lf 101159096745992) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 4764803079) (lf 2056439) (lf 765702103586127908) (lf 4764803079)) (node (lf 12953329821) (lf 734172510832263184) (lf 12953329821) (lf 12953329821)) (node (lf 31339772715033) (lf 13825761358) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 8053850156) (lf 778327) (lf 778327))) (node (node (lf 1278090) (lf 3187075) (lf 765703203097755686) (lf 1278090)) (node (lf 31338833174537) (lf 864780749122306076) (lf 31338833174537) (lf 31338833174537)) (node (lf 1126004372998078618) (lf 6442811416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6912794663) (lf 14966030344) (lf 6912794663) (lf 6912794663))) (node (node (lf 100065692762246) (lf 3375425) (lf 97863783120946) (lf 100065692762246)) (node (lf 11142328850567594852366) (lf 138549404860456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1564855) (lf 138548935098396) (lf 1564855) (lf 1564855)) (node (lf 16175194319) (lf 909817289648668680) (lf 16175194319) (lf 16175194319))) (node (node (lf 86441664369572614215221262) (lf 3178857) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1499191) (lf 12080930912) (lf 1499191) (lf 1499191)) (node (lf 122059683872910) (lf 1135012667535654952) (lf 122059683872910) (lf 122059683872910)) (node (lf 16980599003) (lf 101162317971464) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 91269532598407) (lf 1958079) (lf 7453313358275015016484) (lf 91269532598407)) (node (lf 1400995) (lf 819744752043212816) (lf 1400995) (lf 1400995)) (node (lf 66524816023593) (lf 131952334995552) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 14631207002) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 9731956871) (lf 3326217) (lf 91266444918822) (lf 9731956871)) (node (lf 57728185999397) (lf 1134996726765027356) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738222026781) (lf 864791188308672536) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282160193960349040680) (lf 7248535612) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 6107144219) (lf 3547567) (lf 101162318364728) (lf 6107144219)) (node (lf 16174817455) (lf 105564055535660) (lf 16174817455) (lf 16174817455)) (node (lf 12953526433) (lf 102258474057768) (lf 12953526433) (lf 12953526433)) (node (lf 16040714415) (lf 765703198936973320) (lf 16040714415) (lf 16040714415))) (node (node (lf 1269911) (lf 3252619) (lf 1269911) (lf 1269911)) (node (lf 101717107957927) (lf 864791194952532022) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510206993) (lf 95663954444332) (lf 6510206993) (lf 6510206993)) (node (lf 68727329235005) (lf 6980075528) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 90117) (lf 2097405) (lf 747687704271306788) (lf 90117)) (node (lf 4362346525) (lf 3375485) (lf 4362346525) (lf 4362346525)) (node (lf 9076653869361651925142) (lf 864793393975787578) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 137453853434010) (lf 13825065004) (lf 137453853434010) (lf 137453853434010))) (node (node (lf 1269899) (lf 8658034785) (lf 90166933291044) (lf 1269899)) (node (lf 30239724216359) (lf 10939105304) (lf 30239724216359) (lf 30239724216359)) (node (lf 12886417590) (lf 105562780467216) (lf 12886417590) (lf 12886417590)) (node (lf 1990819) (lf 138550948364346) (lf 1990819) (lf 1990819))) (node (node (lf 1319057) (lf 3490079) (lf 828755793951522858) (lf 1319057)) (node (lf 837765199679471754) (lf 105564055535656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68723839311901) (lf 1134992876326158364) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 14966128732) (lf 16846250155) (lf 16846250155))) (node (node (lf 14698127515) (lf 3211601) (lf 14698127515) (lf 14698127515)) (node (lf 16107552912) (lf 131952334995500) (lf 16107552912) (lf 16107552912)) (node (lf 12027736546106338197510) (lf 6442811432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121147479) (lf 91266713174024) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 89070240874630) (lf 2105583) (lf 765702100633337892) (lf 89070240874630)) (node (lf 6509830161) (lf 3383707) (lf 6509830161) (lf 6509830161)) (node (lf 35737953558569) (lf 1135009371618508858) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 113256140750892) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 10470162570) (lf 17249050817) (lf 90166933553188) (lf 10470162570)) (node (lf 31338833174565) (lf 138549404860440) (lf 31338833174565) (lf 31338833174565)) (node (lf 102816351084699) (lf 105557411561496) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693605) (lf 14630518874) (lf 7315693605) (lf 7315693605))) (node (node (lf 5838675991) (lf 3424567) (lf 93465736609834) (lf 5838675991)) (node (lf 59927477723179) (lf 10939531304) (lf 59927477723179) (lf 59927477723179)) (node (lf 516143) (lf 12080873500) (lf 516143) (lf 516143)) (node (lf 7584210991) (lf 828752495148040200) (lf 7584210991) (lf 7584210991))) (node (node (lf 51131384569877) (lf 3440993) (lf 51131384569877) (lf 51131384569877)) (node (lf 101167217918116) (lf 102266662314042) (lf 101167217918116) (lf 101167217918116)) (node (lf 128657491845258) (lf 864791188308672552) (lf 128657491845258) (lf 128657491845258)) (node (lf 2056315) (lf 101159767834632) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4765048839) (lf 2056431) (lf 765702103854563364) (lf 4765048839)) (node (lf 303139) (lf 89619861667856) (lf 303139) (lf 303139)) (node (lf 66524279136297) (lf 1335392) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 12483723322) (lf 778319) (lf 778319))) (node (node (lf 1278096) (lf 3219847) (lf 765703203366191142) (lf 1278096)) (node (lf 57728185999399) (lf 981874339434151964) (lf 57728185999399) (lf 57728185999399)) (node (lf 1126004372998013082) (lf 8053424152) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911015) (lf 122606553104420) (lf 16040911015) (lf 16040911015))) (node (node (lf 10330428900450345598996) (lf 3408193) (lf 101162049568824) (lf 10330428900450345598996)) (node (lf 11142328850567594819598) (lf 12080930860) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1564847) (lf 95660598984744) (lf 1564847) (lf 1564847)) (node (lf 16175194287) (lf 90166127788040) (lf 16175194287) (lf 16175194287))) (node (node (lf 1319063) (lf 3309929) (lf 1319063) (lf 1319063)) (node (lf 65424633258023) (lf 131953476264048) (lf 65424633258023) (lf 65424633258023)) (node (lf 1071978770998050958) (lf 13825065000) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980598971) (lf 6979813384) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 22541666230281) (lf 9445859000902036996286) (lf 828752498369429540) (lf 22541666230281)) (node (lf 1466531) (lf 837759150552727568) (lf 1466531) (lf 1466531)) (node (lf 66524816023577) (lf 138549404860512) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 1474656) (lf 1925351) (lf 1925351))) (node (node (lf 13892722831) (lf 3424537) (lf 91266713354278) (lf 13892722831)) (node (lf 57727112224777) (lf 10939105320) (lf 57727112224777) (lf 57727112224777)) (node (lf 68723839311931) (lf 100063611633688) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742795) (lf 14966128710) (lf 7315742795) (lf 7315742795))) (node (node (lf 6107389979) (lf 3162439) (lf 7248330812) (lf 6107389979)) (node (lf 16174669969) (lf 1335340) (lf 16174669969) (lf 16174669969)) (node (lf 17248559289) (lf 105557411594280) (lf 17248559289) (lf 17248559289)) (node (lf 1974385) (lf 828753594659684360) (lf 1974385) (lf 1974385))) (node (node (lf 1269903) (lf 3424633) (lf 1269903) (lf 1269903)) (node (lf 101717107957911) (lf 981884785264377910) (lf 101717107957911) (lf 101717107957911)) (node (lf 7584096273) (lf 1474604) (lf 7584096273) (lf 7584096273)) (node (lf 114852675792889672121417788) (lf 7248609288) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 548869) (lf 115457138689183988937637950) (lf 747687705076613156) (lf 548869)) (node (lf 2214797329) (lf 3391869) (lf 2214797329) (lf 2214797329)) (node (lf 9076653869361651826838) (lf 12483584058) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 786476) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1400971) (lf 8658034753) (lf 90167201726500) (lf 1400971)) (node (lf 819750800901554310) (lf 12080930840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12886417588) (lf 85764859985944) (lf 12886417588) (lf 12886417588)) (node (lf 133056612319394) (lf 113262583201856) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 12013723795) (lf 3195173) (lf 828755797172748330) (lf 12013723795)) (node (lf 1053937981793255562) (lf 1335336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68723570745373) (lf 85767678689308) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772246187) (lf 14966161500) (lf 15772246187) (lf 15772246187))) (node (node (lf 14698111123) (lf 3244369) (lf 14698111123) (lf 14698111123)) (node (lf 16107700368) (lf 10939727916) (lf 16107700368) (lf 16107700368)) (node (lf 12175328513094792527882) (lf 8053424168) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147447) (lf 93462515236872) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 2105567) (lf 765702101304426532) (lf 2483101701)) (node (lf 6510092321) (lf 3441023) (lf 6510092321) (lf 6510092321)) (node (lf 35737953558553) (lf 12886237248) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 6443155500) (lf 794719) (lf 794719))) (node (node (lf 10470162570) (lf 17248952513) (lf 90167202086948) (lf 10470162570)) (node (lf 22542605918217) (lf 89620666974236) (lf 22542605918217) (lf 22542605918217)) (node (lf 855786745484361882) (lf 8053391384) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274567) (lf 138553095848026) (lf 7047274567) (lf 7047274567))) (node (node (lf 12282159251) (lf 3522871) (lf 93465736691754) (lf 12282159251)) (node (lf 59927477723173) (lf 131952334995496) (lf 59927477723173) (lf 59927477723173)) (node (lf 1581247) (lf 119857237147676) (lf 1581247) (lf 1581247)) (node (lf 7449731119) (lf 90163980304392) (lf 7449731119) (lf 7449731119))) (node (node (lf 10478164998020239958042) (lf 3490145) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12148162724) (lf 12080930902) (lf 12148162724) (lf 12148162724)) (node (lf 5302214727) (lf 100063611633704) (lf 5302214727) (lf 5302214727)) (node (lf 8389615707) (lf 909828284765110280) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11208351879) (lf 2056415) (lf 828752495416639524) (lf 11208351879)) (node (lf 1351843) (lf 89619861700624) (lf 1351843) (lf 1351843)) (node (lf 66524279136281) (lf 16107462768) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 12886376512) (lf 1827035) (lf 1827035))) (node (node (lf 3154255887) (lf 3211529) (lf 828753595599355942) (lf 3154255887)) (node (lf 57727112241161) (lf 89620667432988) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224227823600260169882) (lf 138546786959384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 91266445205542) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330428900450345598984) (lf 3440961) (lf 101162318004280) (lf 10330428900450345598984)) (node (lf 8781505959233624260750) (lf 100066497314860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 11806492703664705601568) (lf 12079956008) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943823) (lf 90166933094408) (lf 16040943823) (lf 16040943823))) (node (node (lf 1319055) (lf 3244397) (lf 1319055) (lf 1319055)) (node (lf 93696104730989123407855638) (lf 138550546030716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 130856783569038) (lf 786472) (lf 130856783569038) (lf 130856783569038)) (node (lf 16846119099) (lf 7248248840) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740061023700435124228) (lf 8658067569) (lf 828752498637864996) (lf 9740061023700435124228)) (node (lf 88255274378863047984037892) (lf 1134996725959720976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 66524279021593) (lf 1135039058432458864) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 16107602032) (lf 1990887) (lf 1990887))) (node (node (lf 13892968591) (lf 3490073) (lf 91266713436198) (lf 13892968591)) (node (lf 57728185999369) (lf 12080930856) (lf 57728185999369) (lf 57728185999369)) (node (lf 68723570860077) (lf 105561169854488) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181262891) (lf 122609103241290) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537361555) (lf 3211591) (lf 7248609340) (lf 10537361555)) (node (lf 16174817425) (lf 10939449388) (lf 16174817425) (lf 16174817425)) (node (lf 1153027620231119008) (lf 360488) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13577380161132323242088) (lf 91263491948552) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1826971) (lf 3449251) (lf 1826971) (lf 1826971)) (node (lf 101717107859607) (lf 100066497658934) (lf 101717107859607) (lf 101717107859607)) (node (lf 184725470298128) (lf 12482723884) (lf 184725470298128) (lf 184725470298128)) (node (lf 17181942010) (lf 6272640672762163413028) (lf 17181942010) (lf 17181942010))))) (node (node (node (node (lf 1138823) (lf 2105595) (lf 747687705345048612) (lf 1138823)) (node (lf 4362346521) (lf 3416479) (lf 4362346521) (lf 4362346521)) (node (lf 9076653868811560468630) (lf 102265520914490) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 16107044908) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1663115) (lf 8657838145) (lf 90167201808420) (lf 1663115)) (node (lf 1035927981531652258) (lf 100066497314840) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 33539064487979) (lf 2953117720) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 12885688384) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013756563) (lf 3227941) (lf 93463186473002) (lf 12013756563)) (node (lf 33538124898341) (lf 113260637044776) (lf 33538124898341) (lf 33538124898341)) (node (lf 532543) (lf 85769960390684) (lf 532543) (lf 532543)) (node (lf 68727060930605) (lf 747687700647411720) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14698111115) (lf 3342673) (lf 14698111115) (lf 14698111115)) (node (lf 1466419) (lf 138549404860460) (lf 1466419) (lf 1466419)) (node (lf 119860593516682) (lf 138546786959400) (lf 119860593516682) (lf 119860593516682)) (node (lf 13872528070710259515448) (lf 93465736462344) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 2617319431) (lf 2105535) (lf 7453250307880231714852) (lf 2617319431)) (node (lf 10805813393) (lf 3539327) (lf 10805813393) (lf 10805813393)) (node (lf 66524816023607) (lf 1135012670153392192) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 138546787303468) (lf 778331) (lf 778331))) (node (node (lf 1179786) (lf 141304157569216) (lf 765703200144965670) (lf 1179786)) (node (lf 57727112241189) (lf 819744752848519196) (lf 57727112241189) (lf 57727112241189)) (node (lf 1126004372998078634) (lf 105557411594264) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274535) (lf 16912449632) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282159239) (lf 3350935) (lf 93465736970282) (lf 12282159239)) (node (lf 1433647) (lf 10939727912) (lf 1433647) (lf 1433647)) (node (lf 1564859) (lf 10469769244) (lf 1564859) (lf 1564859)) (node (lf 16175194347) (lf 90164651393032) (lf 16175194347) (lf 16175194347))) (node (node (lf 10738704538) (lf 3514795) (lf 10738704538) (lf 10738704538)) (node (lf 12349513892) (lf 119858848358490) (lf 12349513892) (lf 12349513892)) (node (lf 130856783569098) (lf 105561169854504) (lf 130856783569098) (lf 130856783569098)) (node (lf 8389615675) (lf 101162049536008) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208417415) (lf 2023663) (lf 828752496087728164) (lf 11208417415)) (node (lf 1368227) (lf 98966986424336) (lf 1368227) (lf 1368227)) (node (lf 35737953443865) (lf 119857706958938) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 13825900622) (lf 1827023) (lf 1827023))) (node (node (lf 5301985295) (lf 3293449) (lf 828753597881057318) (lf 5301985295)) (node (lf 31338833158153) (lf 1080953531236483100) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738222026797) (lf 1474584) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642281) (lf 14966030396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1269787) (lf 3506497) (lf 101162049650744) (lf 1269787)) (node (lf 12953444497) (lf 102265520603180) (lf 12953444497) (lf 12953444497)) (node (lf 11806492703664705568800) (lf 100059182366760) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911055) (lf 90167201529864) (lf 16040911055) (lf 16040911055))) (node (node (lf 1826977) (lf 3408241) (lf 1826977) (lf 1826977)) (node (lf 93696104730989123407757334) (lf 837769597188259894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7584096335) (lf 16107044904) (lf 7584096335) (lf 7584096335)) (node (lf 9298289549712696230074) (lf 7248330760) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 5033517067) (lf 8658067553) (lf 90164651589668) (lf 5033517067)) (node (lf 10773348921001831055364) (lf 89620666875928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115288719541) (lf 9664004112) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892515) (lf 1474680) (lf 1892515) (lf 1892515))) (node (node (lf 1187857) (lf 3490077) (lf 91266445180966) (lf 1187857)) (node (lf 1400875) (lf 100066497314856) (lf 1400875) (lf 1400875)) (node (lf 35738221912093) (lf 85764860084252) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040943787) (lf 122609103339594) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537361547) (lf 3227975) (lf 7248609350) (lf 10537361547)) (node (lf 12886327440) (lf 119857706909740) (lf 12886327440) (lf 12886327440)) (node (lf 581699) (lf 113254932512808) (lf 581699) (lf 581699)) (node (lf 17181843694) (lf 91265639432200) (lf 17181843694) (lf 17181843694))) (node (node (lf 1237135) (lf 3506553) (lf 1237135) (lf 1237135)) (node (lf 100617327796375) (lf 1080963977066709046) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 12885426220) (lf 51133398278219) (lf 51133398278219)) (node (lf 17181942010) (lf 6789149506826970382372) (lf 17181942010) (lf 17181942010))))))
set_option maxRecDepth 524288 in
private def p9564 : Prog := (q (q (ReplayFast.packedGroup 6 0x26421780ad081507460a2813d053e026c04c815f0551071604b8099018e033405684328387068c0d0819f044506ee01e8099027a03041f241358136026415d8145027a0b040af82ac820f0a6c0af829081b30c6c06c82e1013602640a2813d060e057c15a40d985c20b2c00480d9063208b4015803d0136025c04c815f060e030421780a305fa03d417840d9807a033c12d406785a60bac09e82f4807b04d403380d9007a041c0bc8292807b00f406d82c702ee0b32083c03d058d03661658067826a041c04b80d903a6025405581df00ce048a0d2c22903bd041e09a803d06260c440bb831480ff0b64187813d0605019e04d809701320824105810700fe035201ec03d03b2019a0cbc3c9019a0f9a0bfc095012e07520aec009005504d604d809501da0ba2034c069026903d608f815c81cf092c07380f4826304c409681c3036104d604d809903ea04d2036c04b00d9014e025805282df08b40ae415f80c204b2036c087044a01b203cc091046901ce03c807300dd04ae0e8816e81ff03fc09540c584ee0772014c029038a03120a9c04902a603d208dc08f00dd016611080590312017a058c0b1016a07a208ac39f02360cda04ec09d071204ec1be409d828204dc1d1406781320452032c06501420eca032c06500ce065c119406580ca06ac1e2406583b6057c1de806700ca0ec4006809d048e09740dd83c480cf0edc06683c480cb05fc05d83b08017019c032800a82d705ac0d2424d80760542122c26504bd08fe13182608473009c01741bd819e038a00ec01d0472099a069c085003606f201bc03701a508f60f181e8846f046c0ba416b801205aa08ac09701a903d608a80f484670e0c1c28177070d07ee0fd8376840b08cc10280bb015a10fa0d9c1b3014d07ee1ba817706e5027e04f8441085a02b41fd409f813e0f5c05783e2813f02ec0fd401f803e027a119c3df07a602bc1fc4205885602d420140b38166048a0fdc407016a10b2059c0f901d902ae10280ab07aa0f1c05983ca815707ec05c80ab07c107ee0fd83ee840b081405e80b1016e1012102c20507fe02d420d4205817602b421b41fb815e0f6a0eac1d507e60f3405783dc83ab075421180b50801075605680bb08710726109820b03f9040e0ea826d020505c60b880b501760ff20b8c411015a10c2049c1ab001a07240494133801200c2081c03b02e100e601c80188047008c01080808203081418f4007800e00c2054c13306b1013e0818101009e02a20c6c26b031906fe0df81b083af075c0fd422385460692101c2e5034907de03c810681eb012407a41e7802207dc0c9412b8256020202ac22300aa080c0f341f783ee007210cc025005d081e1b88145068101c60a58070821f00ec087420586e605e41ba40f583ca03d20c1c0630305014e043805283f707540d2415d812205720d8c0250189057e0ca819702cd004e0b68012829302341138149028d004e00981b102bd05fe1e183c1032a065c0b383bf02fe06540cb83a902da0eea0dec11d040d06b61cd834b030e0e62068c03701a1020e0d6801102bd017e041805e8373001c017414d8432083c0a64003803a07dc0dc400182da000c1198000832706b40dc41538496066204fc1bd013d01c60c9803700e105360a9814d03f5030e01280c283f7077c07040e781ce03b207bc1150092079407b4089811201520f6c1e303cd053e0a78061010107360f681fa82cb0934102415780c201ba0aac05504760662036c157028d017e0aa806d047e095a02ec05d00be002a099c061026503460e680d082c708840aa81fb04d2094a0abc15700a90416026810482c3009c0184157847a095a069c1cd01a5052612b8245046d043e0e881508217043c0854147828e055a068c14b01a103de0a480f681a7052c069409f82c20592049c093013d057e0af8162849b0964126407184de01c211fc26f047d08f6137823c8473093c11c4269850e0a12120c28b0481099613c826484c70a041314205851e0812121c28d04090906144820480e3090c0384199848201c20c6c18d033108de04682688227053c0894235829a08da0bac227046903560a980d48187026406140c5813203120b8c19702e105be0cb816e82a3065c0ba410182a20402082c1510209041e0a88106826b053c09a412f829e04ba096c14f0259029e04b80a6814b025c052410382a2040a0aec14d02b9060e0ca8182830306540c0426b84d608ee13e823a849709f41254269831a089c0cc411383e604ba088c27d04f5043e08881130656043c1944113823604541b54111823a044c08c8338821704440854131829e04c2088c111022e04341b6411186de04441d0410b86760cb4085833c846f08ac0ae41f784e609a411b4133829e07cc099419d833606740fb4277850a0a1c13b40f5829203d211ac1470469059e013816684eb018c02f816684930a2c12440a9812e02a20b4c02702d107c60f881fe84db009c0b5424584de09b211ac08d02ad072600e8245050208d20ddc1bb0391097613c827484b7076c07142078096078c02a81e9040708f4137827e8403103c0658420800b0804103820280070014001846082e7065c0b942318462096a119c23304c100060028001035a058a119c23304b911860dd816481430254050404d809e01340054155828e055204ec0930139) (ReplayFast.packedGroup 6 0x104014800f801e00c2014c3f1010a042a000c20f0412037406d81db00520284000803b80760324066844680771034065841e8053076c06d80dd021e08241078001007e028400ec027005200ec00e8200807703240d5803a809b03f4091403b819a0044224402980fe01f200ec01f02da016c20840018086010400080c3004a02640218041001e016403a4011801a020a007c04d024500060d8819b0142030c012803f002602140858001086a105c22b83eb0356003400140018142030c0d8819b002602ac014803f0022003c20c80010835004e053803b009d00460d8819b0142030c012803f0356033404280a7015600440c982710462042c009800d0039004e01483ed00260f6a008c01107e5021604c804f00760412008c011014e02ac0494003816a000a00ec1a703cd0006000801c810702ec0f3400f807e0f3c1e8800f078d007e0b6817d047e007a040c0c707e900c602c803080ff032406683e4801f004c0b6800e80fb0f2406583cc80f71114063845480f3006402e4077845207f203ac0230061005600a80a480d305e41d2406780f601d403740658166049202fc207027e05041a1405b8106003e122817c8007003c0d78002802f008c0174015802e005401e403b807603fa011c03b0045016601d814e80ab00ec10d403d8076020200ec16d002200740be403b80ca015401e803a80af04541ca405580ee01f4037403b832a00ec1d783ab03120d3a01dc03b06a206141a6403d842a08340ff403b830e062c1d6403587360e740bb8396804f009c0b0802f04ea046a015c1c90349006e081824c801300f4004805f05b6030416281d903b9002604d80990012044c16d801b026e0c1200dc30d00360b6c004809b0132044c01e81a3012a068404b819f01ba08ac18281f1018205ac0e4802b03f600d40b88107001208ac099803d059a028c17980f505fd00d61898177062100ae01d8172803700ac02f800900aa08a4099803d012a025c04c801b05260a54060829701ea0a6405183fd038a041a00dc0090266015411481f100be00f40a58095006a006c164818f00b60af407a82a1057e0b3c042804901ce066200dc1330012015411481f100f2017c01e8095012e026400d80a300ae0304033405785ca0b7c0c7805b007a00d40a580570545006e01e80350212052c00d82df031e016c16e80590545006e01e80c1012a026403480f5054e006c0cb4069807a00d4084814b05de0a940c7805b010a006c176804b02a9017e04d80990012044c04a80ed05d5015e0428153024e015a02cc04b010a006c0aa4057807a025c04c80a300360f6202ac1bd00790026004830505b601fc01e80c100aa06ec0ec82c4801301fc02a809b013201a409680c500c2002402b82fb00b20aba02bc09b013204b4030806900aa015c045818b0111015e04d8099025a018416d803d001201541108057025e07ac03f8095012e017c04682ad0146027a046c163011a0ad2045c2b3030a0ad2044c189062d00260048099018a0be403f82db012a025c0458009007a028c161407f80aa0b6c004809b013205040a2807f02be0ac202ac2db0012026c04c830f00aa04dc09f81e90615015616d803d01320b4402a80a30602031418580c103b20f9202ac2db012a025c04c808a805700f406780de8013026c04c800900aa00ac173821d015a04bc0f58088815b002401582e7043a015416b81ef011300f415d80a30396052c04b82e5054606dc0f280f7076a0592015c055001200f404a8097013200ac05781c7011204d405180ac815f00ac02a803d012a025c04c82d10616028c060842f00cf10cc06683fc80570154004803d012a025c04c802b05a2028c033808a813f10bc064840080cf00f402a800900560b440518099012a025c083809f019605c2015c09b013204bc0f5815f00d203c401e81cb012a025c10e81c700ce00ac056c407018e10ca033c03d0296026c04b83b90876114405180f305920ab412081890506073202ac03d0012072c04d8095012e0264033806902be031417d82af057e0c0416a8189028a08740e3843b084a02bc02a40678012019c18082d503a2071c0444067807a00240e5814b00ce0aec17382a305ae0b7410e81ef03220b940f18243022206dc08e823c80cf02b4168817f0136025403340ad8012026c04a81c70112019e033811f01d5022601e8095012e026421d8425089603041fa80ad0581002600480dd007a0b3418e82e30112028c17f80c5061204f40bf40c58136025c04c812f025a08440fb40898136025404b809901120c240af82b7028a022e2178401019210ea044c03d012e0264060813d085d015606281cc801300f406780e301b200240ae82bb05ce0a540e1821f0116034c0d181a1033e0b74101804b043e04740f18055011207e40c640d3812a025c1ee83cd015e0b9406982dc82bb00240ae81dd812a02641f283cd01920fd20aec009045a00f40ee806702ba03d408381d1014604d416841d1860204f417b4107812a025c04c83c7018e0f62015c03d026a051405182ae8013026c04c81d1052a0a740048145027a041a004c295052600f404d800901320764060802b053507460e882c483bb026c00480990057057c01541d18036070c0ee81d1055507a60af82b883bb00f404d8009013200ac0af81d901820aa20ecc095012e)) (q (ReplayFast.packedGroup 5 0xd2016c021001200b4039807900dd00b60d6820506d10086020802100590096080812b0049007e0ad822e8017002c0c180370426007c018400b8266001c0b0800a803f093411c4015802a018c00f404581de00d200fc14d003d005e0a68016802305340084015829a0052011c14d004500fe0ac8124807b0284076402b81ca00ac0e980d48077053403a401f814e06cc0ce801e805b019c016403780c60602018c1c102d10036018800d01960334204403180f61072015c0df00020382008c045002100a61ce832102f60e6a013c151042e084c0f081d6804b0ddc18f817b06e9007e0da805480270c8c03483a68023011c01e400180020374008835b00260c9c0128367003e000406e801106b60d8c013823706c9009e0088001004a0d9c06e835b010e095c1288249004e012c1b04025804a000406e801106b6036c009814302760d5419f835900c203a40984025802200041ab8327009203741ad810d010e004c1b1817504ae09441248025004e007e19f8139003e0d62013c00101b600441a98013021e0d7c0688071017e04a405440258002004406e835b00260d9c0a18027067d007e0f980768023004406e800106fd004601280310056000406e801102ea0954088823b0292004c00f8029044e014c0358347069207e40f64025800203740088024806300ac013c027002500a61a28143071d009606d800107220de4198838d004a089404381e3028e09541288111049202c401b810f0715009e04781570139003e047800e804b0e44198806d0719007e19a81430649004e000835d0026028400ec01d003e108c05b83f2803f02e405e83cc803b114c20a80bb07d1004e05081d501ba0284032401180220e0408b83328023046408e832e8017002c0c0400f80120174037400d8886105406484548003036c00081df001a003c01481bf004d003e050800d0002077c06d81bf039e043c0ed803f02d2004c012800f0022007a009c03f08260f9c008844e801f00c4216400d814200040ef80db037e00ec00081df01b606fc08781db007e0072001c0fb00a1000608780dd01b6076c104820f04520004007801300520fdc22f8043008200fc00681a90176000c21e804d004e030c02c805f08b5004e007801300530284213401387ee117c0218041007e00340d48003087a004c013c44d018e116a009c1b10186066c009400f807e003c01480a1009e00442098027003f007c214404f814210b42278031818e1172014c00f07ce0284012c08107ad003e0218041013200940618029001e06c40cd80a10186009401f80850216107422c801183520042014c0c30362066c01280990086) (ReplayFast.packedGroup 3 0x18073000208640048003000a008400c805d00de024401540058002001c050800300ca024400b4001800e0284001800100860014007811b00e6007c030803900ca035c00a811f01f2004a003c0a101de001c10c8003005205bc02b800d06f5001e05080010016006c0224003814200740198043008203bc01e8011000e000c01d401d801600cc000801b0069004e0108009004e004c01880328027002401080270062008c00580090042009c0b3821902be0e4c0dc800900ba01bc048837b004a004c09b801c8047002c0048021004e00fc016812101fa008c01780318002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9564 : (runProg 5 (evenMask 217) (s9564,get4 s9564 0) p9564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h70 h84 h86 h88 h94 h98 h100 h104 h106 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u116 := (R u108 (R u100 (R u98 Z1858 98) 100) 108)
  have u68 := (R u108 (R u100 (R u98 Z1859 98) 100) 108)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s9564 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z3228 u94 94) u110 110) u118 118) u122 122),(R Z7177 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z3868,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1389,Z4466,Z1389,Z1389⟩,⟨(R (R Z2343 u105 105) u110 110),(R (R Z5371 u86 86) u124 124),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R u63 Z3268 63),(R Z7240 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R (R (R Z913 u66 66) u84 84) u86 86) u114 114),(R (R Z4054 u76 76) u84 84),(R (R (R (R Z913 u66 66) u84 84) u86 86) u114 114),(R (R (R (R Z913 u66 66) u84 84) u86 86) u114 114)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z4817 u26 26) u38 38) u102 102),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2536 113),(R Z5606 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3463,(R (R Z7395 u116 116) u118 118),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1025,(R Z4206 u84 84),Z1025,Z1025⟩,⟨Z1515,(R Z5062 u84 84),Z1515,Z1515⟩,⟨(R u113 Z2743 113),(R (R Z6664 u105 105) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3663,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4298 u86 86) u112 112),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5202 u84 84) u86 86) u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2961 u105 105) u122 122),(R (R Z6776 u68 68) u116 116),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3249 127),Z7190,(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z3880,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1394,Z4502,Z1394,Z1394⟩,⟨Z2358,(R (R (R Z5389 u38 38) u86 86) u102 102),Z2358,Z2358⟩⟩,⟨⟨(R u65 Z239 65),(R u127 Z3292 127),(R Z7270 u118 118),(R u65 Z239 65)⟩,⟨(R Z966 u84 84),(R Z4074 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1455,(R (R Z4924 u76 76) u84 84),Z1455,Z1455⟩,⟨(R u49 Z2545 49),(R (R Z5791 u38 38) u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3536,(R (R Z7441 u94 94) u116 116),(R u15 Z518 15)⟩,⟨Z1083,(R Z4234 u84 84),Z1083,Z1083⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5087 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2776 u38 38),(R Z6749 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z660 79),Z3756,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1262,(R Z4314 u26 26),Z1262,Z1262⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R (R (R Z5226 u26 26) u38 38) u84 84) u102 102),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R Z3096 u44 44),(R (R Z6818 u68 68) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3253 127),(R Z7199 u116 116),(R u1 Z92 1)⟩,⟨(R u79 Z787 79),Z3978,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1402,(R (R Z4590 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5413 u86 86) u112 112) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R (R (R u70 (R Z298 u66 66) 70) u86 86) u102 102),Z3318,(R Z7304 u116 116),(R (R (R u70 (R Z298 u66 66) 70) u86 86) u102 102)⟩,⟨Z978,Z4146,Z978,Z978⟩,⟨(R Z1496 u94 94),(R (R (R Z4948 u76 76) u86 86) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2610 49),(R (R Z6016 u68 68) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z3614,(R (R Z7586 u94 94) u118 118),(R (R Z562 u76 76) u107 107)⟩,⟨(R Z1153 u24 24),(R Z4250 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5164 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2840 127),(R Z6756 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z741 15),Z3793,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1341,(R (R Z4406 u26 26) u112 112),Z1341,Z1341⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z5267 u84 84),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u127 Z3153 127),(R (R Z6827 u68 68) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R u127 Z3261 127),Z7230,(R (R Z139 u68 68) u99 99)⟩,⟨(R u113 (R u65 Z856 65) 113),Z3998,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1412,(R Z4710 u112 112),Z1412,Z1412⟩,⟨(R Z2477 u44 44),(R (R (R Z5554 u26 26) u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u79 Z331 79),Z3359,(R (R Z7350 u94 94) u116 116),(R u79 Z331 79)⟩,⟨Z985,Z4186,Z985,Z985⟩,⟨Z1503,(R Z4980 u76 76),Z1503,Z1503⟩,⟨(R Z2670 u36 36),(R (R Z6527 u94 94) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z622 15),Z3620,(R (R Z7685 u116 116) u118 118),(R u15 Z622 15)⟩,⟨(R u88 Z1217 88),(R Z4270 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u88 Z1649 88),(R (R Z5196 u84 84) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2852 127),(R Z6764 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z747 79),Z3854,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1369,Z4426,Z1369,Z1369⟩,⟨(R u40 Z2039 40),(R (R Z5323 u86 86) u112 112),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3196,(R (R (R Z6878 u68 68) u110 110) u116 116),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z3229 u94 94) u110 110) u118 118) u122 122),(R Z7184 u110 110),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z3873,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1390,Z4470,Z1390,Z1390⟩,⟨(R (R Z2344 u105 105) u110 110),(R (R (R Z5382 u38 38) u86 86) u102 102),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R u63 Z3270 63),(R (R Z7245 u94 94) u116 116),(R u70 (R u65 Z225 65) 70)⟩,⟨Z922,(R (R Z4058 u76 76) u86 86),Z922,Z922⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z4850 u38 38) u102 102),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2538 113),(R (R Z5679 u38 38) u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3465,(R Z7423 u94 94),(R u88 (R u70 Z393 70) 88)⟩,⟨(R Z1070 u86 86),(R Z4210 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1516,(R Z5072 u84 84),Z1516,Z1516⟩,⟨(R u113 Z2744 113),(R (R Z6692 u110 110) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3690,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4302 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z1788 u36 36),(R (R (R Z5204 u84 84) u86 86) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z3024 63),(R (R Z6777 u68 68) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u127 Z3250 127),(R Z7191 u94 94),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u15 Z767 15),Z3881,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1399,Z4510,Z1399,Z1399⟩,⟨Z2364,(R (R Z5393 u86 86) u112 112),Z2364,Z2364⟩⟩,⟨⟨(R (R u70 (R Z294 u66 66) 70) u86 86),(R u127 Z3294 127),(R (R Z7287 u110 110) u116 116),(R (R u70 (R Z294 u66 66) 70) u86 86)⟩,⟨Z972,(R Z4118 u76 76),Z972,Z972⟩,⟨Z1490,(R (R Z4926 u76 76) u84 84),Z1490,Z1490⟩,⟨(R u49 Z2548 49),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3575,(R (R Z7442 u94 94) u118 118),(R u15 Z519 15)⟩,⟨Z1085,(R (R Z4238 u84 84) u112 112),Z1085,Z1085⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5106 u26 26) u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2815 63),(R Z6752 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z690,Z3760,Z690,Z690⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z4374 u26 26),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5236 u84 84),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z3124,(R (R Z6820 u68 68) u99 99),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3254 127),(R Z7200 u118 118),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z3982 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1403,(R (R (R Z4606 u38 38) u102 102) u112 112),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5523 u26 26) u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R (R u70 (R Z299 u66 66) 70) u86 86) u102 102),Z3320,(R Z7305 u118 118),(R (R (R u70 (R Z299 u66 66) 70) u86 86) u102 102)⟩,⟨Z979,Z4170,Z979,Z979⟩,⟨(R Z1497 u94 94),(R (R (R Z4950 u76 76) u86 86) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2633 113),(R Z6220 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3615,(R (R Z7640 u94 94) u116 116),(R Z588 u44 44)⟩,⟨(R Z1154 u24 24),(R (R Z4258 u26 26) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5193 u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2841 127),(R (R Z6760 u68 68) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z743 79),Z3799,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1356,(R Z4410 u26 26),Z1356,Z1356⟩,⟨(R Z2027 u104 104),(R (R (R Z5277 u38 38) u84 84) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3154 127),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z158,(R u127 Z3263 127),(R Z7235 u116 116),Z158⟩,⟨(R u113 (R u65 Z857 65) 113),Z4002,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1413,(R Z4718 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2530 113),(R (R (R (R Z5555 u26 26) u38 38) u102 102) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3434,(R (R Z7351 u94 94) u118 118),(R u79 Z335 79)⟩,⟨Z986,(R (R Z4190 u84 84) u86 86),Z986,Z986⟩,⟨Z1504,(R (R Z4989 u76 76) u124 124),Z1504,Z1504⟩,⟨(R u49 Z2706 49),(R (R Z6592 u99 99) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3642,(R (R (R Z7703 u94 94) u99 99) u118 118),(R u15 Z634 15)⟩,⟨(R u88 Z1218 88),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u88 Z1650 88),(R (R Z5197 u84 84) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2859,(R Z6767 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z748 79),Z3860,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1370,Z4450,Z1370,Z1370⟩,⟨(R u40 Z2050 40),(R (R (R (R Z5331 u26 26) u38 38) u86 86) u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3201,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3247 63),(R Z7185 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z3874,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1392,(R (R Z4478 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2351,(R (R (R (R Z5386 u38 38) u86 86) u102 102) u112 112),Z2351,Z2351⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R u63 Z3271 63),(R (R Z7246 u94 94) u118 118),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z964 u84 84),(R (R Z4066 u26 26) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z4905 u76 76) u86 86),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R Z5717 u38 38) u102 102),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩⟩,⟨⟨(R u65 Z446 65),Z3489,(R Z7432 u118 118),(R u65 Z446 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1520,(R (R Z5082 u86 86) u107 107),Z1520,Z1520⟩,⟨(R u113 Z2745 113),(R (R Z6696 u110 110) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3691,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4306 u86 86) u124 124),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z1894 u38 38),(R (R (R Z5206 u84 84) u86 86) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3025 63),(R (R Z6782 u68 68) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3251 127),(R Z7193 u99 99),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z3883,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1400,(R (R Z4518 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5404 u86 86) u107 107) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R (R u70 (R Z295 u66 66) 70) u102 102),(R u127 Z3299 127),(R (R Z7290 u116 116) u118 118),(R (R u70 (R Z295 u66 66) 70) u102 102)⟩,⟨Z973,(R Z4122 u84 84),Z973,Z973⟩,⟨(R Z1494 u94 94),(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2597 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3579,(R (R Z7459 u99 99) u118 118),(R u79 Z550 79)⟩,⟨Z1094,(R Z4242 u84 84),Z1094,Z1094⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5160 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2826 63),(R (R Z6753 u68 68) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z695 u6 6),Z3762,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z4398 u26 26) u107 107),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u40 Z1978 40),(R (R Z5245 u84 84) u124 124),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3127 63),(R Z6821 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3255 127),(R Z7227 u94 94),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z3986 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1404,(R (R Z4610 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5533 u26 26) u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3352,(R Z7334 u99 99),(R u15 Z308 15)⟩,⟨Z980,(R Z4174 u112 112),Z980,Z980⟩,⟨Z1499,(R (R Z4951 u76 76) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R Z6283 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3616,(R (R Z7641 u94 94) u118 118),(R Z590 u44 44)⟩,⟨Z1181,(R Z4262 u86 86),Z1181,Z1181⟩,⟨(R Z1630 u24 24),(R (R (R Z5194 u26 26) u84 84) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2846 127),(R (R Z6761 u68 68) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z744 79),Z3813,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1364,(R Z4418 u26 26),Z1364,Z1364⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R (R (R Z5281 u38 38) u84 84) u102 102) u112 112),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u127 Z3166 127),(R (R (R Z6837 u68 68) u94 94) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u63 Z3266 63),(R Z7236 u118 118),(R Z164 u36 36)⟩,⟨Z887,Z4046,Z887,Z887⟩,⟨Z1414,Z4726,Z1414,Z1414⟩,⟨(R u113 Z2531 113),(R (R (R Z5556 u26 26) u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3437,(R (R Z7368 u99 99) u118 118),(R u79 Z346 79)⟩,⟨Z990,(R (R Z4198 u26 26) u84 84),Z990,Z990⟩,⟨Z1509,(R (R Z5010 u76 76) u124 124),Z1509,Z1509⟩,⟨(R u49 Z2719 49),(R Z6616 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3644,(R (R (R Z7730 u94 94) u116 116) u118 118),(R u79 Z645 79)⟩,⟨(R u88 Z1228 88),(R (R Z4290 u86 86) u107 107),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1655 u94 94),(R (R (R (R Z5199 u38 38) u84 84) u86 86) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2881 u24 24),(R (R Z6768 u68 68) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z750 79),Z3861,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1375,(R Z4454 u112 112),Z1375,Z1375⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),Z7173,(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3248 127),(R Z7186 u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z3875,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1393,(R Z4498 u112 112),Z1393,Z1393⟩,⟨Z2352,(R (R (R Z5387 u38 38) u86 86) u102 102),Z2352,Z2352⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R u63 Z3274 63),(R (R Z7263 u99 99) u118 118),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z965 u84 84),(R Z4070 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1452,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R (R (R Z5721 u38 38) u102 102) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3491,(R (R Z7435 u94 94) u99 99),(R u65 Z449 65)⟩,⟨Z1081,(R Z4222 u84 84),Z1081,Z1081⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5086 u86 86) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2768,(R Z6748 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z659 79),Z3696,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1235,(R Z4310 u86 86),Z1235,Z1235⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z5207 u84 84) u86 86),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z3094 u44 44),(R (R Z6791 u68 68) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3252 127),Z7194,(R u1 Z91 1)⟩,⟨(R u79 Z786 79),Z3886,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1401,Z4550,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5407 u86 86) u107 107),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102),(R (R Z3316 u112 112) u124 124),(R Z7296 u94 94),(R (R (R u70 (R Z296 u66 66) 70) u86 86) u102 102)⟩,⟨Z974,Z4138,Z974,Z974⟩,⟨(R Z1495 u94 94),(R (R Z4941 u76 76) u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2598 49),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3613,(R (R Z7486 u116 116) u118 118),(R u79 Z555 79)⟩,⟨Z1129,(R (R Z4246 u84 84) u124 124),Z1129,Z1129⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2834 127),(R (R Z6755 u68 68) u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R (R Z720 u74 74) u94 94) u110 110),Z3763,(R (R (R Z720 u74 74) u94 94) u110 110),(R (R (R Z720 u74 74) u94 94) u110 110)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z4402 u26 26),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z5266 u84 84) u124 124),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u63 Z3128 63),(R (R Z6826 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3257 127),(R Z7229 u99 99),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z3994 u26 26),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1411,(R Z4694 u112 112),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5551 u26 26) u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3357,(R Z7340 u116 116),(R u15 Z320 15)⟩,⟨Z984,Z4178,Z984,Z984⟩,⟨Z1502,(R (R (R (R Z4970 u26 26) u38 38) u76 76) u102 102),Z1502,Z1502⟩,⟨Z2665,(R (R Z6520 u94 94) u110 110),Z2665,Z2665⟩⟩,⟨⟨Z618,Z3618,(R (R Z7657 u99 99) u116 116),Z618⟩,⟨(R u88 Z1216 88),(R Z4266 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z1631 u24 24),(R (R Z5195 u84 84) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2849 127),(R (R Z6762 u68 68) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z746 79),Z3827,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1366,Z4422,Z1366,Z1366⟩,⟨(R u40 Z2038 40),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3175,(R (R (R Z6854 u68 68) u99 99) u118 118),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u63 Z3267 63),(R (R Z7239 u94 94) u99 99),(R u1 Z213 1)⟩,⟨(R Z888 u26 26),(R Z4050 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1421,(R (R (R Z4775 u38 38) u84 84) u102 102),Z1421,Z1421⟩,⟨(R u113 Z2533 113),(R (R (R (R Z5557 u26 26) u38 38) u102 102) u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z353,Z3456,(R (R Z7392 u110 110) u116 116),Z353⟩,⟨Z1023,(R Z4202 u84 84),Z1023,Z1023⟩,⟨Z1514,(R (R Z5057 u84 84) u86 86),Z1514,Z1514⟩,⟨(R u113 Z2739 113),(R Z6620 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3645,(R (R (R Z7794 u99 99) u116 116) u118 118),(R u79 Z646 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4294 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5200 u84 84) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z6775 u68 68) u110 110),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z751 79),Z3863,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1381,Z4458,Z1381,Z1381⟩,⟨Z2300,(R (R (R Z5364 u38 38) u86 86) u102 102),Z2300,Z2300⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),Z7176,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9564 ok9564)
