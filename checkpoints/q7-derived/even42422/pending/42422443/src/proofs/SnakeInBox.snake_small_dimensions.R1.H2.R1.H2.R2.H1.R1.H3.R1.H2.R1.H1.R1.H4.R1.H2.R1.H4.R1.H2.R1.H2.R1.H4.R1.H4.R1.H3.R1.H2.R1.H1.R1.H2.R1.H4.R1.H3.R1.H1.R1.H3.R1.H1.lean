import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s36709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 945837291111841812) (lf 57349)) (node (lf 1319063) (lf 9663873040) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 105564793733166) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 122608700391460) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740061023700435124228) (lf 3244369) (lf 1098969576328527910) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 8265096187314162008080) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361377491) (lf 138550948364346) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 120959097602096) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 927831143100301328) (lf 115454224498736) (lf 26939175854089)) (node (lf 11216124826914795094032) (lf 15033171992) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8120868889) (lf 7896161339924160348238) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 1004423676739420234) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 927843788759089210) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780456) (lf 8265105201110486532124) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1153045214564941984) (lf 1004423672310235144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 9002893888271801679880) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597575) (lf 3457327) (lf 101158828245028) (lf 1597575)) (node (lf 4362346525) (lf 6420223621556246741008) (lf 4362346525) (lf 4362346525)) (node (lf 1613961) (lf 9298086850338686091310) (lf 1613961) (lf 1613961)) (node (lf 1639371844329750628) (lf 134153237332004) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033271307) (lf 3277149) (lf 9002893904764476096550) (lf 5033271307)) (node (lf 1400875) (lf 927827290380009496) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 138551351017536) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 1062972119552196658) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 720655664502898824) (lf 123156241842200) (lf 1098976173398556722) (lf 720655664502898824)) (node (lf 12416606357) (lf 1117010363385823256) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675162) (lf 9298140914424935563348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 1098999268176199772) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 1116998271643877440) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998013082) (lf 100066832859176) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 882810539720867852) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 9002812825677532119052) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 101160438923300) (lf 4630683653)) (node (lf 319523) (lf 7822203192758487072784) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 7822284278442500816950) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 1004413778718703654) (lf 16175194347) (lf 16175194347))) (node (node (lf 1206973497100812292) (lf 3375473) (lf 97860561813552) (lf 1206973497100812292)) (node (lf 1392780) (lf 1080956277062172696) (lf 1392780) (lf 1392780)) (node (lf 121510330785941) (lf 9298167925027583557696) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023543) (lf 122609640030268) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1134996726765027356) (lf 9002893914660080746552) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 7600842270470639566876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 9298240000213807661152) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 828737101985251336) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537319477269) (lf 16643981347) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564859) (lf 113260972589096) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 1004400583371014164) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 7748380189865518874644) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 134148203872292) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 7896071233846752313360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 9298167919530025418806) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 1098983323848310826) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3154239495) (lf 3219847) (lf 5369200688) (lf 3154239495)) (node (lf 1071961176664260774) (lf 12482723864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151127) (lf 138552693194836) (lf 5839151127) (lf 5839151127)) (node (lf 2039929) (lf 1062957277017636932) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 11678277678) (lf 945863679390908484) (lf 10182981046450943836164)) (node (lf 31339772715033) (lf 9298023790048298139676) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 105012487651336) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 74772159791112) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 1117010366271782998) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 8265105207707556298792) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1062972117538930708) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 9002839851673342902292) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 9002956945263654748180) (lf 90119)) (node (lf 1269911) (lf 981863889643962384) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 8855301942174068244526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 111057050353700) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454791) (lf 3277139) (lf 828753594928267302) (lf 92918464454791)) (node (lf 31339370061861) (lf 8265105194513416765456) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056162730178) (lf 8265105217603160948794) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 134153237332016) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398541) (lf 92369915805720) (lf 1062964968028782640) (lf 44533509398541)) (node (lf 11289920813158002606098) (lf 954876376337989656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1549304248285167640) (lf 8043744299713359953998) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599003) (lf 120959097602128) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 1135009371618508858) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67624059232299) (lf 8855446047466539712540) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 1098953083654496264) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 9002956938666584981512) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3227955) (lf 111055640854564) (lf 1335443)) (node (lf 6509830169) (lf 7600815242275805528080) (lf 6509830169) (lf 6509830169)) (node (lf 12175256455500754599946) (lf 8265105211006091182126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 1004396186532397094) (lf 16175177963) (lf 16175177963))) (node (node (lf 9597722763) (lf 3473761) (lf 9002920926362240368678) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 1080949679992307736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241820741) (lf 9298086860234290741312) (lf 6241820741) (lf 6241820741)) (node (lf 16443662549) (lf 891817741928415288) (lf 16443662549) (lf 16443662549))) (node (node (lf 87970662154376) (lf 136352529055768) (lf 882806686598266936) (lf 87970662154376)) (node (lf 12349489300) (lf 1117015860944044056) (lf 12349489300) (lf 12349489300)) (node (lf 53332555817045) (lf 9150666041026793046100) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 6789032397843495747592) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 13825761358) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 102265856147496) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 1004423672578670604) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 9002956940865608237068) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 107756703416356) (lf 13221568645)) (node (lf 1400995) (lf 8855220860888101011472) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 9298023804341949300790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 990896932522786854) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246859) (lf 3506545) (lf 101159096746032) (lf 10537246859)) (node (lf 15839084684) (lf 11677319192) (lf 15839084684) (lf 15839084684)) (node (lf 134705007206597) (lf 116562057658446) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986798647) (lf 1004411581708681284) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 837761900606865448) (lf 9003002001051137835064) (lf 14161207443)) (node (lf 100617327796375) (lf 8264961085922410414108) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766813) (lf 107764958093380) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 990866690986508296) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 16912769148) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222010417) (lf 123156577386536) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 882810540257738772) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 828743699055116308) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 765703199339659302) (lf 13355835527)) (node (lf 100616656707719) (lf 9298023783451228373008) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756624) (lf 7822284280641524072506) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194349) (lf 105015708942384) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745239183) (lf 3539325) (lf 134148203708464) (lf 11745239183)) (node (lf 35737416622121) (lf 12885426200) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917328870719638) (lf 136353804124246) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 1098986069003329604) (lf 8121131065) (lf 8121131065))) (node (node (lf 14295408787) (lf 878307492667850806) (lf 9002956971651933814852) (lf 14295408787)) (node (lf 66524816023593) (lf 119857237147676) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 828737104602660872) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 9002812823478508863496) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084564) (lf 1135026965952036954) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663171) (lf 8855446054063609479208) (lf 1663171) (lf 1663171)) (node (lf 16711999657) (lf 122606686879780) (lf 16711999657) (lf 16711999657)) (node (lf 3375389) (lf 81369229656084) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 91263491948580) (lf 1106053)) (node (lf 1237135) (lf 1134986279256260624) (lf 1237135) (lf 1237135)) (node (lf 15503909063) (lf 116559910174766) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 115461539381284) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907717) (lf 3211609) (lf 8707691956389057855526) (lf 9731907717)) (node (lf 10920724719606218145828) (lf 9150566924451595370512) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8929206034056095482002) (lf 9298276008120105762874) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 1004403883919212594) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82209907356971112272592904) (lf 107215269134360) (lf 1099008059235991600) (lf 82209907356971112272592904)) (node (lf 16308953267) (lf 1117005965339246616) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 9150566958536455831630) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 1004423677276291154) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677893641) (lf 927847087293972544) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665770) (lf 6862972514117985091624) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942187) (lf 105012755988492) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 828739301008506892) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 872488965) (lf 3359031) (lf 129749620228132) (lf 872488965)) (node (lf 10805813393) (lf 8855193839290336739344) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 9150593962542034059310) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484325) (lf 1004400584578973734) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3162467) (lf 93462515286058) (lf 11476787339)) (node (lf 15772016811) (lf 819747494782369816) (lf 15772016811) (lf 15772016811)) (node (lf 5704818709) (lf 9150539929242110165056) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205973) (lf 945860937456959544) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 864780749122306076) (lf 990893079265771576) (lf 3422724115)) (node (lf 16376070292) (lf 6862945485923151052828) (lf 16376070292) (lf 16376070292)) (node (lf 51133398294557) (lf 9150593984532266614870) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 666607514862911496) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 14362632278) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114716) (lf 9297996775047603634216) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1597603) (lf 105013292859412) (lf 1597603) (lf 1597603)) (node (lf 3326211) (lf 81367887282196) (lf 3326211) (lf 3326211)))) (node (node (node (lf 882786900221427845) (lf 3506497) (lf 129749620326436) (lf 882786900221427845)) (node (lf 10773348921001831055364) (lf 8855256889685120040976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 131953610063926) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 1099000915765919782) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537246853) (lf 3277173) (lf 101160438923312) (lf 10537246853)) (node (lf 25841409253391) (lf 1116988373152940056) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364932) (lf 131955220676686) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130775) (lf 107764957970500) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 11274838056) (lf 990899676335603772) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 8855274910680699322396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053717661) (lf 666607518017028104) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007711) (lf 747672310303211528) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280076) (lf 963886881576763476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268019740704) (lf 7896134297435675148328) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1958119) (lf 122605479264276) (lf 1958119) (lf 1958119)) (node (lf 3522833) (lf 990873288056373268) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 828753594659766310) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 119856431841296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438002440724053245970) (lf 9150449853951027707962) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 122608700391472) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 3441023) (lf 990899676335603760) (lf 11745222791)) (node (lf 62126769446959) (lf 1008911876090232856) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272597) (lf 136354072559706) (lf 6510272597) (lf 6510272597)) (node (lf 16712130745) (lf 945864779774967878) (lf 16712130745) (lf 16712130745))) (node (node (lf 14295408773) (lf 963870386754863158) (lf 9003002015344788996178) (lf 14295408773)) (node (lf 12416639145) (lf 138548935098396) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 882780300131205128) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 8117396129536604045320) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 1117015865977405536) (lf 270363) (lf 270363)) (node (lf 1459212463387459588) (lf 6863008546213539004462) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2040037) (lf 6375735332) (lf 2040037) (lf 2040037)) (node (lf 3522845) (lf 1098959680723976212) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 990883183660941348) (lf 1597573)) (node (lf 8191210140627507527822) (lf 7895909104260166680592) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 131953073193006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 122610311200804) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3440987) (lf 1062940778772791334) (lf 1138699)) (node (lf 12416524455) (lf 9298275985030361579536) (lf 12416524455) (lf 12416524455)) (node (lf 7852433491) (lf 119859653066816) (lf 7852433491) (lf 7852433491)) (node (lf 13724918087124272316500) (lf 1004411580500721714) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82209907429036952849055752) (lf 1597464) (lf 9002893911361545863218) (lf 82209907429036952849055752)) (node (lf 102816619585683) (lf 1080980466318344216) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 8265105231896812109908) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 1098993770618060882) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 7895990182247599030312) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 105012756086796) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 882782497342357516) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 101159096746020) (lf 1409392645)) (node (lf 15100813457) (lf 6862972500923845558288) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 102266795671606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 882810541465698342) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3195245) (lf 801734196187250730) (lf 1155085)) (node (lf 102816082649227) (lf 927833887449874456) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 9150548936441364922432) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 1098983324787834936) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422773267) (lf 981874339434151964) (lf 882806687403638840) (lf 3422773267)) (node (lf 65424633258023) (lf 9297915703657241051164) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 8855446081551400173658) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 7748299118475156291592) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286173) (lf 15033720928) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 8265006128515753967656) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 860280997248581652) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 1098959680723779604) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 1098986069003108388) (lf 4764803079)) (node (lf 30239321546759) (lf 9297996761853464100880) (lf 30239321546759) (lf 30239321546759)) (node (lf 1071978770998018190) (lf 9298113876334496874550) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186193) (lf 945860936517435434) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1140973575) (lf 3424633) (lf 1098979471933243440) (lf 1140973575)) (node (lf 91277957943850287122137102) (lf 1008906378532012056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002017000365523092) (lf 119860995244116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 1008913530189774888) (lf 120952453726268) (lf 46731190542357)) (node (lf 1515577) (lf 7822284264148849655836) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 122604673597448) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 828737101985349640) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 1117009268907638868) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441922720) (lf 8265096200508301541416) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911047) (lf 990873288258060308) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 9002812830075578630164) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293829) (lf 3457359) (lf 909818389160394790) (lf 22541129293829)) (node (lf 8486322024707295297670) (lf 138548129792016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211795902611) (lf 117660227125306) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 6375997488) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 756694357259911184) (lf 1062958370958917680) (lf 1187857)) (node (lf 62125695639569) (lf 13825064984) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510272537) (lf 138553498501216) (lf 6510272537) (lf 6510272537)) (node (lf 17249018041) (lf 1062958370959122502) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 1116992774085738550) (lf 5838675991) (lf 5838675991)) (node (lf 12953526441) (lf 8043735265026314502172) (lf 12953526441) (lf 12953526441)) (node (lf 106390194929471084095471648) (lf 945860934235734024) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067577) (lf 1062924286098374664) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 756683904919994384) (lf 778267) (lf 778267)) (node (lf 15369674949) (lf 7084387489496965791790) (lf 15369674949) (lf 15369674949)) (node (lf 1974441) (lf 122607894986788) (lf 1974441) (lf 1974441)) (node (lf 3490079) (lf 8117450179329202356244) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 990873288056635412) (lf 90117)) (node (lf 1319055) (lf 927820693310210064) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 7822284274044454305838) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 108864469516324) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740061028098481635332) (lf 3342673) (lf 801731997163995174) (lf 9740061028098481635332)) (node (lf 31339370061863) (lf 8855391997673941401616) (lf 31339370061863) (lf 31339370061863)) (node (lf 120410953375891) (lf 9298086856935755857978) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880275) (lf 120952655151152) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398543) (lf 1008895936393117712) (lf 120952453726256) (lf 44533509398543)) (node (lf 11216124835161333628944) (lf 16107044888) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8120967193) (lf 8265096221399022469198) (lf 8120967193) (lf 8120967193)) (node (lf 8255135803) (lf 1062960569982378058) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 1008908582051905594) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 9150548916650155622428) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 1062924286098661384) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034785) (lf 909801896888844296) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204363) (lf 3244337) (lf 4026925092) (lf 1204363)) (node (lf 6509830173) (lf 6862945479326081286160) (lf 6509830173) (lf 6509830173)) (node (lf 13289160840) (lf 8265096203806836424750) (lf 13289160840) (lf 13289160840)) (node (lf 1639378441600868458) (lf 134148203995172) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 2885804043) (lf 3318163) (lf 7748542329347709157414) (lf 2885804043)) (node (lf 32438747488267) (lf 954848888546885656) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158341) (lf 7896134310629814681664) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114419) (lf 1099000916571226162) (lf 16712114419) (lf 16712114419))) (node (node (lf 79724123619464) (lf 123158389325848) (lf 9002956961756329164850) (lf 79724123619464)) (node (lf 16443187379) (lf 1008926169741606936) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956933029609626) (lf 8855446078252865290324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 1099000919389798492) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85232590957988797898440714) (lf 1116999922857476160) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227823600260169882) (lf 8264961092519480180776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 882782499154460684) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 828739302619283468) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 945857082320945188) (lf 4630814725)) (node (lf 352291) (lf 7895990169053459496976) (lf 352291) (lf 352291)) (node (lf 44535523139655) (lf 8265006136212335362102) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 105014501179430) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206980094170578948) (lf 3441009) (lf 882803388063301680) (lf 1206980094170578948)) (node (lf 1933482) (lf 1116985074618007576) (lf 1933482) (lf 1933482)) (node (lf 134704470319301) (lf 9150666030031676768320) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147479) (lf 120959097602108) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 990893079265935416) (lf 12013707411)) (node (lf 101717107957927) (lf 9150368772665060474908) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 122604673818632) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606910172) (lf 74770817515528) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537050976269) (lf 16644333688) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 116559507521576) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 860288693830090772) (lf 1941733) (lf 1941733)) (node (lf 3260685) (lf 9002758786880050085908) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 1098993765584617508) (lf 11208302727)) (node (lf 100617059377319) (lf 8265006115321614434320) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192721) (lf 9150666024534118629430) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991998988336) (lf 1099000916034355242) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301985295) (lf 3375485) (lf 115454224334896) (lf 5301985295)) (node (lf 1071961176664260750) (lf 1080966172666970136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 119861129461846) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147509) (lf 1062957271447494724) (lf 8121147509) (lf 8121147509))) (node (node (lf 10182981046451145187332) (lf 13087653934) (lf 990899676335702084) (lf 10182981046451145187332)) (node (lf 66524279136297) (lf 113260167282716) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 860285394489851912) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 990866690986606600) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 1117010368419266646) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 8855401018067335692328) (lf 680003) (lf 680003)) (node (lf 16712081639) (lf 1098983322371915796) (lf 16712081639) (lf 16712081639)) (node (lf 3473689) (lf 882786895388966932) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155655) (lf 3227943) (lf 9003001981259928535060) (lf 155655)) (node (lf 1269903) (lf 1008885487810838544) (lf 1269903) (lf 1269903)) (node (lf 14430101703) (lf 9150449847353957941294) (lf 14430101703) (lf 14430101703)) (node (lf 16846266603) (lf 122609103093796) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731907719) (lf 3293523) (lf 7231952430489609371686) (lf 9731907719)) (node (lf 26940786647049) (lf 8855401004873196158992) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 9150566947541339553850) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 134148203995184) (lf 16309182643) (lf 16309182643))) (node (node (lf 26940249612297) (lf 100066497314840) (lf 1098993765584617520) (lf 26940249612297)) (node (lf 11289920815357025861650) (lf 963883575726948376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 8265105228598277226574) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 122610311200848) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 12886237248) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 9298167905236374257692) (lf 32439015923739) (lf 32439015923739)) (node (lf 827459) (lf 1099000913752653832) (lf 827459) (lf 827459)) (node (lf 8657838145) (lf 666609713886167052) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3277107) (lf 5369102372) (lf 1597587)) (node (lf 4362346513) (lf 7822176171160722800656) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 8855401021365870575662) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484331) (lf 105014500917286) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403029131) (lf 3490145) (lf 1098969576328790054) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 1116978477548142616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852499029) (lf 7896161332227578953792) (lf 7852499029) (lf 7852499029)) (node (lf 139104933028069) (lf 1004411580903374904) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 756694358065217564) (lf 891813885987225656) (lf 1204243)) (node (lf 16376070322) (lf 1135030259721961496) (lf 16376070322) (lf 16376070322)) (node (lf 68725987057755) (lf 8265123247394833252438) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 630578718649188360) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 13826023502) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 7822257249148155150376) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 1062926485121916940) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 747678904554389524) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 111055640952868) (lf 10000375941)) (node (lf 1466531) (lf 9150368766067990708240) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 116560447045686) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 1004423674323501094) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 3539313) (lf 882806686598234160) (lf 86321394720901)) (node (lf 1933452) (lf 963865983540641816) (lf 1933452) (lf 1933452)) (node (lf 121510330671253) (lf 117661569302606) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 909834889686761540) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 864783498371137576) (lf 9003074058645175894072) (lf 12013756563)) (node (lf 135801968418983) (lf 102265050841116) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218709) (lf 122608834625599) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056863) (lf 747672308155727880) (lf 1056863) (lf 1056863))) (node (node (lf 85835946946058649289785356) (lf 16913031292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241712) (lf 131952670539816) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 1004410478975811604) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 81367887380500) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 765703200144965670) (lf 11208417415)) (node (lf 127005875314855) (lf 113259361976336) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 7896071256936496496698) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 12818284592) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892722831) (lf 3359103) (lf 891820483057057840) (lf 13892722831)) (node (lf 26941189333009) (lf 927847081589604376) (lf 26941189333009) (lf 26941189333009)) (node (lf 1108007568553951382) (lf 138552827412566) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 1099000917779185732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537312389) (lf 12215148598) (lf 9003002007648207601732) (lf 10537312389)) (node (lf 66524816023577) (lf 123155772080156) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1004403881100640264) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 828737102253850632) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084556) (lf 1080987066810892384) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728707) (lf 9150593959243499175976) (lf 1728707) (lf 1728707)) (node (lf 1892521) (lf 105014769303588) (lf 1892521) (lf 1892521)) (node (lf 3391773) (lf 945837291111677972) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 882796790993436708) (lf 1138821)) (node (lf 1564823) (lf 6862891436130552741904) (lf 1564823) (lf 1564823)) (node (lf 14430036103) (lf 117659421818926) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 115455096930340) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 3293529) (lf 882796790993616934) (lf 11342520453)) (node (lf 10920724719606218145800) (lf 8855446040869469945872) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1744981) (lf 113262583201856) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 122607492366386) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429028706310520840) (lf 286744) (lf 828760191998033970) (lf 82209907429028706310520840)) (node (lf 12550824083) (lf 1135020364117164056) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 8855446074954330406990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1062964973599031378) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825410069) (lf 954868679756505152) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 7084333443002902364200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 76972189581324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 76971182948364) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 134148203610148) (lf 1409359877)) (node (lf 12953329821) (lf 9150341744470226436112) (lf 12953329821) (lf 12953329821)) (node (lf 129206509461643) (lf 9150666020136072118318) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416036) (lf 860288695038050342) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3309923) (lf 882798990016774186) (lf 11476885643)) (node (lf 12550758539) (lf 837761893560287256) (lf 12550758539) (lf 12550758539)) (node (lf 7852433429) (lf 9298113881832055013440) (lf 7852433429) (lf 7852433429)) (node (lf 16712114405) (lf 1004418177973239864) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 10940022812) (lf 1062950674377441336) (lf 5570207763)) (node (lf 1499191) (lf 7084306414808068325404) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 9298167937122211463254) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 666607515668217864) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698111115) (lf 14362894422) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656265465884) (lf 105564391079976) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 8929278100447367282850) (lf 81370236092436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 882786895388770324) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3522881) (lf 134148203708452) (lf 1105927)) (node (lf 1315106069256880132) (lf 9150404794865009737744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998051014) (lf 136351656640566) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 1004400584847409194) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 3309941) (lf 945857082320945200) (lf 702640716170477700)) (node (lf 61026049810471) (lf 864791188308672536) (lf 61026049810471) (lf 61026049810471)) (node (lf 990909030104334484) (lf 136353267253326) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130743) (lf 122608700489796) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 963862690173468712) (lf 1062957271447273532) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9150422815860589019164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520916) (lf 1004384089891045384) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974959) (lf 8117315064743311228936) (lf 974959) (lf 974959))) (node (node (lf 85837127663780156267462668) (lf 1008922875703066708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624272032) (lf 8265069178910537269288) (lf 106115624272032) (lf 106115624272032)) (node (lf 2023655) (lf 945860935041040404) (lf 2023655) (lf 2023655)) (node (lf 3178773) (lf 1062930883168043028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3244363) (lf 91263492030502) (lf 1122313)) (node (lf 8486322024707362447522) (lf 123154966773776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020455122562727954) (lf 9298023806540972556346) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 122608834625584) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 3506559) (lf 1062957271447273520) (lf 13892706439)) (node (lf 62125695688721) (lf 1080969471201902616) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120885333) (lf 138553095848026) (lf 8120885333) (lf 8120885333)) (node (lf 17249018101) (lf 1004418178912763974) (lf 17249018101) (lf 17249018101))) (node (node (lf 954848892909928580) (lf 981884785264377910) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 7896134290838605381660) (lf 16711622839) (lf 16711622839)) (node (lf 6510321745) (lf 1004410478170505224) (lf 6510321745) (lf 6510321745)) (node (lf 1958079) (lf 882780298319200264) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 1135030264486920288) (lf 270351) (lf 270351)) (node (lf 1459221259480481796) (lf 7084369475098456277038) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16711983273) (lf 105015306240036) (lf 16711983273) (lf 16711983273)) (node (lf 3359007) (lf 7453367392674450538516) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 93461709930532) (lf 1138823)) (node (lf 1318945) (lf 8264843985735028801552) (lf 1318945) (lf 1318945)) (node (lf 1630405) (lf 136351119769646) (lf 1630405) (lf 1630405)) (node (lf 9224444023324234301610) (lf 129755190755364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3473755) (lf 1098969576328626214) (lf 1006739467)) (node (lf 11342766217) (lf 837755296490422296) (lf 11342766217) (lf 11342766217)) (node (lf 5704933397) (lf 123158187999296) (lf 5704933397) (lf 5704933397)) (node (lf 13724936101522781798484) (lf 1004413779524010034) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 79724190736521) (lf 116561319460888) (lf 9002902918560800620594) (lf 79724190736521)) (node (lf 133602945163411) (lf 1117009263874179096) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410684874907) (lf 8855401042256591503444) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019261) (lf 1099000918718709842) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959660571) (lf 1008913531800387648) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 8855220874082240544808) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 1004400582834143244) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 76971183046668) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 882806686598234148) (lf 2483134469)) (node (lf 15101075617) (lf 7084333429808762830864) (lf 15101075617) (lf 15101075617)) (node (lf 1053955576127045770) (lf 7822257256844736544822) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960495) (lf 1004410480183771174) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944059559947) (lf 3244397) (lf 828755793951522858) (lf 15944059559947)) (node (lf 129205167055019) (lf 954855485616750616) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135043605) (lf 8265123235300205346880) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 1099000916973879352) (lf 16980549845) (lf 16980549845))) (node (node (lf 5570256915) (lf 981891931620196380) (lf 7748515317645549535288) (lf 5570256915)) (node (lf 93694038668630720082395158) (lf 6862972507520915324956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 9150593986731289870426) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527069) (lf 9002677715489687502856) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15944730714125) (lf 15033983072) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 8855301938875533361192) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 105013292957716) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 747678905225494548) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 111056043720740) (lf 2617368583)) (node (lf 30239724199943) (lf 105562780467216) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 8265123229802647207990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 1004418177033715754) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3154255887) (lf 3449251) (lf 107756703416368) (lf 3154255887)) (node (lf 96218744414351) (lf 1080963973643681816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653250196) (lf 123159530176596) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781943) (lf 990899682979577924) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182728842672787832836) (lf 1134999476013858856) (lf 134148203872316) (lf 10182728842672787832836)) (node (lf 35737953558569) (lf 8265006121918684200988) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135028616763703452) (lf 860278797419986952) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105591) (lf 74770817613832) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230797) (lf 1008923975214694486) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 8855392010868080934952) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040911015) (lf 1004423673115541524) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 828743699323617300) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666230281) (lf 3490127) (lf 91264834207782) (lf 22541666230281)) (node (lf 1384489) (lf 7822347307946563190800) (lf 1384489) (lf 1384489)) (node (lf 133605361361107) (lf 123157785346106) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 14965932080) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 1098987168514752560) (lf 9346855575561)) (node (lf 62126769446929) (lf 14227767320) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120885273) (lf 136355548954736) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284664) (lf 1098987168514957382) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691175955) (lf 1116999922186387510) (lf 3691175955) (lf 3691175955)) (node (lf 16711688377) (lf 8265096193911231774748) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668572) (lf 945830694914506760) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067569) (lf 1098953083654209544) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 783705503086870544) (lf 188431) (lf 188431)) (node (lf 14295801989) (lf 102266258800686) (lf 14295801989) (lf 14295801989)) (node (lf 2039977) (lf 12818284580) (lf 2039977) (lf 2039977)) (node (lf 3522847) (lf 9002893894868871446548) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 1098959680724140052) (lf 155653)) (node (lf 1564833) (lf 954842291477086224) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 7896071250339426730030) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255266859) (lf 122608834625572) (lf 8255266859) (lf 8255266859))) (node (node (lf 9740061028098951421958) (lf 3162451) (lf 7453286337776762372134) (lf 9740061028098951421958)) (node (lf 26940786663433) (lf 9150539902853831098384) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605092909203) (lf 8855392020763685584954) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 122610311200816) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175837705) (lf 1080953530431176720) (lf 129749620490288) (lf 26939175837705)) (node (lf 1466419) (lf 16643981336) (lf 1466419) (lf 1466419)) (node (lf 1549304248956272724) (lf 8855392031758801862734) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980599027) (lf 1099000918181838922) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 8265123215508996046876) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1062972116733624328) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 990866690986868744) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3326257) (lf 107756703318052) (lf 1335435)) (node (lf 2214797329) (lf 7084306408210998558736) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 8855392014166615818286) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 134155384815652) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2885902347) (lf 3375457) (lf 8117477210822571278374) (lf 2885902347)) (node (lf 10994520702000933650442) (lf 981870486713761816) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 46734814781461) (lf 8265069192104676802624) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 882810542673657912) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87970662170764) (lf 131952334995480) (lf 9003001997752602951730) (lf 87970662170764)) (node (lf 16443138197) (lf 1135026961187029016) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 9150593983432754987092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1099008064269221996) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 1135012670153392192) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026781) (lf 9150404808059149271080) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 945860934504169484) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 76971183144972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3326269) (lf 990893079265738788) (lf 9463472261)) (node (lf 417827) (lf 8043564121643404345360) (lf 417827) (lf 417827)) (node (lf 44535523139599) (lf 8855301946572114755638) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194319) (lf 945860936248999974) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 3457393) (lf 97861903990832) (lf 86321394720907)) (node (lf 15839084684) (lf 1134999473395925016) (lf 15839084684) (lf 15839084684)) (node (lf 117112149942421) (lf 9298239982621621616704) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 134153237332028) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 783718705078321192) (lf 9002956965054864048184) (lf 14161191059)) (node (lf 135802102669491) (lf 7084369465202851627036) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766869) (lf 14965792804) (lf 139103053766869) (lf 139103053766869)) (node (lf 1139548161054703836) (lf 882780298319003656) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237020685) (lf 16643981379) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 117659019165736) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 1004403881905946644) (lf 2007269) (lf 2007269)) (node (lf 3293453) (lf 7231889370199221420052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 1062970465587003428) (lf 13355786375)) (node (lf 96218610196615) (lf 8855301925681393827856) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271053890756686) (lf 105565599039546) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132323012656) (lf 105015306240048) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9731956875) (lf 3391869) (lf 120952453562416) (lf 9731956875)) (node (lf 1071961176664227982) (lf 1116994970222805016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 123159664394326) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147449) (lf 1062972120760156228) (lf 8121147449) (lf 8121147449))) (node (node (lf 10537312403) (lf 837769597188259894) (lf 1098986069003206724) (lf 10537312403)) (node (lf 66524279136281) (lf 116558702215196) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 1004400582565707784) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 1062924286098276360) (lf 2056431) (lf 2056431))) (node (node (lf 720662262378037388) (lf 1135024766928781398) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1614019) (lf 9150548923247225389096) (lf 1614019) (lf 1614019)) (node (lf 1974503) (lf 1099000914557960212) (lf 1974503) (lf 1974503)) (node (lf 3490073) (lf 891794094777925652) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 91262686642212) (lf 155659)) (node (lf 1564827) (lf 1080943082922508304) (lf 1564827) (lf 1564827)) (node (lf 15503843527) (lf 9298023799943902789678) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 12818448420) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520455) (lf 3342675) (lf 7453313359374526644262) (lf 11342520455)) (node (lf 31338833158153) (lf 9150548910053085855760) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929188018558074372242) (lf 9298167921729048674362) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 134155384815664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398537) (lf 107214597963800) (lf 1062970465587003440) (lf 44533509398537)) (node (lf 12550856883) (lf 981897974504865816) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 9150548944137946316878) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 134155384815696) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910037) (lf 12885450816) (lf 1677910037) (lf 1677910037)) (node (lf 67623924949035) (lf 9298239962830412316700) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 860268902083624972) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 666609714691473420) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3309875) (lf 115454224236580) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 7895963147455695224848) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 9150548926545760272430) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177957) (lf 122606686961702) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 3514795) (lf 9002956955159259398182) (lf 11476770955)) (node (lf 12550791339) (lf 1134992876326060056) (lf 12550791339) (lf 12550791339)) (node (lf 6241820693) (lf 8265096213702441074752) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028053) (lf 1004413779926663224) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 909828284765143096) (lf 1543675923)) (node (lf 134152768077972) (lf 1117024657037197336) (lf 134152768077972) (lf 134152768077972)) (node (lf 53332555816989) (lf 9150566962934502342742) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 7231754255613330292744) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 14228414548) (lf 12550627475) (lf 12550627475)) (node (lf 1423172670715281436) (lf 8264979106917989695528) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990851) (lf 1098983321835044876) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 765693303332306964) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 5369200676) (lf 13221601413)) (node (lf 1315073083908046852) (lf 7084369458605781860368) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 113813078204559) (lf 117659958689846) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1062954526560845862) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940485) (lf 3178869) (lf 891813885987192880) (lf 9731940485)) (node (lf 1433647) (lf 1008901980485435416) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 119860592590926) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 909834883244310596) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 11274616867) (lf 107757508788284) (lf 14161240211)) (node (lf 135801968418967) (lf 7822257242551085383708) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709890928797) (lf 1004379691844468744) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007735) (lf 6789149491433807593480) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 1008919577168183374) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 136350717116456) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 891817739512496148) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 882786895388868628) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 7453250308979743342630) (lf 13355901063)) (node (lf 100617059360903) (lf 116557896908816) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 8265006138411358617658) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 107764957872176) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 3383707) (lf 909834881834975280) (lf 11745222795)) (node (lf 62125695688745) (lf 954868679756480536) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553853078) (lf 123159932829786) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130805) (lf 909835982755938374) (lf 16712130805) (lf 16712130805))) (node (node (lf 117108525670533) (lf 13087719478) (lf 9003074065242245660740) (lf 117108525670533)) (node (lf 66524279021593) (lf 131951865233436) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 105012487749640) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 7231952413996934955016) (lf 2023647) (lf 2023647))) (node (node (lf 990878240020267148) (lf 1080987068958376032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 9298167911833444024360) (lf 1613893) (lf 1613893)) (node (lf 16712081637) (lf 122606955348004) (lf 16712081637) (lf 16712081637)) (node (lf 3440925) (lf 990873288056471572) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 909818389160312868) (lf 1204357)) (node (lf 1564815) (lf 7084252365015470014480) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 119858445107246) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 122609640030244) (lf 16846250187) (lf 16846250187))) (node (node (lf 11342585993) (lf 3359067) (lf 91264834306086) (lf 11342585993)) (node (lf 10920724719606218129416) (lf 9150593946049359642640) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 6241820755) (lf 116561118134336) (lf 6241820755) (lf 6241820755)) (node (lf 13724936103172250681444) (lf 882810542271004722) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82209907429036952849072140) (lf 1335320) (lf 1098976173398392882) (lf 82209907429036952849072140)) (node (lf 16308986035) (lf 963886874261880856) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 9150593980134220103758) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 1062964968028889170) (lf 16846119099) (lf 16846119099))) (node (node (lf 3825410057) (lf 963875884313002048) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550600218) (lf 95668786282536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 122604942032908) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 828739301008605196) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 97861903990820) (lf 2483101701)) (node (lf 15100813469) (lf 9297915697060171284496) (lf 15100813469) (lf 15100813469)) (node (lf 129207314768011) (lf 9298239972726016966702) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 1004403883113906214) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3342691) (lf 93463857463338) (lf 13624500363)) (node (lf 15772115115) (lf 864783491727163416) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045637) (lf 8265105220901695832128) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114389) (lf 990896933730746424) (lf 16712114389) (lf 16712114389))) (node (node (lf 3422740499) (lf 13087506460) (lf 1098979471933276216) (lf 3422740499)) (node (lf 31339772796967) (lf 92369446043676) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 9150666042126304673878) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 7231790284410349322248) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 14631067738) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 7822284270745919422504) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 122605478903828) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 909808493555646484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 107757508788260) (lf 1543577607)) (node (lf 1368103) (lf 7084387473004291375120) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 138550679928886) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 882810541734133802) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 3342709) (lf 990893079265738800) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 12214255640) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1098999269653364884) (lf 138552290541646) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880279) (lf 945863686705791044) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 981877088682983464) (lf 1098986069003108412) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 105563585773596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008927827197329564) (lf 105012487553032) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 974943) (lf 765686706665242632) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736230924) (lf 1008922877850550356) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140750441922744) (lf 8855364989270316662824) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892551) (lf 945837291984273428) (lf 1892551) (lf 1892551)) (node (lf 3195157) (lf 1098959680723877908) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13745036271623) (lf 3293515) (lf 882796790993518630) (lf 13745036271623)) (node (lf 8486285992611741450374) (lf 131951059927056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410953392339) (lf 113262180548666) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896947) (lf 122609103093808) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892968591) (lf 3539327) (lf 1098986069003108400) (lf 13892968591)) (node (lf 35737416572945) (lf 1116998268757737496) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839167513) (lf 131956428636256) (lf 5839167513) (lf 5839167513)) (node (lf 141303956283577) (lf 990900776048754758) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 1008906383028650038) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 9150512887853136592924) (lf 106115288719529) (lf 106115288719529)) (node (lf 8657838161) (lf 1004411577682149384) (lf 8657838161) (lf 8657838161)) (node (lf 9445859000902036996286) (lf 74772159889416) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 1117024659922944112) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 100067235512366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876137) (lf 122607492284452) (lf 1876137) (lf 1876137)) (node (lf 3440927) (lf 882786896194338836) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 93463857414180) (lf 1204359)) (node (lf 2214830105) (lf 9150287701274697891856) (lf 2214830105) (lf 2214830105)) (node (lf 13356277897) (lf 138550143057966) (lf 13356277897) (lf 13356277897)) (node (lf 1941613) (lf 129749620613156) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3490139) (lf 882796791798988838) (lf 1812045835)) (node (lf 12416524425) (lf 864776894657298456) (lf 12416524425) (lf 12416524425)) (node (lf 51132995625029) (lf 131954281152576) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250566740) (lf 122607492530226) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88520417976457) (lf 117658683621400) (lf 9002920932959310135346) (lf 88520417976457)) (node (lf 133603213598867) (lf 1008923970718318616) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675210) (lf 9150548947436481200212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889492541) (lf 1062970471157170268) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6107144219) (lf 1080969474624847936) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 9150368779262130241576) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 860288693293219852) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 990868890009862156) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 891813885987192868) (lf 4630618117)) (node (lf 1008911880453062800) (lf 95667175669776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1053962173196812426) (lf 9150422830154240180278) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927727) (lf 891817740720455718) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559941) (lf 3260781) (lf 882798990822244394) (lf 15944059559941)) (node (lf 8633913991695749628042) (lf 963862685005709336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785989) (lf 8855446067257749012544) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547861) (lf 107764957872188) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 8117450199120411656248) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 7084333436405832597532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839492374438441861204) (lf 9298167939321234718810) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 747672307484622856) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537051025429) (lf 16107462768) (lf 33537051025429) (lf 33537051025429)) (node (lf 516143) (lf 9150449844055423057960) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 81370236190740) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 747678906030800916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 115454224498724) (lf 4765048839)) (node (lf 56628540203047) (lf 7600923328666862616592) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192783) (lf 8855446061760190873654) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242064) (lf 1004423674591936554) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301739535) (lf 3539321) (lf 108856349261872) (lf 5301739535)) (node (lf 131403384971431) (lf 1116992771199516696) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 131955623329876) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 990899676537126980) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046451145187346) (lf 864786796906020910) (lf 1062970465587003452) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 8855301932278463594524) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266232471708) (lf 1004393985495842824) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105583) (lf 882780298319101960) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 1008923977362178134) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 9150539916047970631720) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1062954525352886292) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 7231952420594004721684) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79790579942186610048679940) (lf 3178833) (lf 990883183661023270) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 8855364976076177129488) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410819158163) (lf 131953878499386) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 115461539381296) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854093) (lf 10939924496) (lf 111056043720752) (lf 26939175854093)) (node (lf 11215908654132681310224) (lf 14362001432) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120967253) (lf 138554572243056) (lf 8120967253) (lf 8120967253)) (node (lf 2056315) (lf 1099000917913403462) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 864793393975787578) (lf 5838921751) (lf 5838921751)) (node (lf 16711622825) (lf 9150539909450900865052) (lf 16711622825) (lf 16711622825)) (node (lf 123709958095008) (lf 1004418174752014344) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067553) (lf 882780299124572168) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 819734300642705424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026937276495052932) (lf 7822257252446690033710) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117024664420122792) (lf 107764957872164) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3178789) (lf 9002902902068126203924) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 8117513229723985657876) (lf 286725)) (node (lf 1826977) (lf 963849490866044944) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 8265006131814288850990) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 111063492804644) (lf 7181262891) (lf 7181262891))) (node (node (lf 9740061028098951421956) (lf 3227987) (lf 9002812839971183280166) (lf 9740061028098951421956)) (node (lf 31338833174537) (lf 8043744265628499492880) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361344659) (lf 9298113878533520130106) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 129749620613168) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 85766403489816) (lf 134148203872304) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 16912449560) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1549291054145634328) (lf 9150539936938691559502) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599019) (lf 122609640030288) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232307) (lf 9298140883638609985564) (lf 67624059232307) (lf 67624059232307)) (node (lf 876645) (lf 1098983321566609416) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 1098953083654373384) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3162419) (lf 108856349163556) (lf 1597579)) (node (lf 4362346521) (lf 92368640737296) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519692063694914) (lf 9150539919346505515054) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868452) (lf 860280998456541222) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5033517067) (lf 3408225) (lf 8707773021182350671910) (lf 5033517067)) (node (lf 10994736881380318601250) (lf 1008892084880637976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327135158293) (lf 9150512907644345892928) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 1004410481391730744) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662170760) (lf 136350381572120) (lf 9003074055346641010738) (lf 87970662170760)) (node (lf 16443187349) (lf 1080987063388209176) (lf 16443187349) (lf 16443187349)) (node (lf 1810525) (lf 9298167936022699835476) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 1099008066416705644) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 1135012667535679552) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311931) (lf 7084387486198430908456) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1004418175020449804) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 882782498147827724) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1062950674377408548) (lf 10000343173)) (node (lf 1368227) (lf 8264925050528321617936) (lf 1368227) (lf 1368227)) (node (lf 61028197556239) (lf 9150449851752004452406) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194287) (lf 1004418176765280294) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 3482023) (lf 1098976173398310960) (lf 9731940491)) (node (lf 15839084684) (lf 864786790262095896) (lf 15839084684) (lf 15839084684)) (node (lf 134704470319253) (lf 9298276011418640646208) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896951) (lf 891820491177246788) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 819747502097350696) (lf 8707854095871248138296) (lf 12013723795)) (node (lf 101717107859607) (lf 100066027552796) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733455517) (lf 105014501302310) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609204256988) (lf 74772159692808) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51131384569877) (lf 16644595832) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 119858042454056) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 105013293056020) (lf 1876165) (lf 1876165)) (node (lf 3326221) (lf 765693305882492948) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 1099008059235991588) (lf 11208351879)) (node (lf 127005338443943) (lf 9150449830861283524624) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513262256791076880) (lf 7600923351756606799930) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13577380161132188794928) (lf 122607492284464) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 9731956871) (lf 3416479) (lf 129749620326448) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 1135009369000722456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553951430) (lf 131955757547606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034805) (lf 1098986074036666436) (lf 8658034805) (lf 8658034805))) (node (node (lf 117108525670547) (lf 864791194952532022) (lf 8117513256112264724548) (lf 117108525670547)) (node (lf 35737953443865) (lf 117658213859356) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 860288693024784392) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 1098953083654111240) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 1008926176385433690) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 8265123222106065813544) (lf 1630403) (lf 1630403)) (node (lf 2040039) (lf 105014500835364) (lf 2040039) (lf 2040039)) (node (lf 3277083) (lf 909808493555843092) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375401) (lf 828753594659684388) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 1116971880478343184) (lf 1826971) (lf 1826971)) (node (lf 13893165191) (lf 113261375242286) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 14965932068) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454789) (lf 3178841) (lf 828753596270444582) (lf 92918464454789)) (node (lf 31339370061833) (lf 9298122862643030704144) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929206032956583854226) (lf 9298239979323086733370) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 860288695843356722) (lf 2007157) (lf 2007157))) (node (node (lf 82208726765350394861289480) (lf 105564055535640) (lf 1098999263142838320) (lf 82208726765350394861289480)) (node (lf 12282388627) (lf 1008919572671741976) (lf 12282388627) (lf 12282388627)) (node (lf 104575551798932480008470554) (lf 9298122896727891165262) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 990907379560972370) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 13087801408) (lf 31337759285257) (lf 31337759285257)) (node (lf 94902964506261946789871642) (lf 9298275991627431346204) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942183) (lf 1004384090159480844) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 76969035464716) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3326259) (lf 120952453464100) (lf 1089541)) (node (lf 6510092321) (lf 8264898028930557345808) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 8855446057362144362542) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 860285396503117862) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624254603) (lf 3539297) (lf 828755793683021866) (lf 13624254603)) (node (lf 11745452171) (lf 783718697226534936) (lf 11745452171) (lf 11745452171)) (node (lf 7852433477) (lf 8855392024062220468288) (lf 7852433477) (lf 7852433477)) (node (lf 16980582645) (lf 122607895183416) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 837759151358033948) (lf 945857082320977976) (lf 1812111379)) (node (lf 16376021140) (lf 1135043453861691416) (lf 16376021140) (lf 16376021140)) (node (lf 68725718605909) (lf 8855446079352376918102) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245805) (lf 666607514057605128) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 14228676692) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656265465914) (lf 8855274917277769089064) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990819) (lf 1099000914021089292) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 81367081975828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 120952453562404) (lf 13221666949)) (node (lf 1315106069458231330) (lf 100065222246416) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405532717199) (lf 123157516910646) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 1098983323579875366) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279629) (lf 3228021) (lf 909828284765110320) (lf 10537279629)) (node (lf 26941189349415) (lf 1080959575597105176) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470204565) (lf 123159127523406) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 1004413780731969604) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 11275624488) (lf 945863679390810172) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 8264979100320919928860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 860268901815189512) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 7231871349203642138632) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 1080977171206242382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288176160) (lf 138549740404776) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6912794663) (lf 1004413777510744084) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 81369229557780) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 801731996492890150) (lf 13356032135)) (node (lf 127005875364007) (lf 117657408552976) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 8855301948771138011194) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 107758515421232) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3408255) (lf 107757508788272) (lf 13892706443)) (node (lf 35737416622097) (lf 963875879145439256) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 1004413780866187334) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295474325) (lf 927841589735833654) (lf 1098999263142838352) (lf 14295474325)) (node (lf 12953526455) (lf 136349911810076) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 882810539452432392) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 828737103596027912) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489035404) (lf 1117015863829921888) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459221260487139394) (lf 9150666016837537234984) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1974501) (lf 12818186276) (lf 1974501) (lf 1974501)) (node (lf 3490077) (lf 1062930883168141332) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 91264834125860) (lf 1335429)) (node (lf 1826959) (lf 85771570872336) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 123156980039726) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 120959097602084) (lf 16846250155) (lf 16846250155))) (node (node (lf 756683911430455428) (lf 3391835) (lf 990883183661121574) (lf 756683911430455428)) (node (lf 101716168335497) (lf 9150666003643397701648) (lf 101716168335497) (lf 101716168335497)) (node (lf 5704933445) (lf 117660629778496) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172250681428) (lf 1004410480989077554) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 82209907429036952849072136) (lf 548888) (lf 882803388868755506) (lf 82209907429036952849072136)) (node (lf 16308920467) (lf 1008922871206674456) (lf 16308920467) (lf 16308920467)) (node (lf 138003542139091) (lf 9298276019115222040654) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 1062972121699680338) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 963877535526600768) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 7822203205952626606120) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 860278797688422412) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 76969840869388) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 1098976173398310948) (lf 4630585349)) (node (lf 12953329809) (lf 6715398548333900709904) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173398212802) (lf 7084387493895012302902) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 105014501015590) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 1098971775351783466) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 11274616856) (lf 15771984011) (lf 15771984011)) (node (lf 51132995510293) (lf 8855401031261475225664) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 1062972119954849848) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570224147) (lf 963877533110681628) (lf 7305793459875714990136) (lf 5570224147)) (node (lf 30239992635415) (lf 8855193845887406506012) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555767837) (lf 9298276023513268551766) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 666607517010395144) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618171440365453450) (lf 14631329882) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 7896071247040891846696) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 860278798225293332) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 81369229459476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 1062957271447273508) (lf 2617319431)) (node (lf 30239724216359) (lf 102264245534736) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 9150539923744552026166) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946257) (lf 1004410480452206634) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1140973579) (lf 3252619) (lf 1062950674377408560) (lf 1140973579)) (node (lf 91277957943850287122169870) (lf 954863182198259736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098995421161226388) (lf 117661971955796) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 945863680263340100) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496389) (lf 1008898686447255592) (lf 990902974870536252) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 7600923335263932383260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976811344028) (lf 74773166325768) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138689183988937637950) (lf 765686708812726280) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 1080980469741125716) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 7896161319033439420456) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892519) (lf 1004418175557320724) (lf 1892519) (lf 1892519)) (node (lf 3277077) (lf 801722102901522452) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541129293831) (lf 3342667) (lf 891803990382477350) (lf 22541129293831)) (node (lf 8486322021408760414342) (lf 136349106503696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092925651) (lf 116560715481146) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332403) (lf 12818448432) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 108857020432432) (lf 7600842263877932630150)) (node (lf 62126769446953) (lf 1135012667535654936) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967255) (lf 136354475212896) (lf 8120967255) (lf 8120967255)) (node (lf 16712114361) (lf 1004423676470984774) (lf 16712114361) (lf 16712114361))) (node (node (lf 3691192343) (lf 1080963977066709046) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297257) (lf 7896161312436369653788) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510223393) (lf 909801897895477256) (lf 6510223393) (lf 6510223393)) (node (lf 2105473) (lf 990866690986704904) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 702640708586242064) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 8855256906177794457646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2040049) (lf 105015708942372) (lf 2040049) (lf 2040049)) (node (lf 3473695) (lf 7748515297854340235284) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 97859890708516) (lf 1335431)) (node (lf 2214830097) (lf 9297861653864642740240) (lf 2214830097) (lf 2214830097)) (node (lf 1630345) (lf 9150512897748741242926) (lf 1630345) (lf 1630345)) (node (lf 13429788193594314408036) (lf 129757338239012) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3539291) (lf 7748515307749944885286) (lf 2885787659)) (node (lf 101166412513416) (lf 10469212184) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045651) (lf 136352327729216) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 1004418177570586674) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720655664502898824) (lf 117660831105048) (lf 945853783786258482) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 1080981565829988376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 8265123246295321624660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1062972122370768988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 1080971125838446656) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078618) (lf 7084369471799921393704) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 1004403881369075724) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 1062926485121531916) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 909828284765110308) (lf 2483200005)) (node (lf 303139) (lf 7600842263873569800208) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 105565330604086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 909832139229970470) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 828760191729549360) (lf 9887580933094851559428)) (node (lf 15906201741) (lf 1008898681950502936) (lf 15906201741) (lf 15906201741)) (node (lf 134705007206611) (lf 9150593972437638709312) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513108) (lf 12818448444) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 1008913529384468508) (lf 8707746009480191049784) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 95667980976156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890978005) (lf 9150666047623862812768) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606975724) (lf 74770012209160) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18143888187405) (lf 16107724912) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 9298023796645367906344) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 860285395295158292) (lf 7852564517) (lf 7852564517)) (node (lf 3195149) (lf 7231871355800711905300) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 120952453726244) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 7822284257551779889168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412305) (lf 9150593966940080570422) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323242032) (lf 1062942977796333610) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 3154239499) (lf 3187075) (lf 111055640952880) (lf 3154239499)) (node (lf 855780147877691534) (lf 864793387331960856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839151175) (lf 136353669906516) (lf 5839151175) (lf 5839151175)) (node (lf 9150697582724241866934) (lf 1004423676336767044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981044251920580612) (lf 11677319203) (lf 909834882237677636) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 9150449837458353291292) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 74771018940424) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 909801896485978120) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682645) (lf 1080981569252753494) (lf 121506840682645) (lf 121506840682645)) (node (lf 581699) (lf 9298113868637915480104) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1062930883168428052) (lf 16577781927) (lf 16577781927)) (node (lf 3408153) (lf 828743700665794580) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9739988966106397196292) (lf 3211601) (lf 1062940778772693030) (lf 9739988966106397196292)) (node (lf 31338833174565) (lf 7896161305839299887120) (lf 31338833174565) (lf 31338833174565)) (node (lf 133604958691475) (lf 136351925076026) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662547) (lf 122609640030256) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 13087408144) (lf 1098989367538040880) (lf 44531361898509)) (node (lf 11216124835161333678120) (lf 14630469656) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6510256153) (lf 138555109113976) (lf 6510256153) (lf 6510256153)) (node (lf 8389615707) (lf 1004418179181199434) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 12483584058) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184553) (lf 9298113862040845713436) (lf 136902151184553) (lf 136902151184553)) (node (lf 1153045214564941984) (lf 990866691188293640) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 7748515291257270468616) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 864770297587499024) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 107758515421220) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 909808493958610964) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p36709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73a965c4a722cd1fc642a87f0a5931c2c1ce4b9f89fa13cc5f04b1d8a0213f42798b1c8c87190c32085b291b3236c46c436386c62e7c55a835f15612e7e1b58365173d0d8e1b6836306d22b4a963c5d70bf94b160318047012d4b0e0948856a5833fec24d9168a57f402c8b584a522e12e961ee804102be49ec1fa448d8d16123256ecba515b94af60d380c903c942b63c7862f0e7d42862b686d9082213b27e1cfc3215a129485052bba1ea3f54252910a891b053c24652b98f1e47ec95485b2a56f0fa430c85b2988f168c0108276873f0f041cf481d8c06027c2c982a9116a211c40e4ba5988e0d9c1ae8ba4988f2ef41b08c4695bb2b74561835b15e94ad60a2848ea56700640108096a5634aa495552af808e05cc956c01d012d4aae0318276891315ac2b68488a553177c2ed8774a54f0ab41ce4309848a0c22952c2f318154a8e1f5814509194a86385839ea53f327c5b783a518fd47ee3c791fa87af1e4c1eb529d87d612323dcc8a30f714a6e87d90ff0886441a94cc2470bae09ca432c0db077618e43c384632422199440fc865103d4a5e06d82d887430f041d0529587821c2c1d05293835207aa948c231019e0492172c3c505c94a3e1df823307a54a36170928b8c9e192c2d9450989be14221f8c3dd07e14a26121809f0555160e3cd85829e533ca47ac81071f293ca6084810d1e514a1e7e481911eb14a163bd87288f5f0f8430387af25014a0e01e83f6a503090c05382aa87ef16e41fb527f8b72180c1ee8243013e00f4155881507ed217e451885ea4fb04cc01f84a7238646fc0af47d991461f6293dc8610fb7211c3ed51918bc2464293cc5c30bae489293bc3bf0f3e07ba93ac7930e8549ce23187870c7249c6454926f918e2314332526d8c720ef417980db05ad49ae0748124a4d31e4c1ec52678efe0f32932c5610f0e118c2bc5263846e0f623a3c0cf01921d1c033802ca4c30f742dc83f2a4bf16dc3908624a4bb21c43fe525b8ce612cc098815f0612496609487d2a4af48943c68774a4ab0f9c2b7856d0831494e11c9220a4a31e7c8b6524f832a06447ee524d8de21be43ba524b832212cc0af5249814e0aa2413c2af056210f2094c8df104d048e09482030245491e0c88fcca48b0bb417b8a3aa2db15a411d8582a0af415c2df85bb22d9415e82b85b720b1404e14582852025490e812828120e949062d9869f0c6548fe0a78490867f0eec19f523d8f6a216291dc4f109f22bea900c3b7240148e601b83f2a46f0f9c03480f5083148d61a19190a46700b48cc831b06a548c60578438a45f06ac0d38438a45b118c22e8a6aa45723b440f52299f5e0a047dd5227914e1fae47387eaa44b1c1c38285b2a44708dc910c0e9024d487e815907b05023d8290ec6110ca509d61238274a43702bc21d5191848e464290cc615087610dc012870d0b650f6e1df83daa42f171437b85fca42b07dc08a52138c720bb433252118c72095c16c44578ade03d422b520f815e10f2906c70d08f61482905c5490e8948260748122a40f158411792010af2481642888ab915a22aa901c237024d480611783d083f70eec12b863905b207ec1a051ff8e0606841c951fd87821c4c8fdc6410ee947e62b4854d0afd47de2b583c10e2a1dd20f7c23b07b507b60f681ff03dd47d625d813102c147ce1b38361187d47c62e7805d081147be14091eda30647ae04091e98ffe1ed647087b4a3cf191c33651e584721e7c8d951e38f1e1cf28f0d1830c46477e45d8800a3bb00c408380c0a3b71e9442b51d9847e00ec12951d7837205828eac23f04a5474e3018620a3a30fcc31291cf90b622ee46b88baa3971c8434d4815a39620523d5c7ab11a21a6a8e6c6dd030e0d4a437c86f2397237c42b4251807a090c2e08250a39316f402084bb07ed471e33586690ee94716253813302c1470e2df8252a3831b740c384eaa37f200c3ebc8bf0fad1ef643788df0f7946f637686f30ee946ee322866ca373080c10082e50ed60d528dbc64705c946d63848520a36715a42c151b1815e183421d856f08b21d743b286690e8218ca8d7c3e9235d189e2eb8299068e01ac13b46238c4e161c31151af8c3202d421d51ad8e260e728d5c5b30ca619f43ba51a9828204fc10c44578ca2115a171c3c505c545f62b7865108b51d1e0eb81dd0192086409f917c8e8b1d143ac8746a2fb091c069802d03ae07748be51a78ade115a435c8a310d5469620d90f6a3471d5c33288eb10cb23b4460486391be21ba3d2c7a510c5001e003800510c921d61f2887490e3237c40a47a98f5221c2444c7ab111121961c28673061520ae3d5882a8f531ea443247af88561ebc40d51a18ef6199243ac5cd099e0ff216fc3c505bd1ebe3d788749013237c404519f9052205e46b8816a33b22a43e6c8c70f99466e0c08185005946660c1817f0059465e2b580eb01ce00b423e85210a3e185421d43d9877e0f628cac709035614828c9c5c30cd94646037827691c720e447688e2879f0edc1e740898112023c016518f8ec21d7415782e2a31b13fc27e84f11641462e5828cf709f233a28c4c1a7035610f28c3c203041607aa8c2c4b5093a45128c1c23f04a146063b0875905660e828bfc06722fb01ac10c517b85e20bec5255179809a0ff28bbc4970952401a8bac3dd09620fc28b9c22f0799) (ReplayFast.packedGroup 6 0x4cbe2eb8274a65b08d48d9532b8356148a994c20b02414c9e0ce85330a271bfc2895325836a1c54291532388161152990c159039d4c7e20584590e931dac2764667872a0a8417146618cce1d24330531d84424c6e3c483cea6331f3c428531781d20b8a98ac54f26054c4e3c583cea62303a497e530f8f160f3c902d2050af14c3642988caa6171e8c42b530984721602983c7eb0fbd4c1611c91b2a60708d42c053018c6e199297fc5791156232297ec64705c54bee32882e2a5f318fc16c52bba13e4aea97bcf5d095e3d9a3e8c1170fa2199297ac88910b9236e44288daa5e71bfc28852f18e5622fc45352efa4ca467408b52e58f622292970c23307b54b0602f806104311fde3d687f6a5731754958c5c30bf94a9e0fe88b2a52f045433187d18fa2232a946c64508b149f600d8096a4f316f497052678b864b1a92dc41b09d9492e20584eca493037408b5245a04a16f4819524381da0b7a920c64705c148e642088aea4670a841ca52198e5216dc39551b18b8646c2908c24725711d1e0258746a32f03948cb481d84862072903c3c3246547ee2e49240a3a30f748e851f5848e4b928f7c3c52519472e12392b0848b091492d41fb85da07ea8e1c03523dd46e684f92c090cb0be44325013a026490a8bac033249545ce2df91ca95bb0bb490848f5876e481a2bfc5690afd1c1e38391fa8f5f029c3d748f3877a4a5a478c3c5254d0d8e1b18adc91df0be492248ed848e49e2475c3b724cd239e11f927c87ef0f741fb48e587ba48e2470c6072491237e3ce866c904f0fa441348d7840a46e20f7c79b03dd231e01f91c2915b16fc8ea48a387d2486244ec04123e90c1e1228306849b08fc12643d1876e0f4216bc3bd05ad0a9e12182a68557090c15542a984860aa22bcc5610af1100e1ef840288130f7c204434187760d02130c24104c1097e120825e85b30ef416c42d5877a0b52215c3e108550cf61dd833c86770eec19d439187720e42127c23f049d0a9612182a4861709141854855876e45ca1e6c3b707990f2e1db83ca87e70f741f94471808245d21f7c3dd07dd0f8e1f18470880b0f7c202440787be101a237c3e308dd143e2b1850e8a27158c28947f390aa1fca429c85510a5210642a8840906f215441b47d190aa1f420fec8ad03f91fbe45687ee90f722b443d4847915a22723e7c8ad0f9d1f9645687e4801f211c0074845908e2112412c8471049201e42388068f8f211c3e347bb908e1eea417c847105d1eb645187ac9127228c44947c591461f12445c8a31115231646388c490f3231c43c4821918e2082409c8c7102522fe47388e4912f239c44b483b91ce20ea3fdc8ed0ff51ec647687b0912b23b444a483991da20e2418c8ed1061068e45f81a291a322fc46848a1917e2282421c8bf1085220646b888090e7235c439482391ae208a3e0c8d70f812246470889090ff238443f459391be164a3d1c8df0f45221646f88848eaf23d43ab48b591de1d5a459c8f30ead22c647887568ff723ac3ab45939162164a3fcc8b50b251fde459859283fb1fe40fe47f58fee07f23f9c7fb03f91f9e3fa81fc8f631fcc0fe41a38fce068a007c7b1001d1eb63d6800e8f4f1e9c00747a38f46003a129c23f0b6e094a976c04f09960ff21c7c3b9071d0e4e1dc8392872b0ee41ca45118ac61442224c567089110a61f08428885b0f84216442787c2109a239c3e308e545de2589176a5b70f9496d52c987824b228dac56b2369160e2b4858287af0efc1eb52ab848e4aaa8bcc3e522f14ade12492b6a5430f0495052b587d64ad291ac5e1246949961169264a4031e2c90052818c0e4a02935c23724d548be1f4922ea4630fa4918523f8d1648fa907c3e9241d47261ee91c8a3b316ec8ec51f9846a47e28ffc3b923fd486e1f4921aa3e30f7c8f8520d8ad648328dbc3c5236d46b61e091aca32b15248ca42e1878a0b82173c3c505cd116e2b7845aa5b30fa48bc451d8ad614721fec3e507f910fe1f4843e88730fa421c443787d210da22ac56f08a9114e2b7845288b315bc22c435187860d421aac3c306a90d5e1e1835687470f041d1439d87820e721cdc3c1073509de123827684e7091c1394279848e09e2248c3eb0921122e1f5848a84e3091c13844ef8ada13ba276c56d09d913ae2b684ea869f0f0c1a7435387860d4a8c7c0ed231d0c7e125831e857b092415e441987ce106221dc3e9087510f61f4843c891f0fac24744e78ada139a274c56d09d10f561df83d487a70efc1e945258ad61492290c56b0a41147e2b5851e8a4715ac291518987d246222bec5690af915ee2b4857a8b0315a42c04c4787ce4b62244c3eb091116c62d88c46a5d708cc93451c18ada47028e6c3c32399189e1238626a5d3013c43a52e79f5e064479f48db919a1a623f0c8db0fc14b962eb8276a5c70b7c07880e9012d49ee0b0927b07e9204646d88109067236c41952e18d324b7e1fa885f11a53f0e0988ba49f7f3efc7e1480fa456203a96ec7d911a54b6e2e583fca5b301bc2f08418a5af092c3858705063d4b5607880ed00590fd61ee83f4a5a7168c01082748aff152c2bf4f9d9fa243940e18f9ca30306c48c0509f893212cc2578ff69f831c242a48740891b0fac2464fbf9f7e3f0425d909e9f7f129c2518fbea5a30f1407491b6a59f08841d292cd8336)) (q (ReplayFast.packedGroup 6 0x525e6f38e4d1ab600d4145824d1006234471b87690ec20efc14f832706fa393c39f867322e61c8457b8501198d525671b83c91c554b760af92dd0d31524e39f8721177d524604f80c2a91f0f041e285ff0c020af405a8e3ea513180c94447c18f822002a46c03f02be46fc8c1548b8cf204f41f154898ec21dbc37d5487a3aa1a64a42c8d11005520e2e6804980920ff2a40c6730d3151fe1458e2aa8fb19fc95a547b87860f140318270a7ef18e49fb547987721c043fd547790622122a3ac78904560bec9a1475790a61d5aa39c04328e30fbc9ad9182a8df092412382e0a8db1214277538b8d124e2a395c7010e5551ae01692d527a951a601f824ca8cf0b8c17282b104ce16caa32c58128c71d6c2765461a366517e10191a6a8bb020c8f49182a8b7015c01b8083247a0fc2a2cc1b50e2a1482a2bc78d0d5a1beaa2ac7970df5514e07280e70059513e2a694418f2e4c0a98cd31907a150fe0cd8701072550ce36d8356a7e31df42958578a74708b422f93a2a4d71b2c0be83408b6308dc07485b1287e0b8a873c53903a116c611b943924d64e540748249054202b4a1a944104aa4fc406780cd273a49441ec83d30eb60dbc2d8919119ee513c59590e7233650caa27cb6b18f6313c58083a926d250c4a25c8331079439e59584ed28653de68288f790516439a9f8d44b044606e411b943927e249ac15080b9272a4e74a0f944f160d5146347832ea89f4f64570544d965e23a4572544b846e50e49f8926b019e2a7aa24c23707a5511e29c88e8a88b17041fa543986f61e641ed53f18a0650e493582a10172033c9ce8b6f27e208a463f93d983360ea49ec48e9875223a29ecd3d926d150e611b943906de0f4aa21d199005a0c3c1a9544185ca50fe3ae83d8a87b0c4c1cf5439a4d650d4074823707b21d741729223077e1d7c02285b1049202b4031802d029246443cc875b272a140ca1c543b99aa117467e543989f2139c69b5437a33613b2a1ac23706f20f4aa19c4fb1a65349e29985311a4d50c61b28177285f1b141a0542d897e1492a15c4fb0a023462a14c3b90e0218dc3fd5427830e13baa12c52b1559508e281918a829305340a48218a84311d4273541f960e14e454f541d82d200b2a0dc17702f23132a0cccf71602140466d541786f21d741ed541583520792a09c2350a9a15f2a08c1a90741464e3ac870f0e26464c2d9540f88ba334aa06c65101ea1162a05c83b1095502604a8126a62708bc989540794ee33dc2318cfaa80b08ac9368789245621241e853d9a7b2074290ac21f0f9e1fbc90a5403a33a045294bc787045a4a5aa00c0f104da0b923f6c47509d504060cd83b9043e04040e580fd020a1f9c3f0819682031fb43f487e10f6204040cb53e58ca24f929ffc2df27fb08441ab53fb8f3e16029fcc6ff0e554fde1798662a7eb4f640e753f399ee4fc629c8b6ea7df05fc1a753ed90f222a29f5c18709d920de41b8756983f037406d8c1ea5e31df497853e9a5aa0b929f3c6350ccd4f9607a82e4a7c706a40f453e182fa1b2c95353df8eb21d74291820b234d4f761ba83db27a31d6c3ae93d0a7b71fc40e853d98fde20fa474c19b0e0223a40e853d78fe21ca29eac2af05c54f4e1058522a79b098c17082df0ed64f329e8c263279f0b949e6c21106a94f2e23a91c0a793204414953c7855a4bee07a92faa78703043e38860a30f07b48c381eb278604829e2c7690e854d9611a9364a787011c0459396a78308d42c153bf809a4b6a9dec713056a0e829c6c3c127194b0602392c100594eee02393b9a582025a84bcf77212e0a0482753b78416049a9dac2390b054ece317866c89c3211c0ce86ff03fa138428853b1881e115284ccf7921320a0482853af8356150c0f5530f845e4c3a9d6c1b5073d4eae11c879123654ea60ac81cca74f0f3c0e893a58fde21429d1c0dd02294e869ad83f4a52f18dc06e9296a73f080c8d9539da6e60ab41ec81ff04064db29cdc76526754e663ce9262a62b1e4498a536783364d9a9cbc1a5034e00b29b3c3a926cd4e5611b9268a72706940b381e8a7231d6c3b18742a71f1b543ba538d8e1e0e7c9c5c6850ee94e2611993878f3a0f6216bc63f05ad4dbe0d4936ea70b185c15e53838e260e829c0c7090a821d0a9bfc0db0c724a5a9bec2ad2676082c94a537b83360e940e8537987561dfc1e748b7843e4dd41d488b6a6ef036c1778114a6eb14e43be8578a6e70ab43ac875d07424dc6105933aa4e70bcc939536f855a4db699d936b8eca0e829b4c19b26cf1c041ca53658f3616029b1c77f26c30f3c395935f917e212a9aec26306aa08448db466781aa07dc333535b900e21829acd22b0f91023e04780cd02454d5e8cc8354a6ab025409153538e2a14929a8c25506814d3e31685b2a69b0334063802ca697149429184750ab922de380819b077214e43be82230ac2229445388390fd622fc1ca8393039e074439587292432027c30186730262188445b88710252164c15483090d9218f43fd534988c60bec987534785de036c9a153458096034a9a1c3cf2632045299fc70f267d4d060738126a67f06b418e83a2a67318e41789338a67b03a499dc2ad05c54ce698e930d0cc523a639587f18fe223a299bc0eb024d4cd60d0870307294cce0749290a66310342d952f1a5e215e290ad21503a1) (q (ReplayFast.packedGroup 6 0x52e68c58ce528462bf2a5bd18b15fa140c67254a98c0e10aaa4ac04929525252a5ac01107f952ce17d82f3180152b658294a5a94a314aa55cdd309be3732a54c761040a46cc1e183c5253217ec8c554a794b628f41788a74a31713748c584f709f62c02a52c35d06ca327aa4ac0491bce084c1e1876f078a0efc2768c97189a4a642eb827900222bf41fe822706ba17eca4a8ce8a947168418f549587861dbc0248de7042613b462683bf192e1d8410287852862140c4188ce5109215fc8fc83cd19d60eac5b34d2b8a0634aa724c4090b1e0f8a722c88910d1390e2df9182951313ec2818a88952b2a3450784f9152938f62b380e303f927f64fe835f13fd38e63dc8e378322020a3d6c7ad1009379e1e183c51b6f1784037827881bf18349074049809236dc06f8e390ec2081471b85811c86013c72482130ede379c1fe84c51c8a13ac2b98ce509be106c71e4de781be171c71c4d978036034a06fce371c9201246db80df1bce12d46cb4de79bce2d8602185c116c1520e40391d49c6f379c71b8e3928ff17040218e4fa3aa3936402885f07e538de0248d5b1b6d38ce3fe88051002218c3e288bb0856030423086209c5f4e940e74e2b832a020a6cbce4f064e52547194d5b8b8e4bb25b0d3a123a9038639d832a809301240708b6098e7145490740e180920384a538d5b1bce00fc63988050fb2056c02484b11c72269ca558d969ab7012424984b1032238e4a418d5a9c4f20143ec8d468093529c639880311a2379c01f88050fb20584a3f8e2b1c9e01247268e27100222ec06f8e3707561892715c0df1c561a6c1d58e368093379c01f94a70092392463988050fb2057c0b087fd0252037c1e0873b032638cc1918e371c5e0e941d5830b190e19e425f8e44a91f19bc185547f9bce00fca538c73100a1f640af85c11c721084a514c739bce00fc8ea85c11c721084a3f40499bce08fc0248e4f118e379ca53803f18e50126a538de7007e0124a3f8c73900a1f646398160a8ff356c6f3947f28d101266f3803f009238e42e0948f100a4752a47cde70b8200fc42f83f48093149c1098761040a1dbc2e680490986160472284eb083a38f472184df0ae633926a3c19302bd2d862598e4e947712ec1fa49a78b9a52a234ac80311a21a524c9c3c3078a0efc5f98365158d037e51d94a71bce00fc0a983bf01be16242da85c10b7e38e47278993134e05843e988851a8e523c5ac86bb16c1523e102820d03d12d867248761040a0efc5ac8b61098616047228b5b0a5611ca6a3c205041a0efca5484c903ca2d624d3c9931bce037c2df8e4f0b8238e451d83bf18e639242648c949327379c06f85bb1c9a16fc7278a3b1326269c39d8e4918e7071c71b49a78372124c3b08205134e39248d9855c934f0efc29d8ca09327379c06f85bf1c9e28ec0a985b50b8238e44c98205041a0794a5481e8932728ec1df948f153903862568e4881bf379c51d803f23aa2014a528e4f296652b43ec94a71bce00fc11f8d4707820ed41e183c5077e057c0b0821d01c232cc6348c031882264c357819b02ee32c406f943081c31f646f3803f294e05840af821d047e351c1e083b507860f141df86b50d76331c4d38c7318923034a18819b02ee037e41a81fd01c2037c3d654b39bce28ec01f91d5100a1f64a5383c1077e52b40b08e3729630ea463254ada94a393c2e28de7147600fc8ea88050fb2529c24984b11c72523c0ad9179295952be33f86bea91f0644258948ea95b365c51d94ab838638daa54c4c922f152967158de7147600fc8ea880311a220143ec84b3294938ae3398e2b1c5d529651d94a707860efca528c3ea94f04cc0988e45293a38baa52c6991bce00fc0af94a506ca38caa52cde7007e0f0c1df869902be1b841c0829d294706446ad54a18d32527e27d83e2a93b0f041e1949b829e1a2c18f54998c1a18caa49c5c722f138ae1e083c30cde19c418f814f1c8928ee6db8de707820f0c51d8e2f06420c940a18e331c9e0c7c2df866f1c56524c8ea880311a2525e3748698a927379c01a8043291f525c6ad4e2b87820f0c0a1831f0d16391419284991c9d389e301948f1c4d28ee6f394991c9a16ec71b8a3b0ed21d841e183c5077e38aca4d8327053a393c39f9493070219cc39086e1181a1a5416182ed119e523c45d861ea93738ac6f394991c9a16ec7198289049e200445d82c3291e188432d8e42a93338dc51d83051bce0f041e283bf29360afc3078d971c560af401d809900365264a4e88050f8a527c19580c303920ea4724873b1941527e0238215040a0a740928096a93b379c8ea824d0b7e0a2472783271c65526e71b949b1c4d000e00180050556467c185549b870a52661e083bf18c9525e2108e38947728ec7154e3f99860d946224a3b9bce356c01a8e371a8e0f0410a83b5040a0f0c1e283bf0516093440088231c7e365c08f8105144a29545268a3b06060a7c1c3863906fa27fc53386c528621e0441b4e3f9bce356c01a828b049a200c42187fd10e238dc10a82050096525c7138385075a4a040dc8e3f015e049c06954979c6e379c6ad80350516093440088bb07820f141df82bf015a393415e85bb291e167c2cb94972926526ca4c8ba6a9372efc30f86af0caa17f2a4cc3bf07521c9459981e31c91524e7268e370ed21d841df94931c9d) (ReplayFast.packedGroup 6 0x4e840244de387ea473c3104dd387860efc1c04dc387860efc1c0804304f651c26a7d49d1ba6389c6e183231bc6128c6dd8043009209f4a384a3b86060bfc6a78a3b1c4f52746e9804904fe010c8c1880510be125c1fa4a3b8092353c13f83030086460c402885f147612c46b18049008609fc71391829ac704ac6b14d87875230da6a7c30305fe53ac07c8043293a353ca5594ef1b0e12eca384d87864603e4a4e80491e3253b46c354ef80923ac46b394ed894a53b2a55cd4f00865274a558eb1094a51c2a55d49d0646084c3b082050ede0a7427584d7236652aa473c8e7230552ae2588bd717b213e455d4d4fa93a084c3b78dd31b860c8c6f184a329de353c14e84eb09ae2f5c20f94aaa9df52746e983231bc6128c07c804929db015ca6d54eb809209f46dd804904fa53ac74483231cd153ae024827d008652748ea884591ce39f2181c2ff293a01246d08ed51b9200fc422830311ce460ca50c27d1cd9239e33884a702661ff44028803110a1f6446883e302be13ec34c430381f200fc0248ee706463a9475e827f230620044118e6d1da20f241818ee129d2525472a43038cb60c0a422c03f293a3b54099804907820f0c736827d230620143ec88451caa02b4a7385a7063e005406981b909360582422c0491cda09f401f949d1daa460c40188d10ffa2214438813304820a8416788e11d96211425386712942239a422c0af07d239b4a4e824b0ed20f0410683c3078a0efc77385c50d020c8c75e82c3063e3a9406f860d002a0f2429085b301a62e4c39d85e90a8e1afa17fc049064a53442d38599064221146d08ea5009609fc12787fd100221c441194e71caa3af402482ff01f239b4a74c2cf07920bf217fce6d29ce395475e804904821d8416783c90586238417f8ecb0caa037c05786331f82034a9d0c27d04fe39a2422c321064a527418294e3108a010c9d088ac932701241e482cf13252116021804929ca211217fc2cf05fd539e1e083c52985539613f9470a9c712bc24b8f18a9c3201442f94df89620fd2a62c2cf1cd952561e083c50c1e530aa48c24f23bf477c3104003870a000a3d4c7a908553ae640d87c529213aa617982fb158d3a3e8f494689c9b19fc94e4de78266057a422ceb9064a3a3a03ec3c1078a5372024c04907860f14a4a9299053638e403e88451bce393402180371aa939361e183c525320a6c1df8e4d1bde38846fd83c91d52531460082f30bf23272a62c3c3078a4a6414d85d704f237ec1928df31aaa014c13d83c1077e02043dd886118ca23941c285b91bd60afc70d4ea99bde0f246aa8215040a0efc08f94e114b539362e083c3078a4a6413d8e4c9bcf38e41e183c5253209ec14d8de71d8e37f46b78035298a09326e6c5a70579211603e8e3907860f142eb827900a64a6413d829b108a37f46b78dc9006a063c04187b50ffe09326b1c1331d5121161e183c525320a6c2eb8279003a014c13d8de7108a17040218d631a9e3734a63d183298b20143dc8eb5832a531a6b1c0430b82460c40287d90f7212c40c9815f026204cc75480831ac53aa61e083c3293a0c7c3408f18908b0f0c1e29299053609ec6f38e031aaa36c401b818f298e1edc3eb83b30962057a1d9c131026637cca4e8e1080fb38e41e183c50bae09e400d805300224a6413d829b1bce0ecc03e85bd108a380c6aa8db1006e063c25d94c7247a0fd2422c845032a064c6a748458b7a010c8c1880510be1ee40418a3b1a9d01f66fe8d6f1cda37242df8035031e460c40287d90f7201f407c81051b42034c0dc88e702b63b54098949d1d290ece71c83c3078a175c13c801b00a6004494c827b053621146fe8d6f1cda16fc01a9183100a1ee41d98ea901f204146d081e301a50ece2df8d6f006a460c4018843100a1ee4736801b00a6004476d8eb5032a01f407c80d303720ecc75e4eb58b7e35bc01a9183100a1ee473680531b420414754c19500f9211634783c3078a175c13c801b00a6004494c827b05320a6c7548845096a128c75a8f0e908b16f4a62803707ea536c43080f9100e2114a6f918329c337bc0828d90a9bf034c0dc91831bf637bc70b83b387921c8c1d954c58b7a537a754c5bd07860f142eb8279003a006c0298011253209ec14c829b1d5253140f180d301f2536ca6fd4731aa9536e01b94daa98b16f4a628def1aaa364401b810529b70fd491e8080a98b16f4a394ea98b7a1a3c2518ea929b6010c8c188050f72531475a8d78a9bb0b2c160860f05795316195949d1b4a531473e54db9c223ad6a4e832a9d53124c0f181729c730f0c1e285d704f2006c0298011253209ec14c829b1bce37dc7528d670b82010c8c188050f72020475480f901a60f0c1e2929905320a6c6b38df7008609ec6f385c1230620143dc885f07ea3aa471c81e309523ad271cc3c3078a4a6414c829b1ace37dc02185c10bae09e4029827b1b8638e440291829d533aa47348d9d00b25312a6cc8330fcd535e2cf8632a9ab0cc4a68832aa9a7172435f85a70c6553461e083c3299f050c18f53f785e64fdc40f88f2a99b0bec1798c02a997172439d86bea99312c46d84fc389763f0aa63c059010553160828080a9470f041e183c504e209cc00e94a2a98702b415e54c1813e0302a5fc0431c9b39348c154bd87820f14a5dc619016a0af2a4ac5c72929)))) (q (q (ReplayFast.packedGroup 6 0x539c2cb85a7076504e64218359026201241da83850c0607041858307054e0aac38e871b0cea0cdc16782d305a2029445988bd03fa087409c43b1a92a172472a83851cda04c402483c1078a09f4167946917221ff41be8129291e1afa1d7cdc900920f04102820d078a1c5c1d78ee1292a1cec72a8edb03d20e140e394c516750ebe01f8d490b7647543fe8803100221c409488431176070472a94e70bfe18920e0c13100920ed41c28603054e0aac18583af07620c1c30f82d305a2029433a86770f12070419b92a68347010c2e08329065e4754402885f0346537c6df41a3808617048ea880111761ff4094887116c212c40d18db9292a539c6ee85ff0b2e169c312871707671bdc35f41a3870a068c15382a50b220eb6006830a83470ecc0244139870a210c1d682270efe0f44428884903fa1fec09c80a50dfe068a45ec3c1077e056c1d58ade87670b3c6dd42ff90a62372051c12b1bfa364417f8dfb1bee37cc0518db1064e38842de8673095e0ecc6f5949529ce386c2ff88ce905b234445e43b39bee0c9c71084af0ce616f46fd83850766001409e8e1100b60f041df87231c2e078c2608b4d075631a21d9c3850ce60c2c41688290252222c40b88cd0d361c843918e1b1c2e4a0470380df0a1614542398e10814737ec6f98153065e028c0dc8041026212c40b087d30fae04a442e83b31bd60e14185858907e9028e25880a291131e141e840a3826237ec02483c1078a0ecc6f58385014619e47088def059e2ff459d84bf038e385a417c61d0585028e6fd8131076637ac1c2804107ba012412083c107860f14185882d105220bc3ec8817014605849408e11038e381c70b8515097e037c9078c3b17fa386c2ff825d0b721fe21d9d49529ce386c2ff85b91111028e6fd8861111a11cc05183b307ee386a1d9c50b0e76037c70b850d1c0d028e02483c1078a0efc1fb8e1b292a37ac6f78385059e2ffc59d83ab17f1016e96f869a801f0904051805b001d0bfe6c882ff299237cc02483350765239e2cb85a70d7d0ece1d981e31bf60f041e183bf0b172d1c61f83a518710ece2548e1685ff37cc02483351b221da410682ff0b1216e42de8e1b1c42162c4738ad71b620ecc51d8e11099a04f470b85210612037c4168e07111614342394ad7826201040af92590611239ea4a8deb00920cd41e083c3077e0dac4738c368b1752546f5858b11cf0e146fd458b87820f0c61e86b518750bfe6f98049066a0f041e183bf05fe239c2c58c4118760dac62b8ad70d5e37ec1d38c5895af0d64195458b9be60bfc6d88049066a2b5c710858b1c222cf4706458b8ce6012419a813d0b152b5e0248335098e384409e8ad691cf36c4024833511ce04f47088e0d076628ec59ece2106b21d8410283c30ede130470b85810df61ba42b98c5e91cf36c4024833511ce388456b8a3a91cf012419a88e695af131c708867906124b0c1f74a3b87862b5a473c6730b170c2409488cd292d0ece1e184c715ad0bfe0a98359065104aea4e82ff0b1637f46c88e110256388419283231b6237dc6fd8d63094a0ecc6f588e71bde01241e083c5077e0b3c1e48bf918062cf41d486bb1819239e6d88041037249ea444c04107820efc1fa886110b61f6c45d81610c4a206e1d594b0876701041e083bf292a539c70d8def0bfe0f241fa886110b61f6c45d816129621892095c2ff293a162c6c88dfd076653446d883c107860c7c0958e11094619c440d86990082222442e83f4911301043eb8889108b527c0af481b8082128c96f43b3a93a384425186710b4e539c6f588e71c360ecc40d869b119a2214239850b241e381c05386071089206ea4e8e110946169ca738deb062e16b402483c1078a37bc1678dfb0e46385c40d80a71c0e037c51d83a707562ff42a38b3a94770f041e283bf17f2300c1d485471679206e02482cf07ba092c12083c1078a0efc40d8bf907522cf40f180c901a236c4016804102c2014c4c9c7a30fa5206e02482cf07920e9c1d58df7054a0c8440d8db10fb201040b0482587820f141df8c01074e2fea1d9c8e71c36527400683b31b620c846fb8dfb0b4e539c6f58e11094619c44128699132637ba412c8d5104a233402594e71bd601243b4820d108a181c70380af01be14840f180d301f237bc14194e8908b21c4a738deb0092211415448e78b4e539c6f58603293a384425186711bf6233e390869b119e22ec92f4845859e37ba2c5c2ff0b1616f46fe458b85fe52741e083c31bfa3884340831f064a04ac7088db1094a01042dc85890b16012412083231b22386c6fb94951bd6351c3e9888508e6142c06f8e07014e1e8c02b805d1aaa107c70142ffa93a012417f85c10b7e3b547738323064a3a946e4827f007e358ca3488050fb20c0e24d8d4685ff527402482ff0606010c51d88451b4a363425288e71b5a0c8ca728d9c91cf0c0c17f8a3b108a3634a4e8da50086239c024827d1b3121166a780491b861b844228e5904fa389c1918e889cb312c4a394845808652741e083c3097621148c1880510061f6446886990cde0c7c09591d7274121160218049048209f442288c69b87010ca4e80491b86124c25284b709763c6478785c50d020c8c35f8eb10e2e1cec13f91831e26200445d86250bfe180ca738e589b87370c7139472a743005401180d29c4f) (q (ReplayFast.packedGroup 6 0x3a4a7fc231024d53f611881e4a9f7010425d94f98ce649e2a7bc60123a153d60989270a9e716642ca8343102e007418f4747848e1d1a8cbc20b232d52462dd9490876719e41d9546ba8de51aaa33d28b28cd464e3b29192a84715c4a11537f85e64dfa9a1c22b2685481e2d69206a3a316e48e854e58daa5392a3dc03d07e54fde31c93f6a52f118494b50e78446439a99cc78926714d1e1159346a39751ec8e554f1895e53a2a4bc5d1292d2ca658e8b28a80708b4a0154ef8076460aa47c03f230528ee01c8a3a9c7b0ef471e4d278a5a349aa02c2fb28094dde1159376a69308b49a44add877a2b724c4c5c1131151f60c1948e9a93124c6a44675808619d2a36c6d528d950fe1d4943ea6f308849bc53af846a4eba9bac22326e915fe3c8857ea5070f7494148e1848623820f7c3bf03dd21563c58854a32b131ca3e49a58ad646524c4c04307e525060ff820b024924be4d2892f13120e944a0492f874e0eac49749a592fa26941d48930a9db005c00c8642a9d72f0422f8bc88553027c30182a8a9d316f41fa54e78a2a10f2a72c5af0b5a466c016841309d9461e1189186a7d71b749f554e18ba2174c3ba54df84660f62a5bc547296d0cfe362833ea9930ab461b54c58a864d929f6c0ad01520b8a224c57927da1122a5bc475295706ac29054a1846a15f2a4fc76b0eca1a3432154978c12170c2d9406980d20862a47c26906a951c61b9837d04e54636024828104fa358248fc56f01d6086248ec91d123e16ca698c2210456089c4fb49ef8dc252da4f0c9e109f227ba594d18d1652463427a8d30a857186405a85490879509e32485b2a84b1d948d3540385e6036c231940324c923d63c588f4a7f70374230863708914e9e11d93faa6f71a0435f4d49893612cc2588eeb1a923b629b4cd8f093612cc6d38f2d1b5d4d8611181cea65308849bd52c386be0d74594527b88863342731cf05087e398a938c673061149be44283e2a4bf137ca45525d97ae13dc5ec4b7b8cfe12425bccb7916f534166828d2308be2a0a703d3bf1c0d231e11f88c724ba2382244c56d0ad61222713c56d0ade389a92cd25d250138862b6856f1c410c0e0998302a4ab129c34c523fa90a460a918c03f02bd3aae0f185549abb15b42b78d75188e357271ac56d0ade3aac6238e34a3af015ca2e4dc19bae31046e051c38f4a47c2796c4bf1a913c4e02b91c29e1f132c6f14eb181720b1272cc4431a19392e0dc87170aad38ce26f8b0a9a9f13046a74e279bd2311c7024d478992351a710ce3b188e3b2270dc04f25b5385e7258c471ded14366a484971e21070628681c09c2315ac2b79230916323644584e0d8ad215ac39d85589bd7140ca154d47934e15a4103820f0ad64ba46a34d0d80ba173c20348418a063432244c48b091200742d092548cef06e46f5400f8ce61f6c2de83dd113a04c434d8699043a067433b830b061214cc28883a902ee226444f883310821fcca18800f26d134ae2b4856d0ad613ec6954e078ece1d7c2b4856b0e7e154a701c4c31a911eae3d5885c9bf7172c9764df38ad215ac2a9443f8ad615bc05a8619087d37ae38b85589407041c2218a029bc715ac2b78439086e004c2cb83fc9bbb11745814dad85f636b2393d35f0e4d371e2b6856b1881370e0b781e896570d4c1aa831104d616ca592c52b160d2a965528b2b164614e45924b2b8a5a14cc59542d781c60b5a6dfc56d14de15b42b78dbf08be332a6dfc5690ada33926dcc45d199536c62b6856f199536b63c48637045611846d2cd9107a136763c3846324e249926cdc78907953646937884e9b1b4d7c3944d638926125c6d38d4f8ada15ac62c4d498cfe12226a3c1e50aa931660a2848a98af369c6cd8c4187d648fa61ec56b0ade30ee30684368e5b1df43964b7996fe14ac5bc4c378e2a06d41d04bff87560ea456f4bfd8efe1bfc9b04b3d8c0216e46f146778cee1c041854aa5954a50945534a9583fe4ca2544ca89152921163ec888b1089097e02e825e9677175c40b4ad78142180471947c38fae1f0a51dc1c32389237657d850319b5233e11f88c6917b167c13a48b38c3210f204dc09b03f9210e05080c090530284300842a902f0d0c13b480b8e161cfa3fcc7630eb61c7635c873e8e371b74a134675807600d479643b3827a0c2c1d991d48c3f00fc1c2813105562064438882b0ffa0c2c2c491d48603097c18088231015161e97a83f488e709f48c143b58a2a4ad2153c043288904e605182a70272124c5b042a78272028c0958da11d2a01246e483b5066a3a94098803f1d7a11cc8ea85870b1216ec77094951caa0e14a34830b04ae20a440b82a688e73a546e48131007e124c40287d902be11cc0c8829d1add11ce1e183bf07021ad419743b580925284098803f076a3b9c75e824d0262124c3fe880502521f6418481610cf2071c76a84bf1db50ed62df867323060c241d9c1290ff90ec69bc87b110910ebe11093a6838304f40e043078b82010c8ea41c18cf211ca09cc0a30272070475e425d9c7a22ca0e0cdc700861704a708049230609f47354139814604e46d08d8d00861704a7091d48347012412083c1078a097412d87f90f4617fc04c82bc8273028c09581a31b9200fc74a8d4906520cbc1d783b11dc216ec8ea87fd100a200c400887102521f6445d81391caa) (ReplayFast.packedGroup 6 0x301417d8c2a948f291c5494a8b94c20bc454552a5997a0bbc617517bac7645ec66182ef186545ee8bd92a4ac7758ec54b4ea9ac7a3aa44ff82f113f558fe1798c06ac7b2bcc50682ef159d291e52382f114c558ee8bd8a66ab331dacacc9426ac7313b4a108211241e1152b1bc2c307b202b40ff9608985b13e461655d18a065742b1ac0ad01a558ce0a284d0ac63005c01280d2ac5f103c038562d86221a326cbc0111b2d58ae0b281e4aadf1d943b5956eaa7f046ca9f934c93471804a48490d92220d7c486497b93460d744bd4cc1812a3302180c05d060158a61609533128258a4950550d835254341cf562984960acc1898088ac4f172431956258d4e0c44195553f8ee61dc40a3953eac470acc05b56218472587e0758124ac3b1e241e6561b8166580ab0bc5a50b56194aad3c785079954ce1f395a699831d7493195330ee61d943b8876b238e585a5adcb5b18da0ea46605619874e2d2a641c3a519054fce9f98cfeac2f54cc30485d10ca6502411c95b30ed6492c61456158eca149429195f9091a1cec19795ff828a05ca8d8c0eb0c12569c8d88454abf31d943ae85452bcf1aec3a051b181be108c2e583fd0c66151435d91b0867705dc19d55338eba551cad9875d260a17e43b58c29214213b420586530c260b0aa98c2f1184534fea998d3f2a622c9a69fc50309f634ba614d5e71a7e30a4afc953189ee2c7a69fd5e71a7e54c4aff55e7abce30a4afc84f715de0bc45654c298a0613ec61455e79a7e57fc27c95e6ac270bc460d560dac1a1492ad3c3e92b4e58460758454ac1f1704789560d8a4611f42ae560b81ce01c2b04c765073e580a8f6c03523d938fe56d835f15e5318e6318e3eab8b0c5cae251eb806a47ac12655e187ce1dac14f960500de5782b03c22f044608a454e5605a8fa510ab01c613057954561009514ac03039c0c18070abff57fc5964c6f897e123a5aeccc516ba0ea463755ff95ea0bc456855fd960657ee1788ac8abf32c9c57882f1159957de35390acabeb51f49035437ab0e50da18dc24b0b660c6c9a655b3840256caaf9caf1043a2d6aaebc6812bad57c612482c4abcf30b41788cb89853579c61455ef993a326c22e8c92991706740cd8c8aabdb14cc67655eb8b72542aad3c5a32b4d57863b987650ee21d74af055e98c2210ea69fcd3f197e0bc461855e79a5e0bc465a55e58ee61dc4af1c0ab01520862a75d4eb144d57869548278abbf13dc58a51ff860a47fa9dbc1ff276d577618692a12bb708241a955d987d60f9426855d7a7ba135aa94c3eb2a5157560118172aba7082c1d155cf8a06573aad8c2012b61238e471872aa81303aca0455d189f630a2ae7c501195957362998c98ab97159ca3c55c9816a10eaae3c67f028a0cbaae2c20103fe1d943b5868d064e0542a84c3152a1125a6353868c922324441b28968a7ff0924123824b27fd570e1bd9276ab833d441459016ab7f091c14f55bd8b42169c32955bb8402160a080c56702ee0402adcc20109d556de2a2920caaa71aecaa953ad862a4eb2adac35306a2060c13a55b38422049aad8c211024956be23b84eaab5b07fc1ec55ab86fa56a635786faab4f16a432955a58816139aad1c1a92b430c341cf559f848e092c1a8559d8ba217f2acdc53b27eb50fc1d4819b27e956662059574a84f1934a135597862a0e7aacac7730ee246a40b95593812a494aac8c1a9254156261b882632b11563e3b2876b08ee5636354868cab17012c0b9558986220d42ac3c3eb07ce139aac2c18706ae47049eec24b07d61a2c2d9474984021d221bac37527ba098c46b558386f20f6aac0c37907a955fe1888352aafb153c3a0557b8e06068428855798492091ca835577860a1a32abac47709cd55ce2d98477238155c607b8218aa9f13b4aa784e6aadf149410484ee8fe31bfc0ce87290fe2073a1c8c701072155b62818bccaad7140c60d556982b2074aab3c5492655559653995638a062802983d307032d08ee11d8582aac30c348e6555f830e0d5aa75c57129d555761148225145d556e27c8be4aab3203412f483787761b2c41b926aaaaf0c34197555583fe1482631c36b06ba318aaa9c5510e8155461b88330aa9f0604247554d861a4a82aa5c30d254255261048356867f05dc19f47a78f6a1e9a902c78b240a2152aa3c3792a25551627c8d1aaa8746a40c455418816194aa9fc14b043145263928721229154f60c38354aa770de493b55398086460a9edd19d0221097e2e7825e91d708048d9489784420eac47547c1912e212a0f8c03b29821f048c141d5833a4f6c9fc41d383a607c40ea471d8eca1d7438e553789762d82a9acc47246e0b7aa99cd3f165a54c627c8d34945328c4514952f88ba28baa96c06b04ed3cf614782831e7954ae5608bdb09fe2fa2a94c4790059547ea8f8b2d1a5213fc69f552795ea32fc27f8cb0aa4b01bc13a55238a062832a90c9fb0a06291aa3bc785044e51daa8fd51f164e13f458c551f8a061404691551980ae5462a8ec6c502ee4a9aa8dc06300c20d5a435d19108452036406886b23e151dea189477079910263d28408aa330434a6d551780663d12a8ac211023d544e11b83daaa231f14421550f8926155aa86c32103c9542e01b8081247b48f4472550983520e7aa83c0e905bd541645488c50cb9540e16e8652aa03))) (q (ReplayFast.packedGroup 6 0x179c952965f1212254c4aec92513be13e44f5495385da0bdc4ae49099212254c27c895690d7176c43585fc9c67197c3b28e330c8e4e5431795f7215a1c749db95b30d5e4b4c3b580c725360d5407c836324114a6e19196090585442e55b8bcd06d62eca7a5c28d1e9543fe09984a5174938ce32f8f7f1c6643ee357959c9c67031c0668f7f01f21d943ae873f0e82182415f8e332a0e54ccb4886e121f6124c2a285e701be194c07595b32c2258bc20d965f1f12092c87f8f3f204a407c819803729f143fe87f8b611eb943fe5b09684a1f754cc3b2875d0e7e182406780c7019a4efc2e896790ca6597c2078422a16f0cc4660832a9c671d943ae873f057e1d0406380cd272a197c38b876b048e176cb4983e5277e37ecb22965f092612f42a28331065e19bc03784e701be0d0c13982cd0ca20e043708e332052406c81988e191c21a5c7aac8d1103138ce7aa8035216e16fc7ea929b21f6442c0c88e32a16f47543fe880310e2234434c90ff11c242dab49c75d0cbe1dacb4986fb10d70dcc43556939efe5a4632f959cad1f0cc4b46c343065d3d567b38f551ebe231c79851e9806a01fc8f491d4ad1716fc888562d8eca1dac2ed82772d0e58b49455689803a09dab43c5db04e95a168128f1320e9585e01b9278923f1dcc9db95b3024e247c0749533248b56f4b0b94969f1349142df85c121e93dfe318871c9e733dfc79a8f3909463cea7bfcf7f097612947c44f7f9f02129c7bf56838ce61a6ab40d0f509663f32b3fc04b098257fab3ec6710d3559ee437842aa413435c8388f59241240825d7c2ed158d2cde5d783a5166d59e6014824b02e60cbab2cc14f065d4b4e3b987650ee21dac9699210ac871d943ae873f0e3a1a9c3215527874a549a7a8d6432cb23d447a35659850e0a3480b5643a11e41041408f6eac6b192490796109ea309fc7a856298eba1dacad4521d88964872b06c041097649e283bc05900ae41dab03c68b2c6957ce01f8f34abc316ec8c151ab8b72415a32fc5f90eba197c3b291ab0c961944abc82cb2c1a1cfc3a180cf24360fac35d809524a64edcb214aa7954e57828d5c65f2a661c748d5531d86d62c028d5c5d1235536463c48d912639573e2968cd8aa4f066c1d74aedaa4e573c57655e1ac0e57ca961c4ff153d48262dd8f12a00f08bc62fc227124125ee9618c5f06d62b62486c90d12f525a680384a31ff124463b2876b12d1197e32f8911012a4822aefc78907a156ae2e094be95db2bb4578555386be0dac56a49118cbe55e432780cd018e0afca8382652aa6597a486c90d06d62442aa9c0951919551e3c48662a3631d943ae95528cbf18bc304865f2522033c0728123058258a415e465f8eba1dacad5865e9983050c0b9465faa661d74aa386091982577c04795e1012a048c2e880c70ca6502411c865f2cb2597c20791b0acb32684281890eabc31dac1b8959f2cb1577e66095330c12023c04a93b72b66048c2e880c7057e194c94a80eb2812086c11c95df053e091caf091b0abbf187431a8359053258bcb2f95df2402213c462967313ea140c49255df927a260c4f583a52bbd197e30e8635197a32fc578899918861e04a4b83650cbe230c419833f060a573c27d958f19692bb627e8aeca75308749d4567786d60d7c48556758fde072ab39c7890cbd347668e84f91635577e3c4865f1bd74c3498d4b1d8e9a0e5258bcdeb163a577c58b4b2b86e2567c59556718ee61dc49a6811d2a7e46a41974c8d87ce0f942114aa7ac0e089c1108aa6969f32341d383ab169d323664683a5171559be0a784d6acdb084416f566b855a0c54964566981720b02b33c6ff033a14cc2885665855a0b0ab31c095053d598616e829eacbf1d943b5802d2c8a1a9c18b832f028a1a32b06c7650eba1cfc38e86a7251548e69ba923926cd503e3f6855898bf4b0c62f4c91835e5832180c5cf06012e3ea078cfa92f725ec4944b53971e0e9c1d58b52971f2e3c1d28c90aa831764aa0561b942629a261ac7730ee2184c15e961b01620862606cc3505f63032b2eca770a0629ca7d1cfa3020a3dbab2dc24905815446a88880484c30174130565986e25894a4b565782de07b2990c5992c91295629d9320942b13ec5454a13942628541d48a5491c7238c9b3565584021602b29c54b0e812fce353832e946f2fcc51b56518a864caab27c317065d573602280d291d3187447454cdab9a3282509c3a70756284a612d4cd184a32bab26c227043a285261acc0d05de30d2612c2ef1849592e52f8a8305e22902b24c6090c65591e194832b0d5205cab22c60917ef18c42d94bf397e60bec5fb56438a4a15529edd3db0af159063b295f70c5e1c74321563f8cb623a2b1ec40b27d558d60a7848e988b150439e4bf397e63112a53c75d2b02529aaedd6350585529e66085f9196f32dca534cc5861a576c1cf4c0d998a0bcc6064a53a2f63aa4528c503148d29362318c9c946f293451b8a5093fb294c4fe836b06ca2932529ca67141e0d745294bf385e62fca224c77d089158ee2a69364a3571dcc3b287710eba1dac161873f04921a9ca13861323552fde1778bf6946f0bc451b56398eca1d7439f52a58ed61924205963907fa108a65bd4b3185732741778c18951730ac5458a42948f4a945234c2b98560bcc1778cb6a54b4a9417d963e9857) (q (ReplayFast.packedGroup 6 0x1b442764085890e1492000c08700020212518c7970af528865108b9b14620bbc5dd4c25a21e12a487a4b93984a592a2eec5dd0ee928865c982fb05e228825c9cb9305e62892a92d46f005a4b5403182e4aa1b2ef451982fb17dd542612382e6a9f308ac6464b7b89b62dec26954f184560f3aa77d3190229056e8df815aa8eb0cc41948681063d51b62309474a793080c10580cf29fa58ac0b59452a75b15443a2529b8bca17bc9124d41a9860b0a69cc7650eb219b20b1c5ed0bc648920aec797236500160b1800502b932a62e1859f0c1649342fe4c67847e0a0402b87ad8f5a09325dfc28b1a492cc61d38b30838b07140e48fca974f02d4a5d943d00592d5e5ab8c67075232a25c6cb33177e0ea45d34b5b874e2e325a7cb4f16b52e2669c8d410a662e22904c2b32a8d473e3099208a397078cb3f51ab8c3a46aa8dcc2252c9946c636a95ae8e0b1c14afb510b8f26560287dc6d72afd42ae36b9588867f0d9419f50638e2a4eb27abc6d52ae9381e01b94f09a4b16eca774d1d934e381a683c797260932f6387950899771c24ab34c078dba54f258dc5e12a4921160c0946c89c3158c270471d8266211232fc36706d22c6a2bbc2f705e22e522bacc0705961d943ae8c070e7e1aec3a1871d260a15d42bb96290116197c08d811d018e033c16185552b2a092430983292a7e0fac1f48525036a567432382bc98db2c2467d4adba21631b456d8c9e98db0da41b68ae898bb473c1f74c078c5e197c2bb96290c6256725f0d0d92042432c59bc4af16c12c2667a850316052b6e1b38b048aef197c2ba85770c8e58b49cc87650ed618bc85682c305961abc83180ad04124a6a4f0cd1d1a49248649089e1124d248656d892109f6276a56dc50309ee247256cd681095e12c47ea45778aee197c3b2875d0e3a43ec39f4ad3934e0b2a554c29313db2044426499b93362cd24cfcc9d18fa0e945b6499b97520e945d944378c2210da4acd66b251515de9ca857691332fac5f084fb157d204e22e8d070a062c222e8c5d10ca515de3ae83590aea197c3b287710c6246e4293873b0ba2107cace8373239615dcb2f875d260a182430e865f0c6a1dac329968d2666541cac38aa7055a204c44c8959133e2aa44f64959a46a0bdc4cd4899966e2562409d5ef11720bdc4df45778cbe1d942ba875d0ee218c4ace83732396108420f85d123721cec293808b260a182430e835900e61dcc31a876b1eae194407596112a661094afc82312362033ca86854923120864b1594fd02ea06240a984e708d615dc7c1889915a623d44094ad3985e31746918257215612bc84e48998cc2230c46087e1102248ac149889915a653e40cb8c07188607cc56e4ad395a6095c563489991ea2b622bbd52b113215dc65e8813995e13fc57945778aee30bc62e8b2704ae089c0cb829310261f8a2bbc577240221343f08811032e0a4c567825715b52266b389691180e32ec6368c430342143c12b93c911315a4664a84ff15d159c6719857715b154aea958bb31c6615dc1138abe9eaf1cec2ba80910eba4c14304861d0c6a1dac329968d2666541cac38aa7057e25047ab84932ce259e68158b6121dd59c6af78e33137d597e32880eb2c2254cc94895f895b338ccb3981f3044e23045668ad924562b72afcc73b0aea0244304965f004a59e4afc843cacbf03ac39d85750122022cb38965f016a0b02b46d57901d2193c2ba8091011659c4b2f9685855e0b02b22d3eb297146e6318875d0cbe1d9487d8740a13f46e484f84b1092e402258ccb191a45249627f8924ac5f0ba460c5595808e5652b16c0632d0d58563b2876b09de556e1048520a387470c42b554783620e8296fc5bd008212ec96f869c9eaf0b048d796150aa922e67ab8bca8c4721fc45c8622aa8b08845f3550581d2047aa81c3a518f553e61148662a5ff14045805063a0c60e022edc5db04e52aa69028aa909f2339a571c2ad07412aa655483a515c538ce71995de96334bfc58c94a989e22c7a97fc4ff2a89198e3c392ff0cc52cde91a8bbb166e48129adcac1156a0bc455752d3a5a62b0c27b8abca5a7140caad4be797ce577a952c30d25912f8e27c8be2a48b13d45f052358f0e54142bc52098bb6540a831c32306ad3e1e55b8bb306ba2e827c1cbb311ea2f227abcbc908ba2f02719d30d2ce5323698d8be7a61a551a5d1c0a72951277e9ad83068aeb15d409148e199ba336c22e8cc88aeb15d43178c8d2c82231e12482c28aeb15d438e865f21f658e42bac65f0c6243ec2ba86310cbe21ae3ae876b0df6567241bd1b9213e125c8314703ad1a0e022bac2bf0c62031c06686090eca1d74ad9886b07ca4efc35d87411bf60cbc12585752a0e5a442f3965f0ca6039cb1745758cbe21ac9df86bb0eca1d743a08dfb065e092c3b58e332b6612f427595f901be4c1424983e5057e4edc94a83590c6218249ca871701f218d412a85db2c5a0d0c91a85b300a609cc1c096350cde0b343708703106e15d47a38f871e6e3e0c4638f568e07247c41b88e10aeb57bc17b8cf50ac215d463e8cef18a21c0c67348e1a0c2416c470901c906f2f2c4a98bd317ce2ee45f08bad1746159c3c487038e0620da4a9cbc509f22ada48fc28b23d521ae318865f10d638cc48f82032b660afca839533248a58bc11c8631018e033432f93952d22) (ReplayFast.packedGroup 6 0x1d743ad953e882b16842d284151cdd188e28d85651102188c3cb8ce88c47159c2b28ccb0a36377c2bd853f0aca335c28d91b30406377c996930524a2094415585651912188c7438457234e191454581f903ea159464b8b6715fa0eac9bc93a514a9188e311841b08a9322628d8ddf0af615044d8c56519d5220628d8ddf04a20aac2b38565110226c43498c890af646cc2a082031a1e2e048d34c89855626c4349851b0aca1e446754b818c463a1a4d8c5670aca332c440851b1bbe09442b289db0a7e57642bd857d27be07fc101842f241a11644d8933093b7159466b48818dc2146c6ef82ab0aca1d742bd85410a7e362228dc5650ac23a0c76b8e830556377c440851b1d0e375228dc8811d06377c12885650ac2146c76e83e70816103c20689db1a321c4426884d7089a149c2a2854702a634cc5c08c89086205c4a0e4c898aca15844ed81f51b26469c644876b284e55dc9fa4edd8a363a0c2b085651db9146e4408e831bbe09442af85650ac20fac77184231dd2276c68c847d08f6509c22984590862146c28a8203042a4b0426d4ee39d0615942b08ed788163392440ce831bbe09442b2856107ca3b5c77188810816103c4ed8d1908fa11ec1fd802d284e10c407791a691030f942b285611dd2276c68c847d08f60fec25e94271b46116421888809dd3120423a89d31cdd3b8e2b285611d06106c76ece2319c93b5e15582511bbe3a0c311841b1bab114c22a876b0422492c6d5462389260ff402784ab0c46145425984991ba93b3602783fc9d1706bc0164e87895e12ac24c8edd0a2a3b5a741c5610ace333a21ac4751eae508427487630db208248cd85b3086a1492737d42708a6116421782112cbe16ca72fc20904225094292444d841611342924e2389d2139c108876b08b138760ae86d12b7137c62b38df09c274e941e64487890e16ca6efcddf1c13158c2b28ce29bff1e44ab34ddf8ace37646ef840b1be3158c6664ddf8ace158c6ef91b30eb61d746f884ec9bbf159c2b18201040613b43b58dde9be308446efc459199937662b0856319d936f622984550ed636ce10884ee9b5715942b08ce49b47114c22a876527a52b5e56b91d89b2706d49a94d8999d233ac3498cd69b0755bc22947118e1a1c442d94d7f8c8a469a6bdd61319f535de07584589aaf03ac9484d51802e00a40b94c73802657524efc5d30daa16ca450ccd50d26334a441c04d015e034a440c0f3005921f6305860d0a39188e2598dd88a7b18342d944678f2215ea128c5c704a110a600e8172884f150ca5042518b8610a412882ab0ace15847718467084e21f46c48464884f165c4318885084e3b346398e231dad119e12884671b4511be374948688cf094477185670ac211bc2338883100e47646ff446f84a23ba2214c2510556170c7718edd0e3e39bc2b385610cb6188c23243b58816108a128c2ab0b3209442e1846f10ae21842148863100e0ed46c18d57084e010c4408d771af614546d988cf1aa10ed642c887f10ae218c2cb85b50ace158401b95f7076a109c233810713be364c7098c731c1111be2da88e51b06355c02192608853217445084291b0635fc25a853c885312bc42e88a10b6a0ed429e8efb021a3a0a1dace1d1d1604347434251855609442cc85b50ace15946d5805300ca12bc1f7885710ba1e94431888511421014213846f0a7a3bc47768ef5076a10a26d9c4c1256936aeb4a8429008e36aa1dac4c1076936ae2fa8096885309442b38561085236cc8e4885910fe119432d8df08a7b158c2b0853c88530944b14865b1312218440388cf1b790946b4a85b51c3a010cafb898910ae218443188070f4a170c78a8ef904a2233c6ef42518b3a166c2b38563008e0514016809908523c0c05780b51b56397c128827b012d3be62b3856500a601942028ef8ad2f09ecad555f7894657dab4ac4af01f216d477d55f787ea4bd4237c5630aca19c42374e1d8b86387277dc5670ac2119cafb83ee9c4719c42b185651c453ba60848e6e9c4712642374d898cb639ba440c5630aca128c338888107ed14f638f853c91034bd42374867815202bc8d344278ace158c300842685575a546c485670ac2388c43388810556119a711d6951b12388c77485670aca3beab4ace2308423ba277dc41b1df552fe3cd857a9df73bec02c84049d17159c2b089892bee119a711ce8b1c4617042b38561131258a442c887f08ce0be4a5f56298ace1584b1442ab821a3a2a0cfc10d1e25029643880a50556067c3d156938cf20c22b48c79307a911ce2e08472ad1b14e41d59348ad031e1c2bc5205845e4812b3fc3c30da61dd2b38c25505c94d3e314934e916702d4459566b8eba11628bfd17f04f1597e36c84eca90f16fca43564d81e209da341c6870d061dd2b25c6d50eea1a1c277562d81da0b8ab14c9892bee1192afcc21d043e2802234c4692bef220442d55af8cfa19ec3ba5595a41e1c4c30c83a0ab1305940b592d4a5f3038c97c557f8c7e095c47946cf8d9e1b342d94bf78c562fda970c79906f64b82a9ec22b2a7955d611c879f07b5559e2a5857aaa8f1b44a9fc40b2496084422c47bd90861ef4414553da632045aa99c2fb2bbd54ae5d482f718f9443e2f385f124492eee3c6873c95bb102ca06481f8f02036c909881f15b92e6e31b80dd0fa1121e012843c810f))))) (q (q (q (ReplayFast.packedGroup 6 0xcd46c3804907860efc182833501c2312217ec9db1cd90a961e083c329360c94a688ed51dce19bc24c846e823f39b40248dfd04fa3af41e083c5077e0a9472a94bb057e3b2c6d080a10076047c75283c905fa2fe208fcda11cda012413e811f009209f401d82fd849a276c4008823100a1f1417e83a5017d047e6d08e6d0782085410283c517220a746b7811f020a28e2152ce6d009237f413e83c107860f1415082c1017204ac09c8e95070a2fc419a8ea5064e3b9c2df8673049e1ff44388129075a0a924edc1091da1228620f8ec6905b01241678e548f87089c1158a0a838f0d6c12b9070838b07147c581c71f2d1efe5b28ce10a72336a0f8c1f11c311c9e34c882d0c4114363e1815e83e351fc76f841b1dee1c9c0f88e111e023c2c286856f24f63c2c3df8b831e3d1efea3f8edf03e23c2c7088f010ade4efc20d8ef7088636c426f8f11098a376c0c88af88a1b51fc76f82170ada081c28685bf1e461084701841b0bf236047858e85024e3c4477b828b021a137c516450d8a1a3c2c3df8d81006a22848c188050f7202040868e848f7f51fc4ed450da8fe3b7c21087bf1b0107c66d4803b1e1607c476f85c10a1a0fd443087c718d60304a6080a11cba10fc78041f183e21c9a635c1091d092e0e32d8e8493b7108476f450d892612bc2868f2291cb4f0c47247bf85163a120f8cda900763a14145810503e23c0405080c111421efa0f8c56b0ade10fc72e81f10b7630ec78f47bf8f7e1ed404048a18ada15bc02b80591c2d1d2eb3d89888e4f10846c046b18b7e48fcb3e45438b96526228cc1af02a1112e36884e6884f1ac435085b2882b0f143278774855708c406781ea84a34f2494841f98cfe130c35f41f583ea0aac6f841f584a2171420a842713a6494415582510ea2159c0fc81f50e961594393867d0cfe150c6518b73089614fc28c454384a219ec20a8d330a85112e6878d010d1e112c585454384a219ec33f867d082a274c92882ab0d1e1d442b381f903ea1d2c27582090a42150c4ed8b628e4f15943a581f503f2159c3a882510556105445089d30e4e11d466549d38f2215042bd47278e9607d40fc85670ea2094415584150e4e494434789d313b7324c66a8af9089633224e9c415046a0aac2b38b6291431c9c11a81ff24a21a3c45089d30a7e1afc70e8d011946343c585844b16e5274e29087590af522862a091b48e4f46cc2be815d0e6e14fc35f41b383663a2a20ace8305570aac4408dab13b60aac3cf87910f361e5c20a82510aca22845c18ce7192e33ac393853f0a351c9e128868f0ea207d43a5856529422bf45b3836b0756274c39395a69707228415587970aca33a24edc8a11c11274e128868f0eaa07d43a5865b1b11228644082aa885f08e42be4415885e1054704442f91420aac3ac82510cfe10bc29082090eb615942b084eb19c92286155875904a219fc21785198a4211460ff857c885f09443548415085e36aa227d35f079d1136229844d234d10be15587970f3e10542a182510d1e1d442b181f903ea1d2c2b289db1706114220ac2ab04a219fc3ae875b081636cc22c42ab84a234ec155867f082a102c6de42ab84a2171415544158a32113c6358d3a855734ec28c842f1a6e0aac2af8561082a274c23a88a0885f0fac1f483e71b051056a1384151cde1c442d9842f234e085464487748a33113c69d8d37055609442b185611a5a347a227cd371bb234ec227840b1b45113e69d8d37055615846ea820b089e14643b18d930a41375669d8d370556158420584592c2a364e23a8cda9ae31c442d9842f0a4534ee6d58d378af634dc69d853f1c1134ee69b82ab13b534de8d9820104064c7a696c4bf114131ae28a88a08c4708148d942ab8c460aac5c1c5651643140457e49b18cfa19fca554997836a1c541cf4623855636ac15582510d1e1d442b181f903ea1d2c2b292510af64cb42288e09055615942a089b115fa0aac128875103f207d43a5856516ce1a3c31183ab0752265c4ca8c6b0d661a8c61b9427056a1b3c8fb44519a5a2c8465c8b830a8234dc225c3ab0c450aae15582030422112c22891b30ac6158469d8b238da2492a228c44b0ac615842288501164511469cf82aa88970aac22885191ae23224229842f0db209442b085c5089536261e882ff85fe1baa6b8c451055614647118c898ec6138c2264519842a08442af8775081613bc28c845288a30aac108876b08a213b25c0c59d0b5e1afa311c53b27ae295228dc5c50d7d0aae12882ab0a36188c33f88a18816388a311c76b0926102caa7453d87d2172429e42ab8556146e2058458890356bc33f867b042613aa225c3e90cfe14542d9857b13710aae12885c504a2112c33f876b2b0e192432682ab0b65112e3b58e2309d6112c72f42ab8ac20aac10091b313710aae3b5924a84a30aac1288ddf0a36188c64491b3040622842408b8126451206450851b191246cc10282030402377c2bd853f0c4609442af89af135a10546b8876b284e12042754d718e221dd48d386d5085e16ca450c51b1bbe32242bd853f0ace332428d8c89236608046ef857b0a824c1431182ab0ace2284043841f083617ec2b38af914d62f0403d84af1ae132266ef851b0c461d6c6998c890ace332428d8c890f221e5c1558567114134ce29f87ed040215f2644c6231103) (ReplayFast.packedGroup 6 0xac01080270032263aa0ec65107ce0fa407a845aa81f082410081e8a7eb1b44ac353df8c8a114a4ecc50309f24f7c4ec86d113a14f7e27c958713a145f607a917ca7af0c3408f53d3846607a29e1c36f19d14e3e8c893e4a6bf32b417a8a80a6b329cc17a8c9aa6a714ec5b5533186e655827e1cfc317954bc639c87330ee94b76a07855ca5a7172475c48e38752238a948ced718020bac52d52898d06123a4a2c945144d49ee1868356a49706c4b11523f874e1caa8fbc53904464bc28f7c6090c161dd24a2cbb305de2e5247cc94b11f20bbc4a251c9abc655c28dac67f065d302660483d89fe31654a6b4fc38caa2fa417d8a269f53104436e95849c33386417c82f713fd3e2e4fc84fb1459297e17b8a5e9d734a2c2d9860f05c52d7627e8b5c95833ae453b4a0d941a2b027bfc6d328ad3d2e304860f262d323e55f8beb0a022f625aecabb0a062f725adc45705492d465ae8b5b16a20eac6474b5b874a2d6a788d3e52bd23c4276dc2f705ea29d25f4ca5b1db62eca5eacbd508be2fa2791c165065d2a2e545917b09f63aa278fce09029e470278ac2030eba0b8a788d1af05c134d627a8d349a3713ec68d4f0b8f2e4cb2781c2b1058534be27f8d2e9e0312c47364a0d941a0bd45794e1993f22ad417d8ac08d57060470c443381de10ca34fc69f0d5616ca77dd17b1d52330e2808b92995f543465782f905ee299a657ca9705ea330a541ca83195e2f6a77ccef91fc612bc7f84ef9896212cc8aa4ef7a7ca46ba413c82708ad32be17a8cae9deb0be417d8bb491334b4c44c4ef1973a0bcc5194be589fa13c45f24eed97923ba6ab68ab69dcf0604275480b8f26202a771d13b09324502615cc2b14e93b8636983569483290417582e914bd290660182f51481145628a84d6992332442ac4edf807a0424a604ddf8b7a3f0a532c5a71bbd29261f384112ae523be4778a6514913b764ce82f911f53b6e17c8c9c9daf0bd41748a3c9dab326c27b8c969813080c1724a6585d60ba45324a4994920bd46044ed1861e4732765d5ab20813b1e9bd83289527548c5494ebd87ce10440c084eb090a16ca75cca7309fa29b2752cbc90a062ada74ac75b2b713a2e0b280d29d0f03246394e85859602b41614e838c5e0b0a38ec49b0e3910ce21991a69cdf125c5b04e6d8b8251ca72fc2892b55397658d919125f647346234e558e76589a715d107095e43ba70ec0e905c9386636884ea9b3b0be46ce4e17912a07dc2884e098dba557a701ceb9251137f62058d769be30ad438983a29bbf0ac48f74ddd80ae3772152c2a5188d37761438e2a917b10f46ea88bc9bb70b341544dd98bda1b3a6eac8b325f610e26e4c515091d36f60dd810e9b6705dca6c833e97cf0d741788be69b63066c1d481d083ab14cc0ea4dab83d2269c0f24da98a2a46526d1c56d271d368605c90e69b274e2c18f49598b3218ca40ec2fb08c23232364cf7f12b11b1e41c85390e02066c9b383a928f21cac90c90e70d8e1b2440e4d8989b6539c26b4b2d8ce204cc96e41f3846207a208ccc631659044e08981f30231361e6918d0308c22a026c1cb011b03377457c4d6f809235541428dee9a7708241cf4d378efe067429983ae9a670374a364d2d8dae0c441ab437f8f320dfc1ea4d018f320dec1ea4ce98f3a0f52644c70f2b2d31ae11b943898931e74a894bf985ea0da49004bf185f2095c06d863911e64d6408b4b9184fe0a047ac4b839e9641c25a2c7650ee21d74a709216904716ec411498f931e262c0164919923224540164b218efe1e1467f4ad7827a5a4a0e3c2e9038d28ee2f485f30b6528e6aa182188aef15dc5d98c0105da32722bbc5772c5e2f2a4edd607232a0caa450d58709d608640a29452905b125c2578fa8904b170c4008632904700ec56b48099012208c67484f51609208e2798b2090132bec66b84fb19bd20062cf85970bf91d2e221874a8c4b16942ce85fc875b16ac2ce863285fb0924a8442a5a382464212fd3eb1636301a0d1c3c50f36191c3ba411f8da60d4a070c30f069d02fe05f82c31bfa39b40708da1023e04146b782a5034602fc77080491a4a1ff4404825f1141047e08f82a59cda012413e8dfc834739b402483c3077e068c17481c984ae30fa0d1c3c5078252ec76580bf1dc203846d086011cda047c1798dfd0b76477c692411f81c236841e283c129763b2c05f8ee11bfa349401d951081c302fc77083c5078252ec765860101723af46fe813901c239b4024827d017e3b842dd824f100222ec1e083bf2922189417887251db6078ca588b5481c339b40248dfd04fa3af405f8ee10b76093c40088bb078a0f04a5d8ecb0c02209431240bf9d7a39b41e083c5023e20b430782bf057a36840708dfd007620b4024827d049a1ff440288070fb21f141528e95017e0bf40dc81c91db604a41e283c129763b2c1f08c73064e13047738ed50b7e19cc09e81a32d250bf66fe803b078a0f0441694bb1d96028406140bf878a0f0441694bb1d9602841f08049048208141e183bf1b924af40e18131017e1e8c177825b16890a961e083c329360c8c1908ed51dce28ec6e440e187820f14736811f105a183c15e8023057e36841e194751cda01246fe827d00763af4752824d100a1f141e483c1078a20b4a5d8ecb01420f0c1df82fd017e072476d82a51d2a)) (q (ReplayFast.packedGroup 6 0x4ffc1c6896e939b258417e898705f6092c12490c5070a42d24c3c90113790bf64b0897705fa092c123824928de490416f87652ba6261a4cacef5048e092492089ce85fb0bec17e4981909e231417d930085fb3bd412482fd1302596c16180b90c3a4a5a4bbcee312c23bd44e687d112ae24044f586370ace092c12382492af251bc16f89031f861dac3ae876501aa082c10193ff074625d44c1838d2b0626621c6c3bb0496091c12482fb0f1208ac86290b520f60e2c19cc38d066e0ce49534901848e092492047d192c2091c124924112c23bd4abc89950fa23f0c482845f139d1f464b08249048e0b7c101827b0c4a50e44ca896128de1dac9ff8249048e0b7c06a95790fa224144ce897705ea1e2c1ad921f00e654f23e8c99512c255e43c387d105ee3b723e8c24712c2092416f80d52af2487c815907b00e609fc480953d0fa126564b0957904f63b8c1238249002e27ac48182f91f864b8c90f49919332243c27c89948fa33b8c4b08ef511f626444cc8787045a1f427fcc0dd2a79240677189611dea240c48089cb11f53f0e77189611dea3fe47e189029ff33b8c4b08ef508c611844e64fc388ba24026cdd673261a366a7cec22f08ba198a7bdc36912450bf6125824907360e74105876505f900ae115802a9deb03d432882fc9dc72584abc824704924904a37893f0eba4c0c2a788c7875a231a0eac24905860b0430e80b903a93b6e299953e9c33033cb2d4da584923a0a6c6c249173e58c41604d3d867e512ca1f4be9848e41ca5cfc249272a4e641d682c29707089403d819695070874983825c94bf426c82982811ef525b60da896c9443092c12492c8941b08e42bf49f385ee272a4f8c2350a9a079a364c0190d91279677b950684a3006412849e38ca257a24eecb8f19ed27662eb829b2555275600c910e93a30de494749cb845e11744e3c637124526fe5cf925c93771dfc6c683ca936f12bc24c9166936712ac254849522d126be298853b0a6e34f20e2c1c51f3925b612582490e2a0e8a49fd6312cb523be4778a2092772a0c77a8a5f145524de5f48edb1f85248e3c48da4923b3864506491b8b8618ca47fc6af0aa52076116846326fd1fc65c88b828f4f1d943a043b1876e06741d8471b8da60d5231fd3b72a9916b601b923c8b531d8c3a045a38aea19b2010c5670041166e3d3808289df0dac113953287d71dac27743e98aea38721c8c2a1060a0e421f3c30d06510f9612a92f887b70dac44b425d87524b32010c63f04b900661f283e707d20fac01080190e36561c27493f50eb61d8c10085810a3a166c2d1891b09a2134c2d486bb064e24ec1ed913d16c241122d4c3eb00420f942cd85a329ae246a2d1c59b00324fd447f459b87ce0fac00c84e904020084ac3875b0b024fd41f2892313e214044ea84d10b361aec4f9459b80420fac1f2801907ce13a410095870eb6160449193f513e214044ea84d109a60c940a9868f07d21d8c28e82090e2e1de4a6c893b127e08741cf87f0838345dc7fc849b22cd00ae31b881c803300842d6859b0b52168cab0896d123a277400c944129b2278c28089d080330084ab0896d13ba4e9ca1285a90b46166c2d6891d07ca0fa41f589370032124c26884d329a2278c35d8327064a0dac4f283ab225244b4889913120720704897401992da24dc2d485a30b3616b448e802100560f9400c83eb13a205cc0ac91771ff226ae24a8ff692db00844b694d1146253c24b6d55f09f6271a49ad0212b56432a494cee3095e125c8a2413d8cf204f247fc4ff1251009e3c482f10cc90086013956f0041009e01095672566271a010c9b327ea23fc0108935138d00860158021004e00644dd891891ff0f9cac383e907d613a410487630a4a06e44d788ff0ab1258e22e8637246923fe0158021004e006448c896d043a0f9cac3876b07d20fac274821108b608243b18525077608043ad93f5138e26dc4d589cb0ac606743bc86ff0b064c144df88ff12c60374a8e49af80560084013801913b2152c48c9543135d27660158021004e006448c93f5137527564ec89d4937726ec28189c6925313f4494556f805600840138019137613e448c4bf180f62fc2959cd072565559e27d955ea9e353c44ea891b93b2246aa78c4f109ea248a717ce2f29e113861db84e110a24de2959c3e507ce108c2fd92b2aac3557c27c89b2926b557cab0854d1269558628089ae92db0f9c1f5896c87b70d641ed555f8056008401380191231550e9fa8501138d073e110819d039d54fe37f877f0e5154e63699454a8170a347364587a81650fa0e0c0430b82161c0e055238b8254e28cfc6d306a104f609e83850616467c940490d888651ec437c86f10510f6e1ed890caa2700d42dd91df230534ee2ba93168f331e641ea434f861a0d441a787631a7550762de94da92c718e431b8963283a26aa91ed23d010554463b187590df554363c695a884c3173c13049e98ec61cfa4a1c6bb0e8924ee49d89e9128554263c087d181ba118431b82f90fa146768ce926492db1c6c4b654d987ca0faca6bc16f09a50f5e11983d693d327a44f954d187ca0fac35a84d093d314b44f454c18f3a479a4f3c79d2b0126163c995ad25411fc64f3898507521fc249dc93b0a6614e44f3493b927e14ac49d54b1861a0caaa36c2ad05811cae1d4872aa84b) (q (ReplayFast.packedGroup 6 0xb600c802c8b6700642d94437a35e375421b962c8b57196c59e459d8b5e16742d585a5124124ae01f8673290d249e125824706e6467a492c3dd28f600f4985490b86b6242c4b884f912e9243e12582471dc11d2e2cc874a921b0eac76d490386d227ca480c4ab136d009e31c802691fb16e448648fb875634da47cc27d172123de3b98b44890315b42404473808611ca463c2eb2afd22b605696088c3f16bc30f44878b5e121a432c37327ad20be8c68d6e905700ec45647c3845e1f0a0d7c22b2a65068e2b481a281c305fc0704085835e0212219c649086520760fa8e789033006416682fd25a9003e2b1800e8fa30eeca8e47af845a4f6a3a5c5a12bad1cb6b1a8d768cf3087452a461f8dae57d2243c6d7240d0f3e0d2962a87970d74a3b438da5f654d2003c7f1201a40841438f3e8007000c70c800685b326e422e89a8835303ac8d34003800636940d442d380f6043a0d4c00700064bac0d441d58f0e20720d4c0070496000c17e82cd03aa1abc197832b02de0d641be837311de4c540d482d905a6266447d894b10ca259a16cc9eb124a275a169c2fd04920b4a0eac0070006092c312931505b20cbc195816f06e2075457642d98006001c98a86bb15da000c35d8003000e4c541c681d585fa0b3412481a91df6547c0ea82d38c7220bc71941d5acee07544bc4007927e000c9d5800685a31e449c040079b1a262c0038933074a0b62003c38d12d60b64003893f01f2262c5cf88fc800f001c5f482fd05e20f3c4de40078796121c33c800705fa0b44169856100060ef4124838b06723a0c30f4679845e08b41118931173e23da30fc78b0f061e1c4ce87d113e9121e1c683cb0496092400192c905fa0ef41238983127a25d40cd8007127e0b0c5cf83cf0c3a26644f5933904421e2431c82f103ea41cc1688338879f369400143cb80060f2c9ca893e87970b640018249058618bc4c583cb074a24ca1e5c2fd049242c417889bc85b3092c1248003259225fa0eac35d06be249a0e3c03518cd000e0018249058616742d585f90c65001e17e824b048e092485c90c1059e420a001c1d5129e001c00182fd05d20f2c124824720e6408c85882810c0e029c7ad8421083e438486d874b21b906a680389990452243a003c0031202001c0d481c7126224044a582fd1c3223ec17582470492121a0e3c901048e09240e383cf125e0b6470c8487acb60b0c463896f298a19e449c902905023d7a1e7c249079e08e4161858307590f3e48081c70492596c16190df01be58c4a6283ac8353000c0d481d5079727241d3897e85b3256c1d38948835306a40eac901131506a64e48901000e071c17e82470efe06a442887cf129e596c05c8933019e075448180db0456043c83982812045075617e8029003e009400b822f11fa036c087807b1231071e17e82cd05d223e4b2d80cf125506a61e7931318bd001e001890105fa06e449789c90352001c0fb819b12fa25244c181c705d214e4428884910961fbc91588bf03aa1d3c16c8257071a25920eac77f05fa092c12489950e52187434782c9017207540e940079202000c4e481a9000e21440e3898a83ab054c19741c785fa09243bf822126f20ba4b2d82c31292255c05c861d288d001e3f78901000606e449789c90352092400389992cd2439a003c7ef049609240e39379109622fc00389830a72439c9b080b902a60b2430e94510e59001e3f78007038f0bf4174965b1b42255a003c0070a7226e20d4c8c703724ed449f4007a6f2212c45f877f0336092491f8977075d000e4e4824b04920e6c0d489610706240417e824703aa0f2c3d78257125a24c4174965b0006071c806906920de4a0430380a70c3e20644388fbb10561ff419380072101000e00c82fd05d225b412b85af0b3a16ac12385a51272121c4b683830b5e092c01482470492429c80a906d210a1c9439085bb0c064294854800318de428a49cc0df20f1001e00388ac925b24040ea83ab131519e600c85af0b3a16ac2d28486800719e400183b28f5f259c1d5892c8797252c1d5892a83ab240417e87af0796095c0ea47af849609241cd81a9073a1bf44b0896d05fa259c4b98947125a0ba411085330f5d0f2e48083cb03ab092c124839b035225b44a5895512561dfc11081d48f5f34dc4bb9362879724041c1896d049609241ce839b0352091c83581ff03321d6417e8981126224e4174877f06b60f2c4288849108e48ac97c89870f5e144a4c3c5270a56160449e49818492092c1ce86fd12020bf44c0898713162656174822126c5261e4b6853313692606124882e92032e7c48049618496091c124839d07361d8caa449019202092c19583290fa22e040b78ce912c124061bc89010b3a16943e885fc92ef1874758496f803e005c04b49618b3a16ac12486332c620b22482c2811eb524063ce94df127d1f46970824b06f60ca419586b51aa10e362d7824b0b3a16ac12385a51c120e341b98920871b092c1238e090b5e16742d585a5233e248217ec96112ee0bf4abc8fc3132a117c480890485fb258417e957911f90bf617e87d112c2091c124946f05be1d74101838d07b2252a1c6c96112ee0bf41c6890f0a0617ec4d0438da8de092412382df0406505a17ec9770ac2258477a824704921e2c17e898705f62734989898128de0b7c3b5863501aa) (ReplayFast.packedGroup 6 0x15a42b6806c840f01fc10384058ad215b4a5c42bb884617542fe42179bea36d470081911bbd083e2cc85fc840f1d9c107837306fa081c20285890cde3a7433986710bce085c24481911d6e1edc74f8e470496205ca388715003a0aec18f47b78ada15ac6e384912d1238c2244c56d0ad6370210bccf303e2353c1908e9e840f1b8467981f1040e085c3db83271c4a17c497687d6842f1bdc2fb8dd91e19081e10386f71c49081e2498cf303e2081c1938d031bc634746fd8f0d1e0a36bc4118f26840f124c67981f10f6e064424d8d491a3a4da467981f11a3a378c10b82070ade1bdc2448f051e1a048450147b78dee3792202c6e119e607c42b6856b0bee1edc2028493093212cc6f18d1d17d62cec6c78dd71ba2373c2458823002a4b6c6f04b3b99e62cec0f84beb99e607c470a8d4f1b69101620d85e7080a383c5f58dd91b6910161be83730dc233cc0f88771042e15b42b580350b7e1a6446688d50f4a201c8c1828b050239cc73d8e2d00b251c413b82e3003a10fc73a8443080a137c73f84bd09151ede3478d032c2e380401a85bf0d32235440387b7230535ae7608dc71d251f5e01a87d71dd5340e67981f11a92340c7758de5092e353c78d4d039a9233cc0f884af0932372c6a78ed89677353c6fd8f071e2e3bfc4118da68faf39b43dbc28b0ada15ac7468b3b0ce619c4733407f9b8a35ac6fc8d03006a39bc753807f0f6e1f5c2838eb30266126c0af450799e607c43af85690ada1db479684bd1b8501fe01a8cf303e2141c71a805900fe03e42e38eaf020e367c8bc8dbf097a137c7594e6f99e607c42e090ff1d663cb46e38ebb1bbe3a426e2ce6f1b893ade01a828123ad39be67981f11a9e3acc6fc875f0ad215b43b6906d00da1bec75b8e6f1d4d3ade67981f11e1e37ec4d38ead1d6e367c4118eaea0db33cc0f88d4f1d6637e42b4856b099a132c75d8ea70ce2016c38b816f0ab139c66c58d7d094635ca729c287032a516a4fac7b70fae0c0a3ddc7bb13e937ce6798df303e1389e96383569a8b35cc93c8d8a967739c493c8e8c8dcf371c72945098ada15ac6b28c411af904ee031813a8a0f00d402b8281010504ee14c8b3a826f35143388cf30abe389c83480590a120f8c202850700fe1b9c09b813b01ba117c11692e50af141ae6e38ea29417282c50384f7141d2fae6798d5b03e12f965f28bea85770aec1d050699c2a137c71348778fb621da80ac035051a1ac26f3ce151bce36d2803c56d0ade3f0a5d2c19317493f0e2ea84189c8b137c77d8e4529153eee14595129ebf31047794efb89be47c277acde91c3e38147008d951c2a4a0c26f91c29dc700eca4348e5820e2392770c5bf2d053a7633886731d3a385276ec6010c06382c21f8dec9d7315b42b58e9b18823bfa750c56d0ad63a846208f169d3b371c6fa4e679dba399a681c191032635aa5aecb5d1a053a5e74d8e9d08863a62244cf1b09123bf202ac0550b35370e37d806c99e733cc2938207041e3ae46e18e969d731d9c3af95e699e73ae46794edd988239fa679c5690ad633cc6768cf90a5e336a76dd23b15fa13fc66b4eb98a4e1d9c3af85690ada1d0435794b899e73ae429a852919e53ae6670852b19b12c965928afe9d2f15a42b58e839cf233e4676853316d539e62968b710a562da2296c52d0a7233ca724ce490a6e573a724cb690a522d9271bc6bb00d938663dc89f49bb315a42b781911b05375602c888e9b4b19c43398ed91b8e3a5a6d0c78f276536362a0930897ff1acc37d4a9b97fe2a6c1d38a9c991f25544eb4b5d88be11846914b11808a4ee2359c6b30d4616ca4bcc78f0c5e25e43364ac3991e2d745ee84ff15852c2e58d93ea9083210458884f71615210627c8840911f137c0c881330a0e223c3d288851c9135c609984a507c5016e2e080430946016a4e1c4c51c35246661b831e804b213c462877b0c72118c33240178052007c01280171372270c28189189adf1bfc29989ba9a6f08b408a4b918a662e42637c79728c1319e23a84e893c311f40b384d280db2c5c59489e080d301b403447158be2179c2d941b5836a1c54ad04c5f836a1c54a2c848d073d2fde369950c97d303cc0164ba793be0ad43fc85b2973f034406489209723067497987c1112d2d16231822d25dd2cae230952e8b4b16942eb85d500e200b2532c7090e7d295626092a28f5b08fc3d6480d8a7e160410087ec84c320341304a3b8bae091c2e286f3237a56bc30b85b293eb00cc71b45dd8bb2177200cc019174d27ce00c8eb893d70064969469f80321a7a4efc01917ed275e00c93e8939f00646ec49cd803229924dec0191475109e00c8426936f00646b8471180321c4221ac019086926a600c89de836700640d949a1803254924cec019272d266600c93c882c700640b146cf80321b3a4cac0192b11261e00c93569307006494d498180324d3a4bfc0192c8525f600c8b2a92f30064b204975803256624b9c0192c090c6e00c831a92e30064a13496f8032527a4b6c019230d259e00c949692cb0064a3549618032514a4adc01928cd255e00c944292ab0064945494b8032464a4a4c0192581251e00c934c8c870064321493f803248423a3c0190e8d23b600c88ec927b006492b4939803247ea498c019244924be00c9198925b00648cb49218032466a044c0190111)))) (q (q (ReplayFast.packedGroup 6 0x218c72c80c11ca206fc184409b80fe107c2008cf303e23cb47798f170886090442b87a510c6030404d82071d3d03062c8858f0181090667981f10e7604dc02083f1092637ca103c13100fe107c77984010f4a04a472c83091c8e06fe19989d8818733cc0f884051e5a3bfa007c3dd001e04dc2de804109760fd4430880710ae026c0df83071be9026e43187a50ade01fc20f84010ada15ac125830518823a847798c3b0b863ae41038e590186391c30789d90bae0c442d9400f826e16f402084bb07ea215c431807f083e15b42b5809b07ba003c0df82071c22315a103c4010ada15ac75c8ba31d2e110c7af41bf826e16f402084bb07ea21744688857025221843398ddf026249c4b0683bb0f6d003e04d81370b7a010425d83f510ba234443087db10ae04a4679800f0ce6377c098889d06161a6c10e93d8801f0f7409b85bd008212ec1fa885d11a2215c43187a500fe107c20080c3087e3ae430082070d36163c0078443018310ac0048406813703040df809b0482081e1ee8206848304dc2de804109760fd442e88d10d3616448e842078e4235aa04dc241026e16f402084bb07ea217446888610fb6215c09482070abe19cc6ef813124e2227419b830b0d3608741dd825903764d9c492809b107d0f7609b85bd008212ec1fa8857110a19c487f85071ae106fe06081370b7a010425d83f510ba234443087db10ae04a4347807f083e10042a9800f11fa0f744ec833329ea3ae421f80c38dce396a060c1370b7a010425d83f510b622ec43087c710ae04a43d288710d1e15bc03f841f040e054c20083ed19e607c42b4856d0abe15ac301809f24fe474c15491d107721c0432b86590186030416680db0e2e06e40df81bb1b3a118424485571a164f8400784d729ea34346e38e30880b15ac2b78f2718763c12103c20708e204da103c207080a215c3d2859319e607c47128f2d1c2a01fc20f8e050ad215b444c8efb053637a2202c20710c21f6c2c98137008233cc0f88e251e5a1bdc70a83031bf10f76720843f1c51081e2c98405001e04dc2de885707ba01fc74e85cf1c3e3b7433b829b1bd209041034677826e164c74e960d0dc215a42b688988b9f164c3d2840100fe15ac2b78c3b1c16110c72c8de905362f02202c40500fd003e6a58137097616f4347885d11a221843ed8857025201042a98ef31b8e3a643398ddf001e34acb064593ab5604da2a9c137097601040a983ed19e607c42b4856b08d64714b3e84d71c95142601e92788a0f13ecb06450596c204da244c06305364cba200c13708022d847074401826e0fb467981f11a06125c7968f06852b334c53b845f19ed04de09b842100fd085e2318bd2826f085c09b8d031dd6369403f80730ebe15a42b6876d0ade10046858b0f09f6345437d85f70bf60dcc1bd8359083e344c5e989d9194a3b2471d8789044e0bdc1e88d0d109a21a440888d1052a16fc34c44019da601fc2008ec9080b01948034401842e110c767843f187a395c772856d0ad204dc7758da51a06090c2db860313de0f7c34c88cd11a6164c44984010a09085e09b8d031dd6369403f82170dc2107c7648ed3080a11742218ecf087e30f472b8ee50b6e180c393440580fe1d7c09b876d083e3b2437d86e11a063bac6d2837313b238ec686886911a21a642df8e00842f01fc20f8ec91da61dc43af85690ada085c22e84431a7e3b3c61e866c842f15b42b78840840f173c2c941378ad215b4a5c8cf303e215a42b586b511fd01fe103807f080a35ca03fc20700fe0d6467981f10ebe15a42b6876d07da04dc6c586fb0dd201b410b8d4f0fad04de09b8043040e01fc244827f1aba33cc0f88f2d1afa125ca22885710c222143ed925f060635941928d528913081c09b84052b5635ca202ccf303e2351c103807f06b21d7c2b4856d0eda362c37d867700d9085e1038d8b1afa39c43388a02840f1db403f83590ebe081c37d840480b719c402d420799e607c4796807f026e0a3401a8489042e124c2648e6d040d085e03f835919e607c42b4856d0eda15ac10b42079db2081c4fa8dca891301fc1ac8cf303e215a42b6876d0ad61222103cddd1d6a388209bc07f06b233cc0f885690ada1db42b581371b6a081c244c4cd042f01b4a868552840f04dc6da8d5900fe0d6467981f10ebe15a42b6876d0df638940368b291d3a1ba426596171c0104de6ac8cf303e2054c09b82071e5a371c10b8e24840f356403f8195026e3524700803302a638546f3813321fe394c3e9858920d249ba09bcd59006601fc0ca835919e607c42b685071c2a126c18187d30faa1e9444287b51122377409b90691c4a132458a407f80fe081c2848d8b0ece1bdc24445098ece35642b4856d111a354c259803f162e2cec33986710a112ceea438d58911b35642df868f0ece33cc0f88d4f1afa19c424c888d0d3223544038a031ab233cc0f88d1d1bf635348ec8d84940735646b980431a8922362b4856d162d1d9e6ac84930ece19dc5b08d728faf3564249868f0cee35cc021944510ba234442b812910c2350c6a984d708d614243398ddf1a8a1ede0078d2a8cef35642df849319e607c426584bd1aa635f401f8671026619dc1f184df083635d233bc49319e607c42b4856b111a22143ed88cd238a19dcb3e4767892633cc0f88d8b099235cc5b08d588913) (q (ReplayFast.packedGroup 6 0x84431382e49b3b4ff48db4d9595120d5a6c9c61b0b6510ae215829e9b1f11e42744d8b85160a1480c4d85a9ca3af44224d7d956a13e45db4d758e261c3c38a4d738806485a618c08b26812b3656695d1186135c608d81f1011135ae2de85c12356419a215c5d70855359621f847109ad358e3cb93089abb4cfc0164d598ed61d7437d4d538dba196262bc3c1037e081e1038c569a9f1dbc10984ec9a9b56cc2754d4b82d200b26a4d49b09b1351e00d8ba2971339e45c449bf9cf2305a09dc9bf02753516184842a9a872a240df4d2b878a0b841718067197d09de03382769473006c51c4d1d9db6336a68ac78d0809344e16682fd078a06fc1728a890bbe09da685c647059a0bf41e287950d9e06fa681cb3524722ea2679cf931cda3e9a65fc30904ed32d611e8381068e06ea654c4b70939329624e84bb257d318e3058c578e1e16ca51cc0111471310e6d186d90b6530f657d8cab09f232b261dc45f1925030e06184ff09ea32d2617ca771402296c1e58a4e9677310c59d8cbe97d708a44ff4a7b94f6117454047678ece0d9461f4a898db61b5c2d94a0b9512282a5f2c7110366148a5ecc18909e1185630a81be97af06ec6d1818897a7183c2d94ba3804606225ccd49b09ad2cee1b28af09653081410a8126962f4edc0f94b15952a53f256bcad71f492c460018b0f8f1e260c39f4ad7821204147ba4abf8006082c101899503c92af612a804908020d2c2b685b295531abc51dc78d0e7d28e600e89a09407082c4fac20303d127b60f081db037527ae14c92c6934710fc200832e92e7170c37c866b258d25a63548330863b0c742d9494b8d9e09624a4c793181124fe18a832a927b1cd421f492586064ac2472c00311c923fe6178503159d23362e180030bca1e7433488cc91db56f44b348e592960e8246dc401087e0caa466c3dd0b6522ee189802c9143050c016489d92621cf2449c3c1062613c40164891898613a2446c6cf110b15d412c4125840a085409248718eb61dac336411998c638fc08c48698b7e523a42ec8db07c5216ea42967c90875164a5d48418cb6268a3edc92109d1109e213809a8faf4104868827d211d1f561778b988fa70a0c14490168f8f095c3bf835b15520f42393c35b04ae1c9a3dec7110a45143601c850d10851ede22187bc8eeb0a2cad547718b8652623b6c57d0af60804a31476786ba0dac629417f82fe05423afc54712591d1e61b96068e4f0a4c4f69200857326a4a1b41b1857206c49b6470780d6019c0dd46e7841648bc8c4864908b11a6e01b88e4893f50cc0bf8490893b1a6c24e9009096a3fda24ec49d093e3fea34dc96920151a0e38587408cef1aa44f5465986e225ca21cc43b0872185429045dd91da246a2e7c2dd2c0501a62dd824e801b00340344593801a4ee22c8c00d1621163e0068a3a8b1b00342ee456f801a47222b6c00d23dd15ae00692888ad30034978455f801a28e22a9c00d1141141e0068d92882b003420a4505801a592a278c00d2bc511c60068682887f0034ad7442b801a45fa203c00d19511016006967e88070034a704401801a4e2a0a4c00d02910fbe006894887db00349dd43dd801a4e3219bc00d0e0d0c2e006893e861300349544307801a1d1a181c00d24990966006893c848300348de4219801a471a103c00d23f907c600691a8837f00343ba41bb801a086209dcbe517b904de11083a51c264b3a094c2e905d62982061caf109e22bba060c0c101862f6427c8bd6818713fc92240c195762af42788abe81371b3c37d407f8cb63eea007c12f03760582006ccf303e201fc09b83ed0802003400780b9007a107c06080c30c3a36d47028d4f11fa026c9308e0b1dea215c21f848910e2376c6f640c38182387c060856f00fe0034007841f026e100401e856b1876026c7028beb1c160fc426f80a10886215c3d288630806163421540c1826e1704007803d1c9d003e0068137001e03046b18d8e818304dc060947f001a36d2060ccf303e215ac2b484931d55026e0068137092e2faa007c00f0a0a003409b809b0b7216f46da8cf303e2078c67981f11c3e3834712409b80fe107c7088045001a100409b87710136276424483331c0a382c6da8beb07de110c42b812910c62b5c5d18df51bda050c05689a0813701fc20f8de91c0a384420081371c160fbc8ed8e58801f14146ca400d826e00342528b61026e00342528041001e0fc442b88711c2230f421f846b00fe107c1f68ded1dea387c6ca82a9059a1222007c137001a129403f841f00820fc442b88610f4a22143ed800f1dde0c0c77d925f1d5a390409d8e9a801f04dc020800d094a0fc4430880700fe107c00783071c09003e09b800d094a01041f88857110a218c3d2840109be110c0608d70801b01fc20f8137008210041f68cf303e2026c2dc926110ae1e9443180c3001e3cb47798eff0886396430080c10856391c103800d13b23a7c1a18eb31a922e92007c0c3026e010404d926110ae003c7828f1b037e41aa061c1370082100404d926110c21f1c00784251c22030c7318daf1dbe3a32061ce11087e04dc02084010136498443087c719e607c47968e5b1b4e3b7c73f409b801e33cc0f8809b080a030c7968c3d1e2d026e007813701363c6c6e38ea3037e215c23841bf82621004007807f083e3bf422187a50252) (ReplayFast.packedGroup 6 0x181c3e9c8df0c82190c9c382cb058607fc64494c28c0f005c3038045012e1f4c3cd932d1b2d1f4e20f80170006181c0228871012e006ca1b85f72971181e2fb8a4106c60e0449584890842107c4388655058a181c3cd8583237619b4100864109da57246f088090fa61f5c6ae849311fa010c59e8e4a8c0f107c21084890bee0e041b180170c0e2ffc44c8a0b05ea0bac6f14bff8bee122420f8871002e13b4108928d07023bb45ff87d28c0f41c48659021219a262442b87a50c0d29064958489083e17bc2fb80032c8a1e6c2c1866d040234b4321479594821e52681c4d709b6151c2484bff9dae4d6461d8a5a9257107c2fb88711a72068c49591b704222ffa495d64513b11e563ca8bb491f343d4861902512563f323caca2b05de2e5a2cecd0317910a0e34088f8802f4ed400b417fa3e60a0a00bc5f7002d05361b9811e802f005c2ce87950bf2393c2fc8795002e05349db8d3910e2384c00b859d019a031c001892f0f2a0d5c2eb85ef002e1e542ce80cd018e394c0018e470c8e50044b2817f0b65399e8818f850516417a72bcca10a722d52729c3532b3e24ba0a6c59d0f2a17e400b814d1c9f0afc9888e12829b005c1e1859d0236047406680c7000624bc0dd87950bf234e4438951b1bd2107c016932f0bae17bc9f5814d1c8e16ccac6806c9c272c2ca5c4de3958e5744605417fab8e1a34193817e9a27268c4c0459d824616746f1862d0c5256c43ca8017266612241ab8003151116766f1862d0c5256c43ca80171a26122470483570b3a2a22689cde30cd617e4334841f0c5a18a431795b10842005c1e1940128de4b44074826f1a2616cc33e86870e2214142ac84d100d91e5672987951c9e092c00b866d0bda384a654c4a1195245a2729c24b1c9e394c06680c7002e24bc72b887106aa0c3c4a3806f2c89398e7b7828b2081396e26a83fc9caf394c12580170686395c18789472c02104ca5c4e57802e0d0c1a280c70496033408e811b186237a25eec01b04e92aee5ee8bb506d62aea729ce4f059539468208e6d2271393e00b824b18930f0c334866b08022cee2f28980930f149452a87bc92f7567c4c3496b8a4a12f43de40178bf2005a3e3c47109d5168e4bd8b3a8a6f252c34f9488802f005c31785a2859f14dc81c4017859e4b4400b9311057e21c48c895790bee03340638b8c8a6f43241458f6a859f17dc29b8c4906c625ac16786690f8d0b3e1678537189217dc1b1431d80060c741d049c991322b0ca1b84eb082654a2167c2cf0f8e25ae2fb8eec8f8f4a6429b8df710e214dc00b80730bee033406380cf1892107c55394b9286e0bf44b5898b13920ba43e34d5da122411c13e90d6859f17dc29b8c4906c60b3a46dc14b03750b3e29b80171c9e0afc94c80cd018e033c001866b0bca260446d80031892195407c82cf011635745984e4f8bee14dc62483630a6e005c94c80030c5a18a42fb80cd018e37dc20f82b92971392e846827d219d236e59488da802f005c0914d039a062f3a724cb0115c22c1c91c8a9e9c8f0ac4988428395d20d6c56a427f809209fc1418dee9bb337640244017802e17dc6f1c41f10e256c45ffc4ed2971273e2f1866b0c52273a393c2e90e4d273e4e78bfe802f0494ad8862d0cd619a431485f7083e52e400b8de28faf1f5c8654bb18116251a167d0bb21124324167841f22552cce00994dc96632ccc5984b8da86e52e259cc00304a12cce5c683ab074a2ec2598cb3916622cca720c1ad128d38fe18a839c94cb31cca6e41d3a74a074a2aac74514ca155218ec2b5063a0e7a6a4cd49065d38ee82f8e6d22c538d62d386171c63371c0df4dc59b8a52ea29bc5f90a6d38b649084ea9b27190c6c94e2984522ba2712c0b3057938866328b550752328270fcd8b1ec641f4140902e805300a475e4ca5a57e3294965849c860315c41804e158d52260229bc5f727320e02180c7bf0a6a14dc5b842cf859e0c02709c3110c85310e62181be9c2340d482e905b203a04f48264df78fe240847a08285201d2416811890520e523e633f81508fe31fc447c828b05123d326ecce6904fa37da3ebd03b04fa422a3e9c7d70fa63762065c5ef0b65031606280cb0059362e6c58f5304fa3d22707d02316c2436a706d47f2195382e11083d09c0b1d943a14df982ca05ac0164d559e8651fc7b94c5d9e663ef41408fb0850f01246fc828704fe3552310c5b918ba1882700d13f16c2411a6fcc0491ace0a046fb4df5862a16ca184c04906112c2e5858e089be70a048394ded847204826f3c48d213d1bbe3778de69bd30f0c497802d0376052c1ab4de78ada1aca6becd7d177133b67248ced19b614c45b54de58f0a549a6f1c5052cbe16ca6c7c1811b1d37865e68ab709f62f126edd02b21de3f3c7808dd9a05641ec13f90d09baf404c7ae4b8780061a7c39f45298a522e1a6e8c1f10292135a46ec8dd19bd11a6234947a9b9f24bc1c04dcb8b2a168435f47a9924224bc6e34607a31647c2221c4130059029e30380a708861ea472c48fd9f2240f481f903b11fa411a6e3c5d30dbd2ab654d8aac9b8b322495b4dc38d120caa6e0c4010655168e3c785a29b7f03846d24db599b623d464a4daf8b765a2a6d3d02b28e643ba6d2d4ad0ece554c57447678ece52926b8c11d1ae1368e0c981951e61367e10891a68c4f))) (q (ReplayFast.packedGroup 6 0x30e061890a96332adc27a8bc4958b1acc6ac4ab39b0657bc1b388b8932350348d7490f8e960cb2061c4930186030417b890f29522c9a487c4f51a5d242e58c8c3d05ee030237aca73199e118467a460da1d212cc7e545579166265ca5d453d9836305c2818ac8810b021416545378ed61d9434689708a13476c686420f8b42083a121c3a71759085e55983a7158907665ca8bb317962adc1218ba0838b2eac5da83a717bd05ce8658fc9094a434a048c17f1f0d021603281c503b21e64042800301221a8c0b989368123071404285e70b8601940ec87990006356449b809102e71c547a58576810b07140ec8799084202140e282171a0e076409295b1083e021c2f386ed0de615b4359860d1c1902462d385370c65021603281c503b2170c20f82172b62021c2f38d590122341c3708e0d0a7a183429b82510e2a19bc284849315b226840b985570ee20212306c991121e242c484453d8c1a183c7a58489014d085e0e28003042e1a8c29e879723661bb438a82050ad914f60e282170d46000c0ec8065083e179c37686f312ce1c5429e856d08a60f0c73486f51ced276666d8a6d08c6337210bc00303b20714a8885c3083e356410b879728aa101436789d90c1a183c05349a196b2309210bc1c503b2170c20f85e71ab2085c6f1800306560b04a6e860f1be9085e73a8de300ca50344d08217008e2b6210bcf891c1a3a9c10b8a3906ce360a532c8ef12aa25066f18e75134223ba0efccf505ee326a0eccbef03be022c0e282c10c1e000c02381d906e60194092894104a2276438a8c89186629940b995ff01d23874ae281f098670dec0018169005a0abc2bb4bef83be07140328125080e170c37c80030e2a268c5eac5752c91077e0ec81c506f6019449b41d9838a01940ef81d9012207141b986e10b8610842f389d90de21be409289410ada000c12885b30cde3224284849315b2299419095ff1c3a1d9434643eda1d212ac87241df8d5e3a320ecc1c50df21bdc2f384211bc6000c3708bd513aa277c03e87410cde14242498ad9255e077c0ec83ec97ab01945bfc2c10c1e246a5acc4af095643c2284cb591f1e40cc284902496b351fc7cc8ee321e92d363e18e3296572d345bf83a716b12a4e83d90f7218a391488046f5917247cc6c146ef8dea1bba10bc2171b4d28a62818b6a91ff28a447f889894532a4c5144a97a06651fc87a4a9395260bb417c8a4a952730cc1758a9691ff23fc17682f92a4123fe54982eb11fd28a67788bee842f28a45ea8a291656085a756c97108b13aae4aa82e4807b51fc01e4ea7a05651fc877403d807a3e3a750d0232b56436a0e2c1c524a23a840e2879307b2080403292b11d474284a5c4ea180ca209274fcbcb144e118c5e44e9dacba280222ecb6d16c611745b54e9b9e964c5c2ba86329d3350044b24e97805a0c3c1ab4e47861a0e7c3b1927a9483408ca3f90da814f2904a3f90eb21da41d487780a72165301627d8cd6838b01940e292b12b62428409292b10ba6170cace8825297215a421741c580ca07142108e4706c63012723c0652562175c2ea85d31002170cace81c506aa0d4410895b1061a0b9422c8de3057a2b6c21d8e469d2709bc2d94c05926e38320e2c0650702170c95885d70786101c30485d50ba6567441285692a96071421794b8838b0e041ac80651bc624dc60294dd038a07b4a068b6d142e2d546d68b629d2333fc64f83ab16dd3a36b138e7f8c1e0b024acc5a712b139ee5008a7709f629ba73ac0152559178658d85e10719379e2498de69bb310041a84c05a58a3762563c2f505d6302c60284fb158d38be186839c9bb3378c023809712f60c84a8d41e584020792012c2fb00490ec611083b093e7000c4f94243844e090a476c66911d9177630585dc801f00e400749e18a8e2782364ca210d91275ea3789d6939b165c4e6474b8b4e1d2a4adc00312b525ce3878e3e84ff09fc6ec41b1853225ca076c0ed03611a0e3c986829b1b1e446c640858e1a02126d9c093011a000c016430984aa0c222b1c21f1c5d138629984e080430ef401043b18ac60ec2596c4a716592f9e1dd8db2848718e45f340a584860292739c6371f3939c617d94f88c133ea49f544078c12101a4b6c00312d9255eacf895692ff000c4bf4d9d9f92432c810953721b13026604845f19a6140c57c4c099402140c53b4a3994b630ec64d48cda9d62f22032c5f700c9181e0f08a3880cb181c31480171bc62334022809700ca034c31680030cd60ae499694b89473076c2c848cd8bee23320e4cc0103922eca466c6070c52005c6f1800314720efc3ce938703fe19a42f288cd1302537421f8c09258a5a3c4ec4a399472181c1c08629002e000c3168a890786378c33586690bca08644c08c570d12268ca6e92c51b3939be60e8b3f07522fea727cc9f19421a4c64a4a39884233a430380170bee2b6c001866b0cd217944c08a39128a3836706902094730f1451c843f0802025c023832c9c970c441944e47928a433486890cf20e2029c8574945a5222512709c36d14cd378e009927c9b27139c036431d815a530c01681ad835a0c726aec16f26892ffe66d8cc908be29b259ed49b056a4f72520d0272052403481580a7203516ae7d8904b20a2413402085aa9257000c6c948fda92240ea3ebced5193d181e2f780031256) (q (ReplayFast.packedGroup 6 0x194407a82e69b4727e4519836b1449361e9c185b29a97135c26d84e325b934766d192869a3739b479f4ce780f629ca0dbc01b036e1c1a665c2cd2531331e25784b11fc132e67e490cb21b2377c85f4cb38b8a17f2655c7151953184c30b824096bf4fac5af4c8795521d8ca864c839636108a640c07b044a542234ed52d09d91a5e0f8958a8b131a742c4869698d3089caef4b4582e2352a295c52b27e22d1445281f7112a4bca5d8c97103512ebe383932e96bf4644a9680868bbf47048c884e709d2177ca964b4184be09c458d8273030a597a59bc97108a52cae2839321063d14a64d785350a5126ae6ba839c8187030c63883a9198d07068bb81c1095a26aa58fcc8119420e945b84ab395662cac65983a918d12bbe30b8eb284c3137c13044a18942453a559cb2b07560e946434a7f94fe281427d8a8494cb346c694494194b6118464948f98ada246a2c9c59319e9181e3038c969027204c47c88ff89e613ec57d48f995ea13d4658481399722bbc2808caa8c0f2ba427d8c9e8b2713e46dc8ce68b23334c66584fb15f110ee5ab8b5308762ab427d8b7288770eac64141e58c7218dc5a041739a3a3b6c67284f51601052676e8cc914da118466e40c396a62d7a053c31117e5025e39a872f1a5d022eb1387a10ad9021635485b280cb08240f2406391ba302497f8cf680bf021405c8421083e019402f83bf078a1dbc1028761042a1dcc10991b308b213b40318577017e0efc73b8ab31cd21bdc7448b370145018e1e183c5077e0e046148ee480c31bd473b405f8006021402f8061023a046c0f88bb080c3017c04280451dc6025a02fc085008a107c5d7805f023a046c5d881490fb6030c032806100c6340435a8b1e80c7021420f8baf1762033c08d85c500ca1084400820f258e3ab4755843b0aee49449ca92630a361d6464884d280c30214022841f175e017c08e811b176205243ed808b0186108403086f71a021ad46838b2702e50186042811b023a022c2e28baf00ca108402285fd258e174c6f4806124a252e2030c3811dad017e06180610b8a0214032804500be34043518a6480bf0214022809700be018c2e28baf00ca107c400820f05723aac532806524a223fa030c085008a025c03180610b22030c37b871b083e1bb437985e71cea108435986a30c2a029c2c983288b23030c0428baf0b8a011420f806510020ae410780970b2217140428065008a025c20f8baf10020ae46cb94132971164635f8d97262a01b2061c085008a030c08e80971282164404280450186047404b8e75083e181c100808700ca10847798ca9213e4a7424586870b4e365c08e823303c23b3c99545918842021465f80450c0e030c08e80971de62b6403285911b2d164e38a82b5063d164608e8f0b13b1030e3038085083e10842c88593176205246e8844b1026057403294390185204e21080850b22164c5d881f10292181c0a386e1213e23e22c9c085008a025c771841f0c0e0214022809700c2021c2c98e7500ca10844098d871b2e06ac245909f25c224ea6c3c813083e181c0428045012e01842108ad9010e057468e4813810a011404b84211ddd181e04280450c0e047404b8813128307746cb4813810a0114303811d012e39d4032820f08423bc44098941253a427c654cca9127525064098085008a047404b8065175e107ca1b876b128232a61198d9690270214022811d012e01942108813195201b2409cad90406080498f8cbf195234144098d868c0f02145d780450b22181c0f88bb11dc600b25d7c0c71bc5181e04285911de20194400841f008a2ebc8d9857d0eb21d743c884592436181c04580cf1762156c0a481b30a49181e042857d008a181c04b4baf810a1644778841f008a01b46fa80c7175e2ec26fac08500ca083c20f80451cea37d2778c085008a3bc408e80971dc60214022811d012e1084779c4db03c2365a778c085084201142c88dd11762025c2c98ef103ae365a778c085008a10842c88dd11762025c777c4db0c0f181c6cb4df5a9724fac6fa83d9065e1d6c3ac831f241250da2c8c20b023616425adcb5b163505ce04881731a392ebe0a487da95e70f0c0a393ee959f4d6c5d78acf05d22bca46dc02d028f051c46d4eeb96c24082772c3c306c639a2771cd97008a075c0ee8592995308d46cb4ca58d760cc224ecca5093a12e46544baf85ee2eba1cbd4dd072e0b026e4d4e70b4e372276fcb0319ce13ec67d4edd94da337464a8cc90f123fe276cd0231cda436a767cde31d9e10ea76bc0911c193b5686584b11f91142628489888a2b145426d4ecf883e503447746158c22185237acecf0de9228eaf488a29da7124c7364ecfa45a29d422f8cd09d932f045e58461144d3b061189414997f43bc81591072a6e3f3a202c405197d3af631c8e3284b3000c12c4ebb828659ba75cc45508a65034101821118693ace38582bc92a7254c5e44eaf94022c0c2318b009d270f0c369856c9beb0e041984dcd8f1a1d026d3d51f15da0bdc5614d439a9e310a697c3c31a8500668d78d77281a1d9400c4d0d8d5e333e3c6809a987b3c442ab4c33aa9e01b2451c8a3037d23e647c8b611f5e407ca7d9032984b4e3ca064bef8c562a245efc5750ad12eb6b1e806c97570e5c5d0cdcd063d2d661588e92964f1b4c4ab4b1f9a0e030a485c4f3163d) (ReplayFast.packedGroup 6 0x389240acfb103223d0a3a4c2392a090fd63a491b2849f0fd47d98fc51fe6496412743f59cda0fd47d688151f693e965598ed89427586c5098a1f026e29627d1d1af24851b26364937c9e5f4bec459917c812f025c1c04caf927632bc280891c893f1684620849e9bb300dc0208f2e99e70afc0914bdb97be1ce46ec4bb58e962d145f94b9799e63d7a515cb97176a2f6ca028a2a91b70954024824905b6099415788da9f3b140c6c146ef9fe21bbca694f9981923e5e068802c9b2b373c6ca83809f271cbc39a86a71e7923f612a804911f93e2ea6d8f429f0f305c1788cf49efb39b48784f6d88aa114c07996869dff277c498868c99e704146794c218aa207b2540c2fb15012d5e40c82e283cb18dc31c8b5703ca0eac6104a5f94be3bfa7afcf4716c23df27a9cb1b04e2176c033845a9e9b46445248c469b3f1d2c8d8958f1b3d3d2e7fa8e6d1f6d2fa60778be888ef1d2c23b868c8f4f1d743d3474b86421d2a2d4c75b0b513d261008d2c9e7b0c244ef4bf1844a2fc2798cdd909d53cb695c8422829305245e14e139e0238447368e129e572d9466e8c9519be31dc3c0813697df0f0c3188bee9e533fc4a4c8af69e4f267c78dce3312811a562df869523a93c5e1978747213d3c4659a8bb32a8a2f2a787c40325613c36001863112621d02783d14d1cda4132782c92f06ad3c068268b6122993bfe82995ab22a905260a48a6d00f62bea77ed04f1cda45424d9cb350a762f3a480c9b31201389e5448e269deb284c5474ef380563322717cce1192a0e9c63b4b7d8eb62df2621c381177347040364b8ba09e2d848a8424397da090c5dc4901920245ac24b9170970b37f45b1452f971614bc5c24429802210a25bec7630ed6310a24ec3210e8e12725bbcb7716f9384e85e911722be04f48b04df7880e246a6ecc7630ed61dbc6214dc381ea46448be47478e8e526a247d607236a123a1ccc0b507320af26c3cc9b2a062daa5dbc7131c5d15be0f081db0add2bde388852495af0c049a98cf887bb0f7457b82ee939f24c439f497f801a06ec058802c928b2b5c084810d1e5523963c7897f0cd911a67cb90e1020e3d6a177c3dd1b0d00a62fc80290006273c1778bb7005249dc2e186690f3617941b183c3000618a44c08a891bb10bbe2fb802905de37a42f28bb724ee19a43cd8571002e000c32a85831302080c10291b7087e251423442ef976e00a46fb85e524ee170c334879b002e000c2c1932d1b4218a415f81ff040208144728b3124821f1c17790c888d3432c86890d91f2a16f42344da39c26368a51ac017128928968a4914b0e46451a511ca35144a0e9c5114abb9b862aba301c60315753bc61df8ee4987b02d461e4eef83c64d1240ac81525013b9e64d931d19ed3b76116822313ed3b2e7659138976f00a45db8003139d2ede76e85f9000e2eda76ec5f91bee3bb2014c5f90051380646e941909fe13f45824d4b993e331e64d8cb98a062ba245dd20911760e72038d209073a0c4c1d0802d0412082c0384bb79132301c6748362911f1a9435b85b289cb135c2728d4a8fab0c7ca4d8ee68f6f152c4a1479581a203244bd44f1847a13c40694063842e2ad2014c5f700c61e6c00192770052171c2c18795040219b41b190fb0c851e56014841b0b8e018c3cd80030b06080443891e70cda13b4321879521f64a623cac79b237619b48f3857b24ee005c3ca917907fa004c00395e905de1eda3cad2770ae2124c26584bd128a1e52177ce0105de1a7427d87d5176d1e567ac90cd21a63f2483b888e8053018c3cd91e70052018c93b8583040221c41b18c8306a900a62f780630f3619b432091b3040246ec8f38871265a49dc00b80030c86108c65c880909d600a43ca958b059532e693b91b11f8639ec4a28d971db91e5633f868b1972331c3ca4ee396ca32541d28c768f8f42842d989a90f8d2aee2dd91df23a9197e55d865f15f60db46584ed5887e146a709ced506ce384a76ac9ff06d2283a700cf8b1465378e5098a78977b043448f4b9d8c8e3a622ffc5ff01a52d4e5598b4f09fa030a57bc2b50b652abe19594cf0661018e2fb806285df2ad41778aae91fb0594183469d977a0bbc5ce45ff815e0adc30d406380c633a456d428f85120a3c7a340638bfe17bc34e8ecd0bfe33a45768ac3002e01b4211840b1582018c17a90d08d3b17fc561806d0bca23f420d88710d3a001a47ec5ff19d22bb4561801711ba2b0417a8ed48c43012c9f680d302ce25922ffc871092617942f7800311fa17fc44c85df0d3a11dc20d86208bff23f44388b53084617fc58d919100de05c43238af696a7179420d94b90d3b4fac34e45ff8bca17bc2ff4af792ae243e01189648bff124c00186551bc617fc2d986a9121d2b9e32389d691fb001c77646218b6617fc32a8e010c4223f2556cb4f1536140c0614a9b95362ab457b83a515cd030e5a980c29dbb3ca486841b7803a06da3dbd0d71eb2434486690211f2a433c79480350f6d3b6e7b781911fbd3b3e5818a0108c22be2759c5c707f932e69438cb896ef13ec5bb4ead9cda44a273ac24919521aca6fac45901e64cba3f8d02b1ec20a348684007800e37dc3f88f3c9bd33ca47d190d09bc7380470686211cc640ec03f8f6c998f331c7ee84b32281377e20185b29ba3171c9634db986c60b9e544835481eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d464b4695963228aa0a4c56d0de202c43c88485000627541ac92510dee594c16082a10d5606fc31587150cde1b8432882dd17b23b2438b89450d2a24ec0a44945926e2a5a34ac695095e19d44fa46958d2a12bc4fa46ab878a02fc41788ef172e28aa2b6c4851e59123e3c883c51d5615a4377448581621e4498285eb090a000c4ef82bf0162494431593a10b8617ac0018931053209ec3c8861d06b21a9c1b8897315a21d04b2985412b16268c2478635000617ec78b91b304023cc4409856d1a6225145238e330d55251653f8afb05f62992242c0b124a2048c24246ef84061602242c0b10bd6000c4ef86a70b8624c43c887410a82149cb2985fb0c560d648d9842303fe080464488091352102c2758485091e054c2af8f2b0a0229dc94f84688d570e94642456d96ee2a8a1bdc5011a6903062798a06816302c44a280b106f61bbc7f880cf017215b49588df7105e04e4568814502d21aac060456d816217ec3d085c306f61bbca4c891b0c16033c15f8371276e2ca41d0856d176a4d2c06785590006108c20984e3128e2fcc0b484d297e71564a698ced12022acc5c546ef81622514377837b057e02c448d860b2822170cb2480b917e61bdc37c837d06e60c0c69580bf105e04e405188ef03c63eb41f68e6c97e702c41bd86ef1236034406480030172209414c8371139a1e842118bf3092605bc09c8c5897e7000ca69806d0826102c01686f502ca294c65f46ef81621bbc4a2c3bf12891bbe1bd80b10b86246cb2493a10c161bbc181882f15a11bbe1bd93a10162209413d8ad11236000c14c89cd06e21e8415f8bf30dde124c2118c59959a294cb3c46efa7422b44001958b0dde3c5c5c987bf185b3df48174bf3904a09ec2ae8559092630dc5568a531db12b4605c80bf0272028c769958a959b2ed420586f495972b345f98acb15a12fce56695d1185925161bc8df688d325142344bdb850a09f47a34bd7a9763ae25dac9591b8e23e25d1cba3172f12bc7444b4d9aea0e7a523d0231eb637cc7d44925878a37da1bdcb7f016302c43c983bf124a0dec3978d7286f702c41bd879317ae3c321bdc92501621e4c1df873308060dec95849f5a0263d12492c37901610ace0678122816302c400182b31e5a1bdc4ea8dcc816302c415985750e721ccc5948403124920b6b1984da856720b42f582b30006277c14c80b10bf6170cad989f5236252e24facb290006277c15f9507019a031c31589f50ca624f42d48d8500d927d6ad980eb263e01b2488c0bf1cda028a416c5c3016217ec3158b2900062f6ca5c42b3824602c63158003056602c438594112b220afc4168911062a1c52488d5910782170c958959d0ba615a419081ec905b02c415980030bd632f44ef469b91da15a2245c4590dce27d2058c0b10566000c31585c31e5a1bdc37889d50e2a37342a8848b019203446c2817289170acc00180b11e5a275437b8dcd0aa2149c37c8fc10c561c5437883590582108c202848b11de53747c4809917e6276474f86f515b24bdc6eb840b18b21a6c416448b85660b042a8862b0b860abc9f286f50006122c7538051065e24ec6c28de6880b38e458d806f05ba1012058c2b30162000c2f589df0bf60344064847729ca2d3223bc6a7062e3c8a058c61d0566000c2f589df0bf60a641608a47122253740588477234e1bd45298ea692230b045238003055e4f9437a8cbb04f60dc43538ea7091601441978317293600b484f8053172e38947af448b82ca05ac0b7832113ae53942458910969b1a9c5a6832f0e9601b25a6c16f00d911dea53863506b21a9c3d3855115da2d34a8f42b388ee367c001862b0e2a38fc38583c10606179c16082ad0566108c3299541081e2ed40b94e3f8e160afc71f4d9f9e5a0df423b80030bd6277c77b800308ee17ac4ef82c1055a294c83188b31d4e3804a5c8d9f0de93c468d386f49def0afc4b94c35a43e3c425f9d21f1f052e8e05f882f1cda37ba23bc47717460dcc7964bd78baa108a5d1c477000618ac2e18ba3057e4e8479686f713aa179c38a823d1b9a2f5cac58bf31e2e27625f9d58b197e3c5c49d4ba388ee000c1608f2d13aa108c11e8bd91d3e1bd44178c250816103c18194dd174630d25ecc9371d4d291e77b94ba8abf2be45008ae91b5a2c0a24eca4722f613f45c9447786e2000c2f589df0b8624c431586a7047a157c15f93a11b2e12745f98f0d0b521d845da847717b12fce31580030bd6277c2af82bf093a08f42e18bd797ae1d2c5f94e25923e4154a0e906097af1ce46cb93a10006277c353893106424d1426080ab01523bfc488876f17ad12769d086a7053209ecac58bf329361a1471287a7093a0b845c98ee31db1389605c93a12b1604e42fd8569084601b4275966d2a81157e11e80030bd6277c35385c312620a6431582c11fe6389478687a70b5235243b0847702d205c42af4e259fe608f400185eb13be0a643a582c113be1a9c31585c317e605a40b884c11dfe24443b789a90abf275ca6e8e25003602c42af4ff38bf638027ebc81905bd3f1e7f48fc71fae3ffc09e90009fc309940164fdf862a53727eed00d16c241d2565c4f70a062b2a7e2d23705c93eee607802b180134a66068a78950b2a1465882fb1a513ed617d8c949f5b078c0b789a103893ea686d90e9095e3b627d3c1eb2526) (ReplayFast.packedGroup 6 0x2494355837306fa040c01780b5277e01346ff84bd0aa2106c11e84e71106365c9d080d323ea062405489a92bca3c4205ac103065e1ccc03886f10df22494355837306fa000c0178359058218344f9896711da3f7c18a841b016a3ae24f9c303040a0854a5e8e7702ba3c42306c7330c3a0f143648c25037e18d416e89a90dea05746ff821b0c1a3c2c793460d8c1a27d24b9c5e71e192496038837d126d11f63198ff112b22734b2689f2887b008c0a8847d087918268c8917d1ea5127e22b8b1b1ed9123e5f48971234d029e8838723220501c60818003005e172c21080710702200495892672b3a083c20d882507862a24aa585690c12029c24783fb1bfe135424f847d0d2a1bd44d4448f8006172c9df83fd0582004c036848f0579029e0388801070200bc2e59267104a56740018a89041e040c477848f014e0fec6d34071853200bc21081030006172c20d89250c662564305860f12e6284c1fd8a1513522164a0993a100e1285601789250b9639fc3194a13805e172c49286330c1e281e9df82c093eb29b466e8ef3192926a67e791071ec240ac83d85bf03223ada038c371065e01c418f4973805e24942e586330532000c4e68ea922f6330c01785cb0c660a6400189cd22f6106c4b988f7142925ce0018633139a29448bd49258bd600bc20d800313be24946ff8f57297124962f5800313be18ac017841b0206172c2f5832f27ba1a142738808805739ec76f860700561642053d68f014e0cbc4aa830f13ad24668c0802c91ef23ac25e876c91d7139c274875b11d5230e06993a10156188618f92d707410fb617d8b548207230c0b78321005e37ec1f688c31462188402f84c50006172c20d85e711ee37dc42c81031d7d0fb6310802f118613140278dfb0b960c8448c82bf1106365c069855f015223bc933959d083620941f68dff0279246601788c30c420e04160860f098a47042e586331bfe52e2461ce1b005d21fe2df8eb6827b469c37a90c521fa440409e90b48c4300bc1be8321053218842f5841b11850fb61f6887e9187013c6fd80030b960ff44e1849302de23dc2a1891b12b2183c8d68b371185188614c802f06420df42f5841b1bf6000c2e589c311ee246c4e6862091ef16a477f48c395261bd43b6809710ff437483990e31c8a4302310ca8b0eda294a2afc02f009e37ec00185cb07fa157c31087a72c912166001895929322cdc37a402f805e205614e805e8aa74f942a946ab86fa017a34acbe908b112967e79101094a43ba32ec6f5197d06ce0d98af68b0b024c6d982af1fad157eb428b448aa73e8c4f1450f98e657fc71644859596282c1798d3e88cb024c7458db281bf58840d48d8d01bd114645982c0888b12bc05f4095812a017a21dc99f074a0bc45fd43838f224c22127cf87193506c699e82ad26d502c62b39428807b13444168490805f00bc159803d1236183c30585c32c9202c40d887970dee17ec1818e931a560e0a0d8c02f007a246c305860f282202c42e194992ca225640018825053227340d8941329a506c614c8371036215340b78d4883630b0492881b1172638bc52341b19e2e078c95a8900805f00bc0588003047200f42e193051a0e246c7f88959293259243ad87610362209404793b72b6610bc0d481271862108c307938312c210642a98f1f0faa13ac19781f5897e52ba017c24f0162494401e802f0dee209413d83231236534c30791ad09260c9c0fa8ed9153610260a48e6d25cd07d675481f5081239b440a44099fc606447b9424f807a00bc37b88250532000c4e6891a805f00f401785fb049e37dc1c1c3bf017e23bc5d1424f8bf600f44924103878220bc598409795362d44061843b09f6118477a402f8162025c92882bf007a209414c827b0006187448d860b139a00bc08184db049e2e4c7d284510741093e1b88f1682074e84928829906b24d14ac580ab09264e0c0818a4716a22a6c8dc96790866079478d4103a68a02ac9c193a12b16124c14c827b06b245ec2198371146e1b14081846503eb2d44a598de282073c1c71d8b5103ca1e0432e88c311b21bac3918c0d14b2287c1d28a68805f1874058803d104a025c15f891b0b86526414c8003139a1024293860b1b2e4e84b24895924a209ec1ac8371065e0c1448c831f0ab60e0c1d088bb0926135c0cc820b005e11ac8d381031f123f7412784851cda3cfc0c8855e820745ec7548a3723720cfc41a88470ada07d45f381030b0a1114071850f1489161651f8a7d05e229722b6cf5f03223d2a242d0251eba491c75b4409a742562c2608493268a02ac9c181530a4e494414c827b06b20c842198e130812291c5a88a9b03ca46e478d4409a2f61024232c4651cda414c7a190110b7a5462232d04922aa3dcc84985bf033d10265a887812966284a202c58508121eca0a4d2471eb9025e5bf803d81624c540588791260a02c43159251090a00f400185c30dee23dc04b403d807a365c9d082bf0162121400192510f2218ac2b6871513aa38fcb29814911de4cbc523958b15b23b8a1f9d03321020a047b3414982924e7c16f414986e647d201ec0b1090a000c2b689d50bce1bc437b92510f2218ac2b8861d06b20b04b2982a10d5606fc31a814911de194c7c484412366108c10d84052a8230d434a8dd7007a0fcc42c887f08ca38cc5748c95128b)) (q (ReplayFast.packedGroup 6 0x4f446182af08323a62461c60f24ee08d44778fa715b6011a09ec49f05820cac188830d0692473c1a58e990279119601d83550662119498a8b7e8c9f168436b95b486ab00ec1aa8631066205bc327805f01862b0a327c32b06aa0cc401d816f02ca05ac00188c31976276c32785a1062232f434284650582236c157845311db36cc14f446591fa0324232829e91b7537400d8279053e107c6c948c3865618ac327868b134a114690784508867500413684198ed625ea1aac03b06622564a6a8b7f02ca000c47e81dd0192075c1f7829f104905867088fc7007e51a440287d902c204cc098911e860f09540248306808f37ec5f0403b808e00ec412413d955e53745ee8354807700ec09e969084df26cc3df404780760de402340b7acf238ec73c89bf1712157c1798a1a808f00ec1ea875b00060cc4b48841902e20cac023865907a60804341830d0eee086c05b8b7f0bea0d5412a861d0c66230c24984330dea59e4262841b09ce09ba461d47d04f602e41aa8493091210cc37a88db1186394246dc4c50836139c24248c38dea124c2118f5f1f86065446187ed154a513455548c38dd241845b0916490b70c3c188885a807701c401d833081874b1c003403b816e030c01d8e1b098a4704a5c403b918600ec03888db0076209405b803b0186230c038832b0622050c001885b02e223b2461c03b15b5216e31889551d31030e01d80711186030c477805f204243647ac8be1104a16fc01a8e1b098a1c5c8ea849310b6434a061c0710076000c06185cb25da11f402785cb0656050c3d392c713ad030e01d80710656083c06148ed9b4e2f8246dc8ef17c1230e01d836290ff17ac2d947939d5a40e2377cc6307411a0e34193cd27a21d8c3b5860f0bea34ba1a6cdfb084500ee05b803b0f420d32278cff129322f921a6c07112b25354198832b083205c4023834d09e22dfa1a6c34d11f1011e5bf895902860c7c9a282bf01564e0c48d403b8076011a137cacb1a7e4fdc505403b80e2000c37780b700e20cc470d823d092618c497687a7098a013c38b832b028609ec96b87410ec209bc1608da50f26294c81090d91f2a434c01d86b08f27236c4eb426f9c36013c9a282bf09e2230c6a3841b1ead011e03880030dde09bc16080b700e20cc402381710656050c6d28be10f2636cc1578a528f27000c14f85eb08a6277c6db8f57151509be0388331008e05c4195814304f6000c9a2826f0ddf5894327c5eb13bd09be05582bf252a2b4405b84f1092601c41958d471186526c36a84e708161bd46d28e50808f02dc318862b00e20cac001804704de1ce42f593dd120236945f08afb150a140c5768a812a3d1506544897c88a70abc7f040b7a4a202da20cc331216e012c5bf40b7816e01c419843978eb6595205bc541016e2092061c14306c60c7c5f088ef01da0ab49a282c0816f01c42a08003016e024c061832b216e02340498ff10bea108420f949917ca13443b68c40818737ec05b808d012601c4001832b216e050c5a284c10185098618f80ed04f1030e0498071216e124c195808d04f615044ac80031236259c14d841f12ca182c4759209063e0ccc13080c315163ea2061c64f018502de20c86ef0eba1d643ad877700e20cac2a089590c3a000c2fa891b2932183c1cb830d28fa1e4c70d841b0afa114c3b68b45043607fc101918f016e02e40f2c02b1bc62d4406181e50c9e39bc179937f1c6625023c9c32b061a17d40a1827b0afa07fc101852312b6469c160958b092611347d48b8b12e630ac49282f11f7511366f18b510186193c73782f31c191066377875d0eb21d6c038854112b23fc40018dfb0846246c3b8860f072e51f43c98a55083210cc2268b450ab51e4e8e091cb05810e5e1958aaf23024dcc9c19345072d1bbe038832b028615044ac94d51fe2000c2fa8967236607fc1ee8b2b157a0a7a130c6ef16c2410c807826120791bbe89b908b04c244ea327ca9b06d638822a0c79122da150202dd135225240e402d912e8b9f29dc17d8cfa8a8337fc32780030c5618c403885cf00e21e440018331065609bc0a18e1b25ae2f843a0893b0a82276c494464f800618ac31880710b9e37fc001836304df18c43158a892bba0cc4b1290b718e6277c02594dd0c9e09bc9e745cf8f220cc419581430dde011e1958331028642dc639958b008e01f4160829f0bd616cc18a85cf08011bbe2bf965304021d8c4be92d68d074f3413182af053e0d54049892e827b04f4377807106de00bc3c98f0d0b421a0c2e5887f065d1bbe03883790f260efc3998f0e827b00bc2e58ecd02de04f22afd5ed19f10f6620884e6827b00bc038804f0dde0afc6cb80d3110602a41bc83210abe20946fd93a71386000c2e5862b0b521e9c3c98eff07b223b410086f51e6204f424290e0827b121409e46ef805e172c0388dfb274e270c00182c10c1e18cc3c983d904023cc4a5c445388a611543ae86ee93e733f42308cd49283250464e46ab9fd23dd40c886aa92e753345aa492594f2285c2998a708c9b1034326845291db1034229487f863e526c00a8e5a8d5741347ba915b10fe4252306c68b029e123a0c4ca7919420bec67e4103a7da0b8c50180d2816b000c6cb81b30ab101c6017807106fa249408186f9016a25ca081c5cb1bee081420d815d10b239da05ac0710de2) (q (ReplayFast.packedGroup 6 0xac194840104f618ccb2486b50006108c14f82ef0eb602d434193730faa0e3205ac49304f22edc8e084688117029c2e486a9069a3fc44aa82c1017204e401583290c66182ca4c86b5000602d426980b7251e4cac307808b18821b74a4d40b780560ca405a84d3029e029c2e486a9069a3fc44aa82c1017204e4200827b2932592424980031b2e042c04981030c1a13c437a80b68217029c2e486a9069a3fc44aa82c11b2e100413d94992c921ad4249802b0006108c14f82ef0f42106423286f5188e09e49e580b6816b029c2e486a9069a3fc44aa82c1017204e40158329080209ec35a84930006149c25f81610f42022c05a80c901a2078408580731b660c3c0a386df01aa1f6c20586f51e020f3c7a58e51079204640c985a313fa2bd43c087ae8217029c2e486a9069a3fc44aa82c1080200ac19480b9027212fc35a800302c21e8405a81e103b6149c13d86330c165924249861d08460a7c46d8d45159a4bec78083cf1ca23d7c2b683c90232168c4fe810b12c62baa05ac2c1069a029c2e494992c923fc401580032742365c05a82ef01260a7a234ca8b08d23b62177c8db0a0e0bbc9b8827888d3347454d4161a51e0f4c2ac81ff1e5100ae1a6802f014e00ac9df8e8c8057029c1918327069a00bc2a185c90c3a000c24984c309920fec35a86a91fe259243198955235a0b04081840104f60de414c841b166e0584a0988f715162a4c04b802a82c318cc43e885902c2294c296910288030d3405386b510490d36053834d080217e42fb866b0cd2146c76a82050902160c13f813a8803029c00185e51c290f3e2529678869b17e405380030dee179433586691302374c21f416787860e02055c1f502a1029e05380ab0c5e00ea055c1670bf202aa135d49b04d64f72055c05f015508661159319021d02ae0b385f902ce02aca5f879b0c5a086419583311bf600a421185e50cd2236c8c8421982ce02ac2c1820304021e6c9969251014e000c1c0821905824bf46cb85e5265e34b44c042198c5a18a492883811512160c1028201297e1e6c2f286690432260438686871a5a268c4598b5b069904a60948a428157059c2fc80ab0656059c053800308d20cc419581430c5218b42f2866b0cd226041e786890802106c1438d43113111a618a8b3a8157059c2fc80ab02ce18a431680a7000611a454485e50cd619a462b446980060e049c381ff0402322475189808157059c2fc81670c5218b4053800313ea0c8423482bf08e24d1405580a925fa286c1c08aad07862c2c50f8cb514162b2c175890488e3012c190938911fa03246ca446993ea059c053800314360e041e185e50cd619a44c084712382310c505816f08d1287e44c8ac314924faa50dc6290c5a000c1df93870f3a080433487c7297127d61978167014e000c4fa8c49070127d60b38003077e1e742f286691a2511a6556846893432acc77e43cf865600a4a5188db0a0d059e01d80a780060f3c2fb80a70c5618c43c689a1084d029e2f385fb0b86256448d895513ea01c4053945502ba1b4c0ff9383155d029e2fd89f50b86179c4ac8955293259241e781670842106c42c80a693eb0efc6fb8798814f0f3c1fd85fb00e20cc424984c50996029c477816916ad029e86890e1220e3d848159101014e40520b3c2c1005e1e641988493009627d40b393a093eb000c5ab848f11de1bd4b3c43cf8bee0f3c4d0cd0100e10f3e00183cf0c5618c466743cf866227d45188d59000617dc2fd87990656050c50d804b277e0afc5ab88ef134259e41e7854f10ce228250dc5f716fd285636995b51ca6008c5ab49f58bee1e6400189591fe227d4a2a87970bf6356436985c30ee231bc23e895511de2854996805f0ab6347461b8a9b1d9e438250ac9f50f2e17eca2a87711ab231bc3688e1b265a10a402f8a139f86108a4fac3310aba3fc44ac81e30b86255416049db953601ec6f149d79d8e0cc24e6c62b12950bbeb2482ef1655109e2f38426937f1324a6549198f72002c0414319863224624d9c6a50e5e1cd479e455f89363752296c52d0abd26961238f92816702cc5d54987802e2f524bec373164d25ae3c896528db3000c75540f381e64ec21ecc6d907b10e6630c839892cf033c760496580062732450c24b114125561248bd28d8f1df4363433987720ce218ec249063924ee3888986925316646c249258e2225aa480c6131c69224e125889291b7092c55e4677800619da461c4b11749216e5108ba689c30884270452f8f1a2e1a294cb790a5214ba413cb3708aa0c5c5f443cf9a0a0f3c53d47478b8621fa307cc632821153e207869488cb0f5478a83d288330f541e9875d28bd0f3e2318b5c83d307a40d281ab092103d641380f486ab293452d416b8326065479b413d84523b72023c263180d00ee01d804700e20de49758824808f00ec1aa927708ca04f41b18047057e0344198832b02de059470d88fd03c61d1c7eb88ef2042432c86a918516c1011e1aa927708ca04f41b1803b0662011c5578abb12b21e44abe4047858249dc11a82ad252623bc023413d88ca0d5493b803b027a0afc06883310656017c0b781651c3623f40f1830d1fae001c3ca88ef1f5216a47d6413d80760d5411a800306620cac0b582c10c1e04f42a7885b1f4d04f61aa803b275e119419882c1116605ac11a83cf1fe2) (ReplayFast.packedGroup 6 0x39e1be80198246006414c80e7057e56cc0018017018e00bc503841b2c162d12073c29906f200641908371009609ec06380cf0586039c2fa85eb1c0230f4ad993b70006005c07c8493168a014c304960b01e6106c08c84b702a2360c0d992a10a2d06ce00180170f4224042d98c891559039e19082c3187a033c0638003009608e409380e712c22d140a2821b0b3e165c0d983130ab610ba10dd253019e4edc36f94c3132e4a842ad415188fa39b47c5414f9af6327a08cc1191ebe389402b90171cda427200cc37d02460a642fa85eb029e00640018017019e033401782bf08364efca8393b72b66123cb0589470436277c23f95b702a2396c39686850d35086e00b891b2932182c64896591cb5006626c82c3029e17ac2fa8003053209ec1b8832f167a00644e7875b2b6613aca5c401981f2006425b92bb043610547ee8f1300ae57ac81244d98586053c2f585f500060a641b88379065e2cf426c9639139e1d6c70e80172b6613ac61445179b0e140c4ee44d9858617ac2fa832f167a033c001827b002e03e43d08019096e19ac9db851f294e371428b83dd15ee136474189a08a3f09ecb328e1d0aa61d942928e830ab23bf426c8ab280330334067841b07fa396c9db95b32c16156400c89248627000c3c889ce829f000c11c8c31128e033cac9868924a217ac2fa80b906b2005c1b8832f06260c1418b814f0b6610bc28f861d005e18ac20d93bf11ee1a8c00b8edf0c0e164431b8e331b36089c54d451f8a4e4edcac9868924a20b0c15086190c2e149428f855b0dde4c1426b8777083623dc00b8edf0c0e16443a58a9f2a4e2b823a5cc69109248ac16b8bf5167e306c5fd8d3d18391bbeac992510ab6135c20d88f70d471a8c3778c1b09f62b22377c6a31825145e2ae87a10a2d1b7e9db80cd000608e49299309024e530c3ac943d12c11a8e00b8edf05e2181a34fc4830ab5145e26d84d71aca156428b84751c611a2611c93368d0f325466e82f1182119de33b904888ff1a1c3a282bf140e11fc4ef4687897a183c9df85971a811a0e716806c8cd73efc79c80570cd519de8498f131ee519ae41b91ed1e7119a62e5802e8bb3176490e462d9b02140c5c746298eb24c12307c4bd07f918361788c1c8c132484209960a8b93005c61445bd802e00ba263c4c71a45168e5ed95c08adb1c2c28fc7910e7d13c617b8b5489cb22cc30444c7aa6232b2261cb6d05e22cfa25bcd6b20ad128625b84a0894b091c037802c891f000c37742598ca60962240c0031262373223ecf7321b6247c82444718ec24f1201ec559007911a64ea8a3a889b16f43d544399d063c2220ccc61169214cc62d42738f8609cc1128a62882b43cc7369030880308440a88be8879f0ad416143c98912320a139c7c304e62bc209ed5f9027a2daa177ce830ab2387a170c2e1064200ac17742e186a6000c01585ef05c217e42fb84db00be0e0421183c307920b2c06481e103b603441978dcf1d7625fa1e4c02b0bf2000c2f785f700be108c1a98979059602b419780d30e9653b4336879b09ca52e21a9c02b05850d366eb90131e8a09f47a742ef85963a146ae832e85c353043e942b7856e0b1a160c02308f238b2147c26327c909de2058b3684e708b45f5421b9a363d720f2c4390a3d03de97e827705c102a605480f683b3004400e854e835b34c454e416188423d8208cce2b2cf104463f8810b851e398a053c2eb181500ae00180a70056044401580a700061724315872f0e6a042c0b0862f0231058634f86cf082904661e28f0e8217029c015862b0006042c2f3869e821700ac0538003022200ac0859691014e1cd4397862f11de3bc4787410b814e00ac357802b014e000c08581118c561a9c3a3410b805618bc01780a70c56172400181111512172435d89a52a96042a088c62f005e17241c083230d762614085d3bf16660ff2081c4cf1c3502de01181ad0579022e35187148057022c1a680a729a617ec053834d0056022ca698d010b9225647f88955140e02dcb2482c100960c9450a800308fa09cc30e805f1d0e001c9a28eef28823a7c0ec40b781160d3405394d30b9218cc30589591fe22554b2482c1017204e412040b595d22c0c17d8a00812f0894088408b814e1aa435a849300560d342e480031fe25924a4c863312aa100413d808b098e4ba4266832502e205bc0b48e13235a2d5c24786f524a215f42bd844d04021d6c3c983531b49022e05385c90d520d347f88955058202e4319860b2932592435a861d0006022c26184c907f6040c04b9251282615f42bd93a11b2e086c10087770eb6123c45d84eb03c9025e05385c90d520d347f889550582022c264964907f6040c31984c310fa00ac19484010c16526435a8097251e503c3d084212c923fc414f841b04aa236c27480491769025e00193a11b2e3a0c24788bb0dea0c7c88191c10909022e200827b014e1724354834d1fe2255431994992c921ad4249802b01164944a098097097e15f40ff8203270619dc8d3844d1e023b643c989411d520dac8bd4097814e1724354834d1fe22554160808b2826365c9d0925100560ca4200827b0c66182ca4c96490d6a124c00180b50126123c5ab88bb063e470414d80b71516025c76c40b79516376a05ac0a70b921aa41a68ff112aa0b0404594131b2e4e8492880b90272)))) (q (q (ReplayFast.packedGroup 6 0x840e483838f6e1542010c02b00e24a7c24d8b1f0c5e267c3c08b5518ca066c2ba8ae9043a16941c183710b16008406fc5031b0d008657480df19260084ac98c008043159c0bb86c50042038c1c38be687070e0c2d2c5a500be01c42d2849b163e18bc4cd86310185169624d8b1f0aea000c0e48791012a0a7c12a85d7134a01246e089de870701c424d8b1f00060e045f783830393352c038c49b163e000c35785a5155242b46e686310c561b3ca86837306fa01c45ef83c5039201222d2c49b163e15a600189d48aa31404771449d96de2fdc2c5449b903658645aa429796fa139a14ac29514720da446642818b8e3b3213ec28b23d9020657b855880bb182c12040138026127488d4013852e421c13e8f6900ae40dc14080350026448402e91190b8e126c04087b30f6a1e943ff8e591df6447489184c51c364b648938d251f41126e13e8f690936448224ec297210e09f47b48057206e0a04890841b22321704a85849b821a431a13ec49d00bb0a5c8439037131221844038473218d004e7ec805d00263da421084b12231004e02e84931fb209f488e85512232171c1fe8013002a12b424d91251b92448a13ec297210e40dc1408569052e421c02b903705023f64890841b223639643dd886c80bb431c14b9087206e09f402e8e6d2231017620d903722420a5c843911b00ba431c13e8e6d223210847b4810d23d515a6ad59118852f0cbc2b482968adf0a6c02f45698ad2449c863856f0aa244622b7d037051600d44e191210836448c086911b080b137c02c91ed080a02022b4d115218e40dc2dd8569223210842e392ed22423da4892865b006a0a2c39291e08ad3154414bcf69052e0caa2a8d0c70eea40da24ec421223100168df800488a71c1c8fa43d78e020ea48fb4277819e15ba0f4c4eb00cb000c5cf806482cf07a40f581670e8a0f5c0f1827310b2482c9d68003262a0cbcb0380c901a21a0a139c0030f1a17a42f989ce82cf0f5c35d845303d2154400185c50bd617ec49881eb04ee49d424e86a70b66259419382c3187a56440678167262a1c5c185806d04e6294c48242738dea102c75c4115822a34dc13945518aa207a422980c902ca23b22a8c49d06511526a1b84438582110a24ec4530b8a07a42f5868103d609dc9c8931505864adc1928cbb064617ac16185fb053e1e54210841f167a24e2229c5c5000607a42f581eb04ee4e4406480d10586114c34085b3079e0ac423b801d0cb209e223bc02d04d20c7a229c1e903d60a642f58277272203240688e5308a609e400e83070651114e0f481eb01a20b0c2e280030bd60ac422984770b6509de0f481e124d2269c0f181db0e6e15242a880c901a2033c05c85c5000617ac49885fb03d6059c98a8717058604e4a1585690b4e184c15881bf0f5216941b88901093a241413b86f48b4b0ac419496070b4a0c3c1a588ec8b4b17ec2158901083e13a22b4c1e90bd6171400186a70b650f5e16581eb8006094401541e983d6033c015800303d607a40eb81dd02ce169406780d10ad221f4064931503c61864357816507de17142fe85d5258e4e44192832707ae25ec41b86f50cb920de0018be908b6122e61e82c283d315a435781670b4a07ac2b4887d0b8a000c400820f2b3a17f496388370ba6175406793150916193437a81e88917122c90d41e981a2000c0649437262a1c5c65d891f03d224e62698c32923f033c101823305ca23bc482d0ef220a3f3c87e804129ed21f605c847103c604e242cc75b13d119761b183811ea23b2a2b4c2c303d61d140f1920b275a033c2d28167262a22cc97585690cbe115c657865c8cbf000c234456983d64bac3a281e303b6482c9d680c9019e16940b388ef0ad22bbc51d4569a5d62004a6195912c0e4aec32f8d9d2a9a0e020f5c1eb0b860b2a20ac02b059507ae165816703d617f42e9959d041e20042d28415005625b472a94d50ad107ae165802b00060b2c31586cf0b4a10543c6816704621bec3c680030e761cbc49c81eb041a100a3a1c0030e0b275455445a58b4a15443a180cf0e091d0e2a88c21099e10843a28743005520de39b8731087e377a3a1c96d1ab62c52382c02b1285169621085c7061616940158e1b162916962e382cb061703441fe416780061e3c31789830e8642b456985a50f1e000c4c185ef0bca17e438285a70c821f440b383290052528c185834b25320ac469541678bee17e49c483810006260c3c785f70bf217942f787050c824e240b381bf0c5e1d0c2a893150dba01b2382c0030e0a16ca2d2c78f0c5e000c4c1874303c60b2a0d2c20b034a16923e8c5f900bd06ce2b38637036503fe0fb80ff03a1106655293f30a060d9420c47c38f861f42170c01705c1168e2d1921e901b0d0412a93e48fe30bdc1b383d08fa7149c51847d1881622049cf84588f87102c1fac75d07e91ebe9aa87ab80be048a3c9c05f024d1d2e7ce89dc8ddf005c6c183672bdd1b7e1df83c306c51a8e1a780908b0f161c9bc469b85e237ac013466ba7ca2b22117c22f1936089c580422f845e38a230cc75d1c09154eaa385f112e9147e04a9336852f0a5c02f45178a8a250a26cc53f08ea20342c087632aa911fe01a945c88fb005c01544158c5e00ba200c9e11f31086e1058400836703743e84151802e226456582ed1a7d04666fd85cb0901) (q (ReplayFast.packedGroup 6 0x42da15fc2bf140e00ac35d8052870b03a44ad412f806a00fc79b400f825e264c0074335866a1e243bf8cfc866b32743bd8ca0820f041c79d8fb91faa0cd43ba8ffa866b106c7fe81071e763ee402c9005177a3f5209dd20d136d04ae0ca828d08fd041e7dc842128fe3fea05fc10723d901ae12a80491b2e019c03589ec81470f4c74a83d480c316e42d640138172018405181c50026018405f813b0ec208142c091cb29c639b2009c3352396012420e8061017e02e40518473100a217c2e08043038a0cd40f1812b02761da43b0820d087211140098ec507660e147309495297a3c9439f85252a1e0fda222c4a31cd910e6024841d00c202fc05c80a308e6201442f812b02763c641958e07102a35e220ec13b1d1210740308444866b02e4030812b017e04ec0e280a300860cd47448e651d0212d4721880311a23b843918e6a883b02e403080a3038a39b405f43358276107403081c5066a3b0c05c812b1e421d843b48741078a0efc21c8d290e420cac0178f1c8873033c76187610ed21d041e083bf16620cac1be8aac883b018405f81c5017212a448841c584f6017c4174061883a018410a82050f25018621c841d066a04ec3b483c10ec20f141df88ef00be3a2403081e31d0239ac3a084ab105e05bc0e24061866a0f141df841d11de1dcc9a2886700c110e63b08622883b17ec3b08205087210748d98d4f297110e621c82050ec246cc2fd82130ede154221cc2050ec246cc19a813b0ed2083426284cb02de148459487690ee608543b08883234e00ac37a873d0871154692d806c866b1dcc3b0828788fa19b209dc55507860efc09d86f7070104ee09d809501f2155402480b9050e033c97480bf0146010ca9188050f72583c6b386df00920f041df8ddd0d5e2cc46b6413b8aaa0f0c1928049078a0efc09d86f70b160a1c2fb88ef1cd239946b08335032a2ac209dc555017215fc20f8d4f064e09fc3b082052366154409d458b8aaa017a2bfc555064e1d8410282870afe133c4d38581158515fe0248255078a0efc01488ef1dc9155619380b904f61544024825504261d841028555053e17ec20f84e9236601b22aac0b904f61544025867f0bf6146c0b395fe8aa3124c26789108903289489a91310e3e44ca234cf0506ae0334a8a443b8b3e165401580170c65109e0748792871b12c42548fd080a709642e180530bce1202029c2590f5e031c066843b057e1e9c98b80030c564e5404a8dff2b66109c13d85eb0e8e0a7c30f838d04f23d5c0298da5012a03e42e4902123d63d62213c0952b66170c00b8469084e030c6bb88b90aee434221dc5a9000618ac9ca85c3012a005c017841b165256cc073843b13be1c542eb83812c163a5a21dc5a10902083a213c5c3002e499c6dc425984b210ec39c84268877095402487330e72005c14c8f0f0de22f7a213c25500921ccc1848003084e277a1c6cdb723620e32213c5751b81096639987390aa2096431880030c56109c04a801716523c3a12cc55108761ce42a28733012a18c4315801702462ca439682bf1e1e100ca8386f104b1154604a84f38936598a21dc09508760a7c21d800308d3005c2e185d510d64ac4a4489cc88771ccc39c84690b1a000c2de84cb0876277a24dcb2901cd11a604a8b28887715d44d1436d88760d9c1b68c7088772b941b48ade874b1fe454443838622193a189c6ef117107269cd88f081bf19c492a407186b6008403883a515d101c65708021839200ac010807106fa4a7c06f802100e20df494f849b07062c7a0e4c02100e20df494f849b06262c7a038c02106b6126c58f8003133607242c583810d5e01c41d284690bce18c4315802b0d9e22141e2804904ae2fea0e4c02106b6126c58f8373253e07241d285031b0e10ec280802b0f6e31da21dc49b163e00841b9929f0627140c9d58d868393072401083731a96126c9d58b1e839307244cf802106e64a7c4cd8a5b09f6320464b963d19250086279929f09362c7c01086bb0aa100861ad8021074a13cc94f849b163e000c21d874510b20c4c52b833105963a1406691cb09f638b463c431389362c7c588899f0e8a149c632836b062606bc4cd885111561552189c49b163e17ac2fa831301bd155627d8c8124ca31e463a87c318f510ee24d8b1f0c5e267c015861d09e64a7c632836b06b608742aa843b1d7a2fea2aac0950aea18c431780031a76387415782bf258e09941988749168a3802279c49b163e000c27986310c563432279c49b190e2c7a1adc35b142e13cc5b785551a0e2daa2aac55525863b8a2aac35b142e2a7c2aa8b6709362c7c50684f91b0d155624d8b1f06b6285c2798b6f141a361c00b899f0aea2d54368950d06b20df44cd82f71396551c5b144f386b6285c54f849b163e140c5b5823909e615fc771435f8f120edc1af86c50eae06ba1adc49b163e0d6c24ec62f11c90d6e24d8b1f06b6266c24e929f0aaa2dac6ff8ee309e7140454f449d81f21abc015827286b72d5424d8b1f09e60d641b4835b093913ce5aa899f05f608ac24d8b1f0cba4a7c2aa8b6b1b5a18645b18e330c3a1edc77187c309e62d9a32ec0f900561d0a30cc63716c6126c58f86e10be737fc2d2c7c31011155694f8503153d0e1e357878d0aa9072624d8b1f0c5e01c494f80030a023b8c35d8b0e804301c494f849b163e) (ReplayFast.packedGroup 6 0x39c00b80e524a229cc5e482eb182d046e072811b1a020474774850301ce005c56482eb14010476073801714ee2f341758c1a823703944f380e781ca039c680925118d9039e07380e51a02494429e40e781ce0bcc1768a2701ca49441bf8e9c81cf0474072811b01ce053c6808c6d05da071eab58c16829f0474072811b01ce2f24093cd012ad9047692880e4823750d407240e796062b241768ab681cb07cc106814f024e039c07285010d0d039610680e5196e071c35d811b00061ebcaa88371019a031c0b4858b2c4a52c41958477053d046e00980e5024e07cc1068cb7038e1aec3d780c702360064198832b02d24b5c4b5824e8237004c001858b023604740448147065d039609380e5041a183467e4127841a32dc0728ca12756085a072c1f301ca352c12780e5841a32dc0f9814f012a048c05c80cf01ca039c11384c307b60eac28088510d0e1fbc21785270a7e07440ce8cef05e23052073c20d2bf90396009820d196e025409180cf038e023c11c812701ca30c44c7898b276e56cca048717260a10bc3ad827d1426269c0738957085509f6160869f09d5093e106824f03e6053c28195fb18d9085e0f98d4a842b1e6c143421385963a141e785b30d520c5465e9345065d08362fc81c6840b004c13985750c6217a44e641f38bf6071e51a8576838719141434005838600144154107895e12c408341c58b8a12fc264847d0e761dc41d6895900ba00bc0158bb1012a0e1414f8423017f36dc8e08c4680bb004c39d85c500b901fe322940d1be900260f98fe31fd207147f780091fce18047d884211e6601fc7e54009817e07cc7f180091fd2171c0e28fef1f6216ec0e3841b110602bc96c84211fca504c799805902563f6c14c82051fda01ac2a388bc840b15cc580819f99ce2f2205fcfbd1f963fa40e28fef1f6216ec05f819f1e6502fe0f984211fc500260f98fe31f1a00242108f3280133ec40e28fef00122efc7e54009900a1f140e28fef1fd23ec48ee80090b7602fc7d8828b1f9507ce10281f30ade3cca102cfbd1f963ec40218473100a217c0e292611fdd02de00185b3057a1c3c05b41f39f621dd47e541c79f963ec40e38fe303e63cccb4b805e83e7071c7f187751f61071e04a8f3301f207147f78fcb08363f9402c8fb10b7609f20e2c1c7005607cc7e580f9083a281c04a84bd1e663fac7d8828b038a106c7f241f380063fb40e385cb0056005c04a93b7024607cc9df805b0876150c492842f1d05071e7f18fcb0c9e3f6c72f8fb0838b00d4202405d9caa2094b24805c835b0ab417182df04ca1d94a368e41074104ce17d9378824b14cc37f819d044221443f78847039e074428985110266143206fc2ad0736082c0e44099855a0ad42e8407d8b7e1862009c7730ec201f414381250836004c109876f078a0efc21085fb165213b4545407d80261dcc10a8761040a0f141df879311de00ac3364049887246e40d6401381be3a240098dbb024a0f04102820d077e39ac6d584211ac2064454d86bb00924efc4d384708093004c106820501be3a240928dab1b76085c73483231cca04c46f780491b3201f43348099120e071a06fcdef002636ec2df82171cd20f0c1df84b3038a21a4402880301be1f644688e7d293a3994098948122ea1b846b0829d0701004e6f781c5042e39a40098d99024a012413f86f71d1216fc2108d611cee015c05f427f842e39a413f86cf053a3582367c0131b32085c734804900ae0c9c74485bf017e39da13fc2171ba639a210bc6cf042e0d64a44421786b204941e083bf0d9e09fc36c84211ac2065455a86af042e39aa36cc359024a012412a8421053d1b3e1ac812500920954210829f0dbd10563d78414827300ac16241258272049420a4139817204e2334c6691b7504e600981388d8f1e2470545df97d2115225dc5df0bc1113602084bb08991a8e11088888d071e74143444d889a53a2334c1c31cd519760c88ace8c9f11f4017412f825e3edc0198f4686c30d8412b82928c470dcc38d461f87861b7419b4619807e21a4a468919100911be01a846e89331264b3e45c9900e233a06fc80311a2201401f86710e3a037a2e0c759192225822c6c0170b19162e0098d708ac3169c2c542738d5e09ca12cc73b04b1153e11387f085830054160401f803e153a25ac7910969052e3cd91ba8167052c059438b8ac21b1a19cc38b0671098600d82608a57118c29545af8496209a061c27b0185143e6a8850e8b5b091c7a643dd80060f722cac0031175163620e8e9a8b1716bc494454f8022153a2c0c003169915fe00189ce8aab000c4d5455184922d62265c6ad177512d63848c44894718bc168447f91621baa222c5f510fd10e610e821f044227fa20ec09519e50f563348632857f03a436c405b80b609ae0158095024618bc15f802e83d71ebc015405b805607ac9ca80950c6218ac38b841d2b7e17ec3a3829f2c4a1a9c19583d508723694198826b00e2386c02d4439805626cc029441d805607ac9ca862f0c6218ac4c38003083a09542eb92670092273220ec00307d215dc20e80711cd643241fb8ada883b0fa42bb8003130e0f0438586a307ee3c3c3c887390e6a43540298ced186e4c9462f8dfd235d0fde2f3888c87ab26942eb832b062a277a1d9c0030c6218ac0158987019e03343a3893d00a6))) (q (ReplayFast.packedGroup 6 0x884574410581ce03941bb82630da6235c9ae80890041023607285b101ca039c1bc8ce9011903f6323868281ef1a9c35c85b281db03a400181ac81b331441e58cfa811303a400193cd04c62bcc1578e1d0112598206bc6b51ab1025e59c80218042039c072808d93a2442c1ba9581273a463c23282b112360b2c9a293a128e90086072802105620d4a010c0e7004206c42fd81670006246c742808d1bf217d4222896913ad0086072810b016a039c0728003012e008413180472156259453789bd09f629da010c097016a008408480e701ca000c61782551cf60a7c4b2841f0b0a2114222409781ce039404b826301c2161414f4097816a025c084876681ab30fc17d8c50812f025c62880b5193a039c072802b2cca00840848cfb0796140476f8255023e0a7c2c2841f1b1d025e0e880b5044a039c07282fb187e025c0398105053e095401585fb2cca327c0108c652862066c41a81912ce9025e05a817707760bec4c681d1044a039c13d80971e8235a406b88350fca03540cb81bd1ed5035e073829f04aa02d417d94310bf6327a06ac2250fca07f40cb80d701b2055c0aa87ac812f02d40bb83bb131a074411280e704f6039406a819702a6055c0aa80ed004231940cd809705420abcae680fd027220f441f883301ee07f209cc19b071e0c1419440fd81fa035c06c87ad1f2103de07285670eaa203464940978336089407292fb1282324c2b380dd0f621f24b34809681ab02d40bb83bb03a2089407287dd0fc220c441c824f01aa03b615680ed027103560bb83bb01ca0084632819b01ee1f9c06a866705ca1d349a840f781ca159c3a880f71925093e3b286511926159c06e87e70332066c5718c64842f3b7c17d8e7a8273573409c420d80ca319c79741d196da0fb450b41b181ce03940d881d12a020cc419486810b8a256c16d835283e708d42a692bd27263e5c0f641d1853e039a0d8c0e7053e053c07280e7000609940d88df9132a4f520d8c64b02ce246c0b1c8fd0595053e2fc80e6827b31ec5b5936719f1047e66e8fb514d9042e0159664821317ec07340f7a4664bea073c10901ca047c232805f01ca047c911814f01ee039c08586f515ba27ba085c0f7029e042408f928f01ca4e74b48805f24460a840858e9f0b39047e07386e115b6047c02f814f02120b3c776411f80be042407b80e5023e24dc0b193b70361047e0a7810901ee039c07294492d224a3c9ce81d11d3e1bd409e811f15ba0ea40efcb6709f62a7a0e8c0e502121194150939d251e5a4402f814f022216720b1c0e501d25124a7f8070829f042407b80e524ee24dc08dc239084d042607b80e5029e24dc02f9253029e03dc072893701d2017ca7f80e70dc20e040848343039201c4136834702c6046c00187ab276e031c4a381df25f6115c20e82b11ef2074432d8b0309fe33745a2843c83bf039407386e1029e03dc49b8381021203a402f94ff068607240388163023618b40e8cf7505164132084c01301ce1b840a780f7126e0394074805f29fe0e0407c811b00060fa470e89e52a0e4f9408487a10ed61d9420e8099055e35ccace8d8b00e211a42da85c70aba0c8433b8a5f09263174a9b85aa829f046c07285b124a203dc0738b0905f2559209ecc7d05f2295a08fca7905f233f208dc0e70dc23bb407b811b00be039492989368237039c9288ea481ef11f407b879d0235047623e91e681ef03dc0738ea5023a005c07b93592ac6039a08ec2f501ee331c073411ba3ce039207bc01701ca1e6c01591e681cf039c2fb80e7023603942d880e71a0e047429380170f5e02e407b813d012a039407494ff029e039c001822f03be15642ae811f042e4c5c99d82a127b254aa08fc095276e031c00185a10b4e1664366870d08f61a8457b868d2436278c61281d90635047600b87af018e033407b813d012a039407494ff029e0cd4073800303e608340b18109023e56cc08e8651042e360c45c81d105ee46c42c9411d81ee005c04a80e501d253fc1068109029e04f40f983ab023a413c1458f76842f192c38a411f84420eac0019375240a229445780911072214c497811e841b358c07341f381ce358c0efc017012a039407494ff029e2ba410e8c9d0f5e02e407b813d066a0b340b1810903e63194b1f81de83e7004c00b80e5267a1dac3ae88f92cc9077e2bc88a7117e1fac452883900e23194380819b07ae48e4a1f8db124324a1433c82a91eaa520208fc01707560f341ac8091023e2194182943f2a5504f609e8ca08213058c0a781090a7204f20a7c14f1669058e0ef8bc8827b33f417b8bce8213395c64d40f781ee15d400980f701ce03940018e1d0bae4c5c15885f1129503de08480e701ca000c49b86470bda178c0b18d0b1a2a0ac407b410981ce5a4437b8109005658e2084c0132d22000c4ea830281cf03945e6810902ce039c00b86470c5e29dc17a8c9f12924f0c8fa8d97059504265e680e503e633fc0728a7705f20bd467d8c9f04761e749ce938919ee4fcc63f8b6f027a1df4106810911d2479a106cb6f18fe33fc4e289c1116d07ce00b8cfb05ee16c464f41d185ee13fc66e414f89e22db208ecbcf00be039407494ff166a2f2429c801717961dec98b933b05422ea42ce865b11c5046e680893681cf33ec5e682f705f2327c9ca8a7681cb0394073811b13ce) (q (ReplayFast.packedGroup 6 0x154435c968e85e342dc35c80c2823703a4171805f29fe046c66d801719ba1efc57d82f305be0bdc1b388f509f20bc466b42f385c62f0a178c01718222b7447042e39822564c7f942df85c60b7c176cc6b19290b8e57d82e30b62140c8f28c2285c7300c3708aed012a494a16fccb10b62309a167c78505fe1a8a160c19b07250aa650b8b6308c22db2009c01307650a5e00983f684ef004c13b427f80260a5a139c01308a50066009801884c7004c34b424f802610aa124c0130f8d090600989ec8447004c5d74221802623e20dbc013036d085e0098ca8828f004c0a34207802622120f8c0131145074600986148397004c48041c98026268a006c013001906fe009856a8377004c28341b3802614120d8c013087d06b600984068313004c201417d80260fba0a7c013060505060098240827f004c0f8413d802606fa09cc7ed08ea556a08fc0130006478c19b888e8213004c0eb8df903ba0032082d15922ae4574827884121c9039e00980e70492041465485e90d650416009851b0cf619f42e2937b11ce372c07380ad0bf20a7c4eb804b11fa591c09f8141016e598416d81bf03764d14076c239046e1e82073c5c522f2004c0768105015a239c28d80e7197a530a076c5c501da03440848dcb13ae17f40b288fd15cd042600981058bce39d2080c013020103b615880ad01da039a080c2dd0b1d03b6124808a81cf17146e589d70a3617f40258429090e47d401440e58026092465540d98a52349c4d78d210a72347a06ac53904464dd49138db0816b005c18940b18ec6081a04bcae900f62eca046d09920a239b48a94089845208745b5402181ce008408480890bf2025a044c35901ca02d40788089011a02c49f28c930ace259401081671942000c64f8779035a30fc1dd86c5029e32741ea86372cca31943808cb908fe326c727899503e502d6044808d01ca02c49f28c930ace039c010933314b6059c9b78c65236e0b9404b83350c6a1d7408480b506e2035205acc9f06b2328438083b90d8a32e423f8c9b23f2393a058c02101ce0a6414d81b08113039c2fc810901ca039c04680211672173c05a8501042e047c015800302de0b0c03282b123621112024d61d10aa33d2010c109020202c406c8021002e0234024833501ca041407683b9027208740cd8089187e3154629941b189a1c041ed85650d86214442481fd28f220e49f3408982020234010801700920364058810501da04e410e833501ce039414782631c3a18d409e8839107621240be8c9f079a0d6446b808882fb0ee40be8ca11926325c38085670d8622d20bec36b2b4d04f601080e501ce098c70e876b2a0e0a84076808d002e012406c80b10202041409c819b071e0c141b8835082730cd407380e516da2d545b88b4716de2d9c113828f06d6569c2b286c316c650a442440ed820a040401080e701ca03b41319507055a31fc27d8c7881db02c401080e701ca03b461c41058162008407380e5020a03b407380e5027230e2082c189011a040408280b101b2008400b8049066a039c072813d16aa089c1e68b471092098c70488390722541a09ec189011a040408280b1004204f40be41898162012407380e5027231520bec0b1011a039c0728139187d04f607380e5112e212441c93670542541c1318c530a06564c627410581ce03941ac80470ecd04060588021002e0234024833501ce039454f8b0315d22b5458383b7051e098c0828af92a0e2c142b3863705420ab4570870126ce20e441d8849116a225c3618359008e2bf2058c08d004202c454f810b00922c1c574801701b20cd407380e501da2b8408085fb1609040600b8b0306661b14aa9810110925872080c83901ca4d9c15092fb262e2be431a95ca8163008404680b102120402058c0e701b217ec05840d98042023407380e501da01c2058c35d044e008400b808d00920cd407283cd109220e4058950705420ab406c80e701ca140cac9813c81b32dbc67f936718fd02c61ae802102ee005c0468049066a089c1e6884d1066212c45f88510fde212412a83cb06760d045b78cff060a1d4c4e280e501d2039c16681c918fe0e2cac98cf68093008404680e701ca000c0768071009234ec1f487af0542107412a82650172251c13980b1153e2d541e58b6e81630ccc6d2801701b22c0c5748b0515c2042cb0e86c5033621344288849016220cc3f7883902ea05f419e81cb266a2bf4182815315fe120c28c40d98666369400b821d02ee04041e580d918fe066c058410181ce039464f85032b26326a06cd61d01b102c64268849106620e458e83408093023407280e7004203b40388d3b07d21ebc20e8263017209cc6d28c39168e30fc56a8c5303360884ad388510fde4ca40e5852702b2250c6254021811a0124072814f0d9201c4073802106e2016c1658e85268a09fc0044049849e053c04683350312074401080e701ca0a649f2896512360df4b328049016a01c415480b118ca327c64e8a5b192630fc0cd8701036502c60108359112e212405882fb01aa33440808c7c8163293c52b8a7714ea29ac36280b08553053c073802101ca0a644b2891b049e09fe046814f03a2039c01080b502b2047c0a980e52cca0a644b280031d0a0b2c069804d04fe0cbc354844484ff0c8c5cc424f829e00840d6c37101cd04e61b880468217) (ReplayFast.packedGroup 6 0x17bc9ee40858bf2017c1588029000646440428c470bde2922042c5f900be00a403782b1058a0b6c32393ed0bae005c0018d7f116610049a28d890bde0212162c5f900be00a408e847d0bee0b14158879b0bf23804a5c85ef110216b421142d5918e203c1b042c1a91a20140058e1885531cec37986ed044104f639a813c846708cc9f142a380423f2212bc25711e61d4c1a0429398d600aa09fc04b027e12920efc5591d063694898419b80061aa435e864282eb17e41ac85f702ea077c02f819b0052175c00b800302ce014472583e72d1e0ca44c085c50d7e0c3c74282c305962e74252802d270a52ec03593eb06062dea148c5d70b86236a0efc5f906b2017c0cd8029002e00ac0b1419b8bee171c2fc805f002e000c0b38359083605d423e93eb2712368c0cd807f10e234e4ad182cb0172034406488fd0616394c4ab892f2c760c4421982950c8619b43bb89c90fae2b2c0b5836d06d24d1c1d38b2e833717e41ac817508fa21c43ca82ca82eb0d649478362826b1b141a340b18f1a1ab44ea80530e7901e6b1e89ee80ef1e6c03b932d011101de3cd80170056479c5648021140208ac37083c70bf22b6c444884924562144423884d1022077c0588ae1033606e41e380710042005c500822b0dc22b6c4448849107248ac42688d910222adc3c283b7122e244c06d833302ea01dc12b8ad500f21b043a68357060a0b0203cc021002e28041158889109220e442688d90f0a1baca5f85271bca04dc05e8245096650fc57d8dff160d01de06d8293052223cc16a807900ee1d4c3a7863b0c7a0a8c37582c10b7e19cc09a87f683bf2b240108255163601fc97c8af88163005c50080db0dc217e456d8ab70056008432a80b115aa0e0412b909105260a4416a80790c0502c63cd8017000617942f780b10dc200acadd927b0ed61b7454482b51012077c30d8dff0a7e1094583932715fd092629f94be83bf52fca5c414780f6087442688510fc21f3c0fe8dbd170503d63228682811302240ef8a9f011228a454f80f5070e022207ac0f5011224cc0108b551a621e1454f836b07a221344288833108e051c3cd8583297e07fc100852705524fac1fa88eb168e11ac19f83050a022d9426c8b692af617bc1248df116950aa60a385f900be03d45aa8089153e0dac01087850552051c2c182011a620f4442688110dc20e4459a841b0526095401483810dba49ec1ad8d54872317e40a342a9828e03d454f8a1700f60aa20a3cb5501ea022454f836b142e1f0c5b18dad16d903d654f808914522a7c00b8b6d01121b8498293ab0f3e2dc41c88b54811324cc5b780f50ae20e4c5b68787153e022427c84ff16ce2d940a38397166a0e6c1d288c9119622ac42996810a9e0e845aa43a5874a2dbc07a857107262a7c27c8b6709fe2d94499839b16da1e1c0108664874b051c07a8a9f09f22d9c1c98b6d0c6a18dc5c2439b8aa611721cbc5fb16dd051e5b7839b072e03d41c98b6d142e118c54f857101121e1c010807b028e2e6c5b14147953e01ec07a839316da118c5b784f916ce1b4427f8b650ae2022449980212c7a56945a3846b08ea2fc45b48b3f0a5619440a38b70874317c4368939507490e6e1d08b55153e0e4c5b680f500420e6c5a3835d18d22144455857101121e1c5b7893309f213fc5b38b650da217c4a2b83a50af211744ba9546874b149c741813908ea0f6438843a19a022dba1cdc0f50ae22a7c044839316da2dbc27c84ff16ce2d949f591c1279658f47bf83ff08d62da45b1845d16e23a0c37f863727e2112470b88a4872717dc5b740f596de17dc07a42a98bf22cd207acb6f16d62a7c0108b6d24a22d541db8789044e0e4c13d83670a9e213442487e11022341c50b807b05521f0c5188b6702f2065c27a8b650a7e00ac5b480f5167e036ca02805f1eca086419980390342380a07ac0f504aa0a4a154ca1716da1e240108b6305523fe21cbc37d16690e4e5b785fb16690e465b7836b0e2e24cc27d8b670f862d8c6d68a17071f02549828239085e30c409195b30eb60e2e13e8946870f49dc1c384fb16cd0e1e3cf8379166a4c1411d87c3142e2db46408b6286ff26fc39d895886ef324c6408ae886eb0e342568fcc86bf0e046e788990dba2722055c0ab065d0c668e087d4860f00d4af9405181a2014217ac04b02860c1c66040a78d3a0bd4053428585160a147d542bd84963a1416180cd06320af21a9c34506960a7a184cf5921a63f242af90cc84eb0c2413a41bb803a06ea1a8c0030c850bce179835e86730bcc19c434785e6468a19ec2f328f10cee17987e6866f0bcc3fa41fd85e607f2199c2f30f610c6e17987f286270bcc3fd430383564cac29285471c9906c62e281b10b650bf626c875b05f90bfe273839709d10bf63ac813884ff09fc22588e685f310d41fe42f7802e03a416684c684a72184403825285e7008440e42f183221862171c053277d0b7e2fb8e0084c717dc56d421580be0aca0e4c27b00be0d64088415b807e056c8ea41b7845653ba0a3c78d13aa04f208dc645042903a660882f305c60b7c1e382fd02360bc469d841d07d215d436480e900be53fc11c87490f220b4413181c9036e251c0a38329065e1ae4357855107010bc61e38d3b083a03a402f94ff070e0abc15883e9002e1ebc06682f107020e9403685610a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x5562be84bf236647043bb92512826090c119868f0b0637fc0e487c309ba124c01080891b4a07940ef8155193a296c4a083771d950556010815519fa33546d68a7884874c1404a857d0eb612fc6a64233899215f2109c8eb097e15f2103c0211d4107960108ae9160e35bc57f41b995d22c1c5c88afe82ab0dac351884b117e1b841d581b90a66055448641b983921f0c6668cef06d606e46d68a70837307244da871703720e3a0aac49309ba49446ff83350392077c348836b0d46212c45f8851108e1fbc42483b72cce073c99388fb0dfe4fe40aa83e3110e21cc414818d0dc60ec4223831283bf06e464f8cff1d224de4428884b0fde211c45f8cf10a66073cb33890d0dfe0554338921910b9072629f82fc82a300fc747808281db23f44ca82e4817f1474a558882816302c423e85c30eb61e5c3c8802b12b203b41d68825017e0e1404a8689024656cc6188277128e09f45098d5b06fe126c19840bf885e00aa058d305005502be62384e3017d029e3d7803b8b8e45e401d8017015e108420d95b3014e091c27986251a0e021c484895d05b2168a053c03b018e077c21095b3276e005c057841b009a171c0e4849b02a2029c9768169098a2d14190896103ca582c9018dd10162160474181f1804201c48724151884256cc00b85c724a24eac68393050472494c1c08825100217f49638c31057a50ca053c03b0842072424d8213018e077c9db8017015e029c45c8151297210842e385e70de21be4a38820703e224941774151815e00ec21081c90936084c06381df276e171c11985e70de21be410381f1124a156426a8c41065d029e01d84210392126c06381df276e124c05785c702a2163411985e70de21be410381f1124a1564741916f1f0a400c82f8e67014e0bc2119c017041e4b1c15f4151807610840e4849b0426005c2e38233258e05444d44233807610840e4849b002e179c68094710aee26a20e4c03b018e077c21095b3276e005c057804d0b8e512411985fb1a0e09247bf886512fa10cc0e48243054609cc868865d1edd09ce6c185771a39090e97684c503ca090a0e4d449018e4edc05a81c916622adc0b592ed098a07947419158849300eca2482330bf6024411995110076341c2fd81df08424edc00b80af0b8e0cc497684c50a4202c4121ce832286411486a8f71051622e2119c03b0426108400b85c70466030c6f042338076031c210804d053e090c119865904d20d4c5a2832c8487108414f85eb007602bc2e3844504860cc49db80c7002e4bb45a28c3104ca194c3a282c301da0f74a614243802e0b8c4ac4233a76e169c9de8aae842700ec06384212b664edc00b841b009a171c7ab8d8f27d60ae43ed90a1010e4ef426285fd063e126c19641df819e00ea053c5bf0b6e4192031d5ff00c500ee2e3803b22f1018e246832e8077018c23e85f7014e00ec0018421009a077c74280d31aba58ec9c487030b460d7a0efc06308fa3a146ae833080c7018c02681670251018e0ef80a70076000c210841b009a171c0158063058602b4680821280c7077c053803b0006108420d804d0b8e086406480630427374440082b90b462262031c219084200ec053816f065e032401581df0006106c02685c70bce0cc410983730de2526ca1b84d503c2076c13986ab0b4626a40318a23048635f417d8be2843300ac02695da83bf01340ef40a7815e013405386f503bf504c094c02b2bb5029e01d8003015e108420d804d0b8e17dc23e85e51622029ca5c8f57086a190c2d988df27d623340018295070204a40648871286d04a62ac8e830bfe077c7b8871313b5029e05c92512c7623dc124879b23ce04a405380dd00422b6c6f0860700ee01ec590821880ef01dc5824129858a04a427d89f913ee27ec50889ff04662822094ca2d14322a3c5308a87025223ea162ca991496299c5198a1d152208ce17488fa814f0b140538ab915422c4c575823316190b165e88d0f19462dcc6848233958e23ea053c4fb1a2e329c60f80a716ea138468841399dbe16442308e7a807717e42fd803b292604e47428d5c8273524c09c8421083601342e3832f0bf617e401d85eb00060cc4aa88379053226a474282c301a62cf4a0987db0fae34fc17d8a0a8273171c8bc85fb0bf200ec057804d0dea504caed40af8272171c20d802b281a02bc05b8e8505860b1415a8303046619349ef85fc84674b64441855707321b9caca8d5d2b46151c11983808607106c1628003281a01342e38d750bce1c5418e8cbd110603ca057c04d06620cac2d792d9015e357205bc5eb0006106ca06804d0b8e00ac74282c3058a0f3c22280b7197a220c2ef42c5a81a2f5a09cc41b1aee171ca0696110e5a04e46bb961125b21dac39694210eba4c14a5c41398eba1dac37d837300064b644c387650ed602bc4b8847b0d1a0c5c18a8ba1058502162fc811d0f3a1e6c3ad85f70c8e005c042841b02720b1402f801715b637a41fd8ac0858b0b1400d890e858b017c0019437141637a41b1940112ad04e608e85f7010a106c3cd875b0c8e000c9f6804d171902162fc805f005217dc08e875b0f36175c211806f23221e3c3ac847d00060b1404292fd25f6178425d8e5d04223b442f7868b1f3224ac96e843702723802042c5f900be00a42fb811d0f36175c2119191056202140368bb9239a) (ReplayFast.packedGroup 6 0x6fe13582ca836f047c03b8019275606be2f98ece803301dc48a8b0100ae3abc6c1811f012a2c1400c84fd15f613dc35286b7025e2bf20bdc07700424e549288eaf000904be20582a8823f016c48a870480ef04bc03b823b160217dc70094b908fa047c55b879d06de05ec56a80a5035e46ec57c41af8bee2c143c18017140208b403b845f0af2229491588c729822b220bdc79d0d760b8413b83fb07f2250c30783d90afd04be6748076823f279c03b40a5922a149c592847507b204bc1fc86bd09a101de05285f700ed02962fb8ae916021e2c2fc8ab7002e280448a8021160a2b6c5fc884d11b217942f780a515f2117c47a94b91c02149c23e812f0f1e047a097cb25025e507a08fc5ef0bca260c44e811f0d1e1b0437540a5960a2c042fc8ab715d252e403c8add07022b5494c8ac9033e00a4039872680ef01dc574409f95d208ac58280210c723dec31c8ae904560edc5828785004200c4013869b124623041ac86e524560c4c93688f30712020e12a834f15c100c631c80db15d208ac1db8b050f0a244c48b80211b4a2b540d794052a7a06dc17988511092027c3028031245623cc12d80830b361ecc0bd80a503f906ce03d8ff8833f17e40aec0570836021c2e3815d0f364944a5f91b315b6356c100819f1d66202400a88eb07ea06cc0df833109461afa0cfcd5b0546108420d808711ee181c0a2819100ed057620d80170bf21084043815d0b8e000c01094b91c020fec05d8c091602067c7ac415d99d2098a06bd31f2971021e2e384210836179c2fd808701ae3b348bc815d05062adc7a88b5f02e505762fb80210f5e347475740d7810e17dc20d842104ee00841fd86b501ae00ecaf887af000a3abc37a8d1d02d21a52043c2770bf6321c2f3841b084200842b88a310f2e49440ae8f0b1ab6000c0ff8201010e074426484bd02c20c220e8cd5b0b8e3acc2ad80150e220ad43b58d590486074456242b582820cc2154c9711aed07462cf81d115ed0a5656b87be8527293c627846318a10a0e210816a84ef172c010800508fa09dc01587ab083a02540679179276e016c00180b12c923fc42a181a9091e249445c85591d06387c0f8829324cd09de23e85cb0056023c20e809507fa07ac9db805b019e02c41d68ff10c66150c0449383124a14b42ac943503e1096613d893484a708cc014423f8c26185c0a741ad809610520b0cadb2a720242065c5e50195056e7c79029204a21bc9414151856a0e720a2c0211eb104ae11582fb025504c63508971028104be38894b682571dfc227953e8233504c1fe402d924200b45f4841707d6116a088c75d2c6d040e58d85db08b102ee711897508f21a5202cc2032cd5015e0108004806b2cdc22a867f0d02086a002c0351f9e3a9c2108f6100660014868902b022251a440287b91d6a4692002cea7000a441c01a8fcf0dee10848158f61025e08fc0c88057083643dc1ef805902063744191847d218a441409885bb23aa056c8f487fd100a1e8c3ec80bb24623e6c25689a72205040e75384211ec2106c87b8059006a3f3c0c8902b0b46054202bc0351f9e3a9c2108f61032240ac13d829920f6015c0a84005806a3f3c81584b3000a43bc15385c910c100168708161006a3f3c81584b30d1e064401d80051f3500d60a29101006a125c24a811921dd00d60a29101205600d48688103220e19c42df86e908de1a647b088d30842217c15390ee820740ac01a90d1028a440419290c5020643bc12c90f72816107c7b041038206440c01a90d1205637ec20d8421220a43dc7b085bb025504666ad9102806b4384815810322060c9c8838145220219c440a8f61006a45cc8828dfb0c9d00d681585bf006a520c46a4103acf20514880902b04a611f40819107084219c47b0803508de434408c85a3220e1ac438b81ac8233175c14c81ad0232499a129c04f04a621d48834253a05644142dd814522021c7c12988d30931094e0a291012056441438f84211ec24054868888b083643dc92f832121890516815825321a2051488285bb04ee440c14184a921de106c21090f71ec2044401a94c6850740ac12990d1028a44142dd8b6121de106c21090f71ec204ae02c812a84a7051413b902b064e441c14088151ec200d488191050956094c877414585060c9c0a281ad02ce00ac04a812300a7014cac5428385060a062628280850709dc881902b21de12a4736827b00be044213bc277005609f604a91cb024509de13b8d5b205643bc0218e2b220a441c129c253054d09de815827d25d209dc877427d8cfe1304a65847d055109de6d490fd220a18048ca850b1312215c431842d0142472c7cd416b82d63b6a09ec72f0279096692f92f5054d06b60158017012a00bc97483d5093606b204dc0030e721cec31586310136005c04a825904ee3cb4009c0130f5d09de20e8a0684e719c4226418384162064141964e81c3188c0c180e10493251ca8a42438cfe393425f84910b6618443de4233810a4cba109ce7b1dbe181c6d68b4508621642103c0211c19055635a815483bf2ba45818a011a662be2020c0431bb100fe020803f2a2d055600182130822504c92891b30afa1d6c3ac84bf099a13ac104815503be081c1cf86810d7a4ef42d942078d520c6419441df86460e7c03841558afa12fc8e09251046605541c0827b040d)) (q (ReplayFast.packedGroup 6 0x212441c88510f9e00641508001160e01dc5818a011d5e045401281f7014a2b22018c01901062ba402d8b0100022c1c03b8b030062280405b83a7023e2b8405c82ad03aa2b2205bc05b00ee00c47578a0100022c0459280b70172047a05bc08315d2016c5808001160e01dc5818021262600945648849107239c43a7801905421dec9a181f7014b0e54a648ae0806308c405b802101062ba402d8b0100022c1c29a8afb00624c4c42788c500ee1984581401980b62c040008b07122a00640908231014a149c592853503562bec0f3816d0ebe0352052c1210462029400c805b01062ba4580807716060084739961f15f10486052805b010608bc5748b0100022c1c03b8b030042280475781212692198c73983a70c722be457093c71591048600c811f80022c1c02d8b010a6a2bec293965681ab025409040a58c3a0b2400cc08315d2016c03b8b0300022c1c3bd80b9014a033c5008eaf01aa047c9a38018823f02e40528001160e01dc58180cf01aa280402d8b010e4a500c00c40d59402020c02d8b0100022c1c03b8b0300422be40ef93a30e4a4672052c0b900b6020c1178ae9160200045838077160600840528af91b0618dc7399297191a14d4500803115f5029605c805b160201dc58192fb159207540678a008107016c580807716060004583877b010608dc0528089016e4dd445488c50b6250d45649213156d02de02d8b0100ee147c6c040a59672020e02d8b0100022c1c03b8b0314023abc052939d159249cc9ba9265011214d4970808315f5029602d80771d5e2c040008b0715c202940448e4907ae03541508976814b000458387010772016c5808a0100ee3abc581877b00424b84582928f09fa0de41b78afb156e2b540b7881f026a13dc564863715fa2be4205820c81070294a5c405b816e0d6493b802100022c1c02d808915d24de442588bf109248ac1d5813b1402047c05b835900ee2c0c3bd808302c21a3c095872915fe1c04092408380420004583805b01122ba41d5813b00ee2c0c0418af91d9e18dc6c840838bf61f0c57e802100022c1c02d808915d24de4424922b0276280405b835900ee2c0c3bd8b051b4a1b0c1478ac90c7223cc19e80828277025409d868915f104ee05b83592aea016c0448d070002025405b8359160e00845748adb26f2564c4248ac9053e04de91583e4823f1f4c0108001160e016c04485270a762bec9d38ae926f221242998aff03922bf405b807716061dec5828adb1b4a1b0c0da8ae1067a18dc31c8af9051e2b2205bc05b0112000458380b70dc2341c500811f026e2bfc299813a826f02dc09b8afb0a7e28c209dc02100022c1c5749379109622fc42887ef075601dc581877b15fe06e40f286ff11f6073c90c80bd165904de0108001160e016c044811f15d24de442887ef075614ec09b8aff0372079425381ce824b0494570413780022c1c02d80890a76008408f8ae926f2212491583ab016e341c500807716061dec0928ae10e0204dc25989ba824b01dc5818c37299206da08fd5c3016f494402d8089000202dc2498b07160a1a4c29d802115d24de41d5884913760794915870115c2202461b94c90f860a8456482d715f102de02d808900022c1c48a802115f64944574937910a2211c08f80b715f21f0c092857b0afa1d740ff820303b2469c22c8425081a4c9c57f813b07f200840008b0715d24de44288847084a4c9c57f8b0515fa1b0c03b8915059e1a3c1098514824b016c0448afb24a2047c05b8af90f862bf4500802100022c1c574937910a2211c3f783ab0216149c29f8aff037223ec0ce851317fa073c23680bd105221dc0af411f80b602240008b0715f6494457483ab00424de407c842f024a14fc57f40b795d201dc5818dad1401016e02d941315f5016e24980771606016c05b863715f21f0c785880880b7124c02d8f0b042a01dc2d28ece816f01dc581925115d2016c55b89150042047c500822b1ef602da08fc095019e26646f640b79e162c1204fc35902c1016e02d89d115d1016e02d80699672280202dc00101f200ac1e38b07122a0b2c02d83a715c232f41e7844480b702e403b8021148202dc0ef403180022c1c1d383ab15c202240b7896680334bec564400180321aec00c868f00ee2c0c0008ab7023e2c140bd8adb15d2008470093150112042c16787530be63dec9d58ece8033016c0bd8001023e2b6c5828ab715d201dc58180210e8a149c00c96391602240c47a8af9297237f4757401980b61d14293817b0002047c56d807716062ba43c48021262a12d42b6808915fe2b8403886c7026e21240a9883923fe0cba000c11f000228040bd801902ce09ec03b8b0300d2016c0df8071013e599456481af006106fe034805b0f6e2bec0b3808905a22bfc298819d00ee2c0c0bd8ae90f1200841d780b9059506de150926d1591027eb1295dd254a1b6c42d4069800201dc7578b011402059c0bd8ae91606016c03480712cca027c5644069a692149c4a18e0080032454102817b122a4eac0008da50f5e031c06686591aa61d6c3b1805b1c6e1cfa000c0f9003209ec010805b012a435c7ac80010f6a1ffc13d80692041006600c93ab04d60df458281b702f62ba403b8b0306b2008400c931501121b1c42887cf14020b443db8aff15f614c40df80b926ee379456486c915c1) (q (ReplayFast.packedGroup 6 0x842fd8cdf10120dac44487c3008e301c4248cc9026e3042081c1ef05bd032e230924880a700ac3a14027804e014c5e1802100be00046af80cb2b86341c64a8a6d06ce3d6402b8f0b01120dcc62585f702ee33740528461028e332406d8c251821032e000805f004e014c5e180cb192a0d9c08180210222336c64a920110a21f3c42687e11eb208a41b98c4b02ee065c0a982b314da045408e81130a4e02e40f641158bee2762088c55d052a3d8a081c02119b6480442687e11eb2000411486e10e2e059c04486af06e63d9c6258f3f0b7e16240bb88d5032e201c0ab91d48197014c63585f700e7276402b402780a62f0c000807b14da0bb40298bc3000201ec5368d07002e33740748073014a213c462802711c256cc591817280a7008400281110206005c536811b199204545e18001004201ec1438647182219044d685ef01960b5462591b300a63d2208dc1030222046c08ac01703862ffa088c8dd02062f0c66f800119ba13ec66b81110f863322088cc81260a29b2081c05702061d743ad8cdf02221e4402f800109f6335c66e8bc3135a1f0c6648c8114da10bc3d582392b6630c4067838a822327644708d770002102c60241038f363802033cc2504e2019c081410d871a0dd48784093a94201e637a8056805f16ec0c882c12bc1008e02f802f24a2107c04a8003084209ec14d829d012617ec03c80230042000449a80050ece301c40481390c0e504c6ff85df08620dac044842519e2041467f407984f649446d980211b7e24d2017c09500ae1bd420f940d0912110401084210002017c2fd829d280e00bc1b28079052500be810802f20e104160b2937881bf118c00240d98bf22c6c03f40bf88fa020474282cb0bf2000c43885f7064602c41c080bf01a23c1458d9644817f17e402f80170432365c9978e09142502c6165811111bd02be09482ca813700840388a40810311f407e805d0c8e189c2fb80030bf20b2c16182b10196026c08480808137005c23e82cb0432005c001847d05860ac40658e8505961f442f280fd00ba191c211809b035a049491b8fc5047a04fa04dc6470c4e17dc2fc808187021c0c696405d88fa000c16182b1019619fc165849d0c8e1f442e286270bf20c9c354808100ba0c2c50189b1236e483c22b82a50845017624e85f70c8e189c19180170006179402e879d05960b0c19380810562032c354867f0eb2037c04d80af01b202fc0e08ab31c1d02be5a990e4813712742fb86470c4e0c8c00b80030bca01743ce82cb05860c9c04082b101961aa433f87590fa2037c2fc809b015e2d4c7bb904f0eea0a2c8a88883020902be24e830081372d3c004809b04de036409580bf0941026e82791591eee04341458a2e8103000c15880cb0d521574037c0d10306090202ecf03036100ae009802a805f433428490ca8027004c00b802f014e004c00b86f700ba209402e80130dee025420e801706e20de4037841b0162281cad987a112b208844488dc680df16f4009405d80061cd439786a70312277a029d32f296a0f22009c5c3012a107400b805d013615d40b3862b00060454037813d06620cac0a18013041e499c0299515152a0b9c310406f80061d6c2e981b10b5101762e1801703d65924a4c81a9012a01749db86330c16148c4ac858d2b66033c06380cd00065124058808106620cac09d803b216e228401e806f01d5020605885c30c66182c4ac96490876050495886bf0f420a7c11080af08464ba444883290522371a02ec0b102fa01740588003002e170ca4c8095066237ec21185d5012a09449db827d010105f600180170b86526404a85eb16720a7c9db89590ab215742ee934b038a24ec198417b8b52026c42c416d826605963e0932682c31b4c35a837328a9057e4008e2682a3210c45941298212012c094410982de0594193800303ae0774743810902fa04ee01d8422826b1bd40024043806e010c79f412b85ee4d7a02ec47d00b901fe2fc807e81ab082406a41258daa1582090c71302a1047e02183068217087408540a58f12153a00fc01d003d02760c880a4801f0274007411d804236d208ac5f1052d03fe125847681d7004430440d78046098206ac1a7034902de10f80fe814b0a1491440838006323a03bc759050d01a697d84e527c9016e3cd811c804b4a9436d86d710b500669bc83ab274a19e2000c0771606016c580802100020064a0f808315d22c1c04483ab261e36049bc884b117e21443f788492d1a28043bd891500622bf40128ae10e02161ca93872b259e1ca432b8039048a1b2c19e402580b6008458080010032507c0418ae9160e02241d5891500ee2c0cb468a01261e360401894b915fa4de4424922b109a20cc0128ab700d2219456a817f24d61b2c0fd82550cd501a604a95b280630254075931f03020614124402581062ba402d8b0100022c1c03b8b0300320224b468a010042507c1d5930f012a360407585fb2b66035a00cc05b160201dc00c80a51b0100660008b0701062ba40188019074e2b841568ac9004a016c1178b0100ee2c0cb40927300d1029602d80771aae3aba018c02501062ba402d8b0100ee2c0c0109349261e28046ab8d80804b0004583805b160214d457d8527004a02e4b2b402580022c1c01887190e4a016c5808b250356149c155802101062ba402d8b012626) (ReplayFast.packedGroup 6 0xc404a85f11aea1c447418071212d0386009814f014e15642f88710818b004c006802b0cbd02d604a8237266e02d401880c5012a488c11b92030416088c70f40c5802e4e543d78d011002486c00187af014e025406692030b82498a05ad395018a02d40538294818b029c74140b5814e02d429389b90f5e0254066892d240502d604a8237272a4cdc0538057002e117429c943a8063005c05380571172253c0188952814f494421780950246033405a809b134e029a05ac095024608e4ad993b71862224c314839e81530254211408fa19640941468f5c8027512400b8013011e015c6c180b50f5e081c09e803a80270254091801301520314205872d1bfa1dac2058095006204eca108b80818b02a404794b88153023c2fd80e10f5e031408d8953018a025421191910151046e04a83b4818b524c35a803a816b03142fd808f00ae02d404880e1924e17ec08d85f10bce0254070849f256e04bc2f082a882370e0c87d8201084d031604a808f15b656fc0628ee68027025409180030026321c04780cd018e3804a5c85490d7605ea062c00100ae005ca1180310e95023e3d781350236091c11c8095260a1d6c04780c70cb2031209ac11b047202549db84270445046e68380a9026a598c08d8bcc826b1ebc09f8135085d04fe01387af1a0e02a404a8017019a031cb318625260a108c3ad84431bc102a604a8006810329fc04080a88177102c05d40a98152281209ec02125d234740cf8022826f50b42914135934e00ea095c0211eb504a629d9568824b00848114061832a0182090c00d0075047661b94110ab1046e280800080ef1d9403b410782320304083828b15b1041e0838f8109663cd208cc7d10045045668e80008227003424d410d8bae08cc2fe40f7946252fc6e840f388fa21c206cc16b123903561a181bb102d03460d688a0818b4edc910824e80b315ec02c857c8183041c7d984b320b102fe08f91d4815700140b58ea881530304507409393c61762041c99102a1020627a8501151901760c882a2801b003437b80010112020c2ea805d0646380401392510a020564001832700123a44038812101ed0176041841b0baa107c0008003001a1bdc191805d297249440408cb31bc2005c3cd819b1cf606c403d8d55024201c2040c0830926106c20f8001004209ec193840880bb124c041841b0baa107c000802100061bdc2e2805d02aa494410091b10b660c9c04085fd04f61022040c6f70b8a17e4a5f80810701017637b80210106102c04981350bf20c8c015819b01520084041840b026a17e402e8b0a8127020c20586bb0836175400680890002008437b85c5002e17f413d800513ba140c1bc8cf919360eac7504083801a022437b80830d76000410e802b1c02009c40493ab05a217cc28093eb19a633c453b8c53033a14c406e83bb02ee0ccc3f493a901721052041c0030dee171404194af04fe2022041c6f70b8a024c0fc80828153237c1c0409381260c8c006808900061bdc01583590b8a0c9c26983fb015252e41ec84e709d20be43b182090a5a0e7c0558871196502ae1bc81f0815352fc9d382ff085e15f42bd8edf0c0e39ec101875d1b5a11642c840938992020e40a8422801b003420a40818c3e07d48e0406f804e0dec4858b04801b0344040816706f20a6414e85f900060c9c19186f70056171405f84230126076c0f081f5001a0354509806f2b6602ac062406f83b6059c06c8211015202ac037808281b3019412040d583b6000c10d93e50916469c45682c28127059c13d800314062c5c245809301e6115c8d3899d0eca25c4a53839f0d523a840868e2e817f059c1bc83710bf2000c19386f70056171420d94930232269c35487a1281e111444881cb0585020619383230dee171404080230bfa0aec02689a701aa044a040c00306461bdc01593c127123a14438808101a202fc1c08dcf01b20d5a089c003281e4f4c0af8380807f00fc7d9410380560b0a023c225008d03a620d876c81c7005c6cb825280e701cc2e185990b2e58e442c80e905320b2c1618e8529862abca0080e281d303a42e187452c7201cc2cb85d71b420b2c1618e850046530c195832f23963bbc9ca925302061c242a2852f1885040e8e588b316b604ea074c5c310b201cc2cc859729e62abc16582c31d0a530c13680e3ad1e06b44ab40738b86599412385970b32111494c84890c7e170cb3282470b2e1664222932f059601ac3a2404781b60b4a013c073192a011c1ac802101d208ac013837d19be22244268833109221443c28371189600041db80e31c0103a6023802706fa29b40008cdf09f6335c081802100e6325402383590002005c66e8c69109248ac074802b0aea0b0c6fe82a105ae3322081c02100e6325402383590002005c66e8c69109622fc013809509361a3c07482cd0056338459c8089121a336408188e70f5e0b0c19189972985040e013837d008d01ce0138379008f009c0239277020650d403941038206011e02380008223008406f4047992a011c7f98026808f089c1db8027004217e466e8789008e312c1ae83d1109a2144424883301c6021c12c40e3a45621ec0bb80270bf2337413d8cdf101213ec362833f28621f0c664863706261bf407180e92ab24fec53640e3860a008407182d71c7a0a8419c8199074631da023c227004e)))) (q (q (ReplayFast.packedGroup 6 0xe04ac59557013501ae08d81070279016e090801a805340c481187212065006e2fb85f9033e006c0ba80e28037067c01090cb0036124c775401ba92600a42fc807701e6016c3cd81a304ea004400d80a700d64d9202dc07f00d901260768330808f0424021c04b002500c63c48562805b000401680310c0e027c0168047192d00c604480490062324c06e802d192e05e40318bb300f60894010805f1abe010c02d87cb0f921f841998b83037a04aa02dc04900c62ecc03d80210062324c112802d019632742fb86068087018c0168c97013e010c01c40318092018c112802d192e027c00f84fb193e1e5c5188f0b0a4e46cc0448203010a192402b84f5004e016c29f84510061021604f8049005a325c03184fb193e3c2c0448a3102f2089463784250122009c02d853f194232640ce9327113e0214600806982c201a2048c02d1289018e2fd802d0c0d016e015854b0261011ea27803989ea009a016c001005a009c0318038805b00b404f91c108d64fac1ff87c31926011c0448049039237fc64c8ca12cce226c43c93fb193a52fc02d85f9097e12f4170825e80c700b404f806302c2009a031c02d0002011c044810b030e1b740ac9331029a0dcc63283052a1a566c6504047813e3c2c0008c9f008e504c04f40478a02009a016c02d0bf2047409780568073140464f402d987e027c0248bb300c6072464c8001012e02441128177016e00b40238039180202e43e587c91066043c41c8ca11932022408282a1055a4d9c632410fa89e47e44f88c9f0eba082cb38942e817300045d98091009230fc0bb809f00c6072404b8225193200e4600809f009200840348c930196016c64e40398776036ca098089033a0cdc19d8821106600e2023cc3f000205dc0488bb3009202e40878c01008e1f2c3e48833245600e2087c09f00c6072404b80490002089405c810f0f9230fc5d98091016e00b40bb8c990776047464980dd066606740d0808918ca08d42a693e2823b1f0c04f410f8092008408780dd00d2324a082c19d187e0eec024889506664c9c06e84251b86324a016c1770092089404f81c9077600840a981970fba1f7c3f1922b10621fac3e68039180200b405c810f02de07dc0448973039902de04f8dff00c500b6024822502a6065c3ee8895013e072464c8ca102de05c40b4808912e620640ce8a832cce4c9c1998c6508d6109406e924b005a324a031c09f004e00043e18c930a02327c0248225012200842fb812f00c5027e0248c9b013e015a007c1590316003c199409f9876007c09a4063809232745d98c8100c6327c029833480c700040318049012e2e6c64e4063938e018c0d98bca8087027c35a8ada80630cd424986e10882469c22b8455093e1d94324841b023a008c6ac83592646034c3378001004200c45d983f3069a010c93c403180420f4405b8031020a00f205bc3b7004202dc6758bcf183a05e406d8146816f21443f783b700420eac05b810519c62f1c0bc8146820b0eac47d8bfd020a02e4411815a826315a4265404785d6011a039c5c500e5047e2e681f880730bac12b400f8072003a04bc097009104762e28130821b03e400240d19d0a0342081cc89277a025207ad68f253102d600982ca816300ac161800d278602c446f8b3d016903be0b18012810b0ef406d831a80ff1f442fc808516820574014401f8056052c00f85f90bee03d41c0807f001a0b845d6407f8bf217dc00f80f5070258f420d928d0406160c03685f9005617dc20d80f5003e0e04946807f01de19141fd811d061e21c409f401f8bf205742f785f90bee191400f805f0bf2043401440b58c82191c1a880b5062a1054a61810280830b6c4ad403f8082047c01f40bb95b239b47ae907502923ada001c0030175057e00185488027004caed40ab802602aa06cc01301b102be00980ae8117000c045402d800600b201ac003006904c6001813082af004c10c4139802604e2076c00301d905560018f9882a3004c6ae4143800607ca0a0c003088901ae009806a827f000c782413d80262ffa09dc0030a8104d60098354825f004c4a041238026121208ec0030d29046e00988cc8103004c040411380263b2207cc0130de903ae0098e9e81c3000c6e740d380061c52067c013268903360098ea8818f000c32c40c58026557205ac00312dd02a600993a0814f004c06940998026289a04ac0030b65024e0098a3c80f3004c53b4063802629d2024c01314b500f60098a788063004c538401780f2004e04a8123019e004c04a8113007a02549db95b3002602d401883810f5e00ac00b800d0076200416194c30792391a01ec02b2cca004c3d7800d007602d404d40318f5e031c0098373001a00ec0549191005612dc06680b5012a005c00180310eca018c02480e1007a01c407580990b29012605387af002e015c0318d8308ba02d4af780130062031455380b906b20254293809300e204ac0c881d30091024e3b28099023900f63d780a7002e015c0638013001a00ec0548093018a00ac25b80e100e202642aa8315264a0c846f3803d11c1038604a80f9024a51fc33b40638f5e031c009800d007602a400b803101261d9400180a7018a033432886490be2103caa08715128e0c5c648882d00c614da018c7af0026003401d80a90baa029c062800301c2053c1b99191016a) (q (ReplayFast.packedGroup 6 0xa6405d8e85058617ac2fa804f167a3aec84f804480133be408c803f02560024017808c8023004400e8025823200e40078331004a001a00ec011003a046414f80258056058a00ec119066200ac2e2829f0bae0044028801d008e02cc161401d86960d24063813b01920ada008c0110056010c20a4011802200e41984011823209ec02683250d0200443cc96910a3600042498e6d0049004608c804d053e175c34085c5012a00ac02a827901ae004400e83cf01fd0156186809a809b046414f85d7009a09e40088053805602d2027c0b302062e82026c33102320a7c134804980560342023c27902060074a3a4039823200b600780070b8a00d40194025a49e05140c98f3480470464047828b0512051200cc02b015d0056409808105f601ba007c019002a003c970808880333ba400c8bc8802b0054011801917da003c09380008047000400c80c5001e01dc0278bc901324dd4032802500450066928800f801e011c7858048801f00545e78077005a0004024804d0132011c044800f00ce115ca068425081628c40b68bc5178e14fc01c400f805a000411380210132014c0448951129a01dc98d88510fde212402683b700aa485400c807501f6003c0e7825d178e53245d44019805a000411380490042026403b931b10a21f3c0238117019607dc5e080191462009c29f806880ab01243e9804680a700b40298015179d013600a804d179e00b4029c3ab0111013600a8bcf01120124023802b0026026403b802d0002089c010931b10a21fbc06d8797009a15ec293853f178e073c0c683b0809b008403b8099002600b4000822726362124915926d054221443f780271d6204a2024c099002a2f3c000802d179a01dc277884f118a0bec026806700922f02026c0470f863782023c07700d62f2200ac01700a6105400a8ac2804749cc009c04d172a004ca9d8023009a018c5ca40238002008c02380171839011e03c81c6804701e402f8c17044e008c3c483b7009a024c17d8083008e04cc1d58533033a05b447d88511092158c1f080a1017a1f3c03d895f00aa13ec065805a808f01f403c804728262d0a023c07d011205bc023807e8107305403e81c900f601fe27d8c1280fb304403c8501183501ee60d8079809a17ec5ca405f80be306a026c27b0099017e2818000809b017c60b80010a06306c680804c80bf01345ca95c318360004011809309f6320402dcc130f86303a026c119000201345ca809300f600b40098017183a02241d5812a809b008c009802d012608ac5ca80210002029403d88510f9e032c60787c31e16304c27d8c1a8027008c0498111182d001620a81ad000a00ac0094005805600d402c816f082a078c02f816711fa146c947800715b612040028ac2809318dc8d04035823200ac01a81ad009a356402d85a7127e0b0c16594c30092004a02dc02b00b60b2a026c02b0099016e01a802b035a016c03c82c3015a004c0b1897a80b7034c015805b01ca0b0a03ccd010bf6008400f86d31dad016e1e78aae809b022c10b82c28077008468e40358042045200fc01f00f2021a00fc41500f200ac20d85c70842013401d89a70586055c0b3830b251e504c08f84cf0d52020c01a8a0300b6007c03f895b00f901e6006807880bb065402e4079805600ec165406b813200b417d80de80ab03ec199818b025a0152032d375114e22fc3f588a5107214e438083a9287e0974942830502a65142023c065046a15340a1841328c900c60788155157d00969ce8ba8802f00ac23380470e62152c013931500a6149c4e9800124a200c42808017004a00346624017805a005c03c8da51b5a20243e18cd2806302240ac80210061011e233854b004e008498a808900a6149c4e9856d000205649288031805a01c4280801700f2322c018403d847e011a002cf0b0042059c67f803d010a01ac00240858f86504c47f8cea8037006c091406f803601ba03fc01b015501f600d80d880ef006c5e54073803632ca036c01b018501ae00d89f280cf006c089405b803603e202cc01b041d013e00d80ea808f006c400404580361a1a01bc01b019900ce00d92c68047006c60c4017803633ea00ac02b0a2e008c0258ca50036008c025804d002a37fc02980330b2e166435b84d7092201cc01b83812c7a005a01bc02b2c72202c4a48d408067006c011804d008a014c15d40238056059c009401f80360432001c01b0006008c7b24003800643cc01984932062007ca0590d6803f007c023800321e600dc019849307e221844038f9f009e435c006903110564442027c00321e600cc249940b206100ce00190f3004e12bc888800d21ae06540004003803e171c976801b000a106c886800301d228c402c81388007106c00f85c70502006c002857321f2007c0279109092a137c01980f900063392019c01b1a32388c470401f803e40c4019800d222243cca9b8fd2806740c47e981191eca064400d805b221a3f4c00f800d222236bc2e381191eca00cc75b907f096627ac3708b2d221212f457d405b80363f4c00f800d222236bc2e381191eca149c25c807d1d6e001413d907f258e03dc07c837300cd007e08c8fd31eca435c0c78000803710543e8801b0bde179400f80fd0161007e00d800d00b60b8400f80570bf201b408493c100d501b600d800d00b60b842fb85f90152) (ReplayFast.packedGroup 4 0x135c0134015801a007c01580150dc2008401980390046001c96f4031813a00ba00ac381001a555c0388014805300dc02040138062004a003c00700510106020801280370b3400d4049800e0302023d665002500de1668036808b0b34a61404392b6004a01fc2af002500e600390248067001c7d7402f800e3cfa012c0072041008e0039032803b001c8164015800e0492008c379001d00265cc832e800f00ac008800f000e007ca3f8022800f001c0578008802300ac0088119053e005400380170651005608c801f0cea005413d824d100a217c08c802113123d7200ac02b002200541658119053e005e02580ee802b004402e8000802300640038009801a0cba003c01f0022002400383230642041c08c802b096e02fc402885f04f60b0cb3282a7069a175ca7982dd01aa00cc3ac814e800f09ec08c80070bae00940158e8505960b0c00a810100e5005606783308013003c00e8323005612dc008829927ca0de41b8837d06420464b328f032936135c84f8141001202ec342802f002e2acc0f48014805f0c84191909f09ae04f402b401d8022046414f8267003a1a042e2802b1e06025200ec3310022046414f826500910046008802b02320c8c19084b7003a008456c80f516c20d3405d401d802200ac19184b70642046413d837106f2))) (q (ReplayFast.packedGroup 3 0xcc2dc88c300160182002c0070662004414f80048023001c195802b1d0a0cc420a815105e90036003802100490026194803b0d0200a2003c1190032001c008800d003e041c013800700220de41b7800d003e00ac00480470042332c0188000800f046401580af001a007c024802b05860cbc00385eb0bea0dc401b4007801a0cbc01582c3003e00f400985e70be200849ee8006802700ac161803d001a0054197801f009210547428051070201640709557061e0d140228013004e007c01584db1a0609040af803f058d001e01980390046001c139801c802b003400f8015009200ac16185f50bd60dc41978037967a) (q (ReplayFast.packedGroup 2 0xf4c1618e850eb61d6407381ff0406124c3548043256e000409b803b232a06b426680a3018e006c706841918590026003802d000b001c0018005035a4a3c0294005800e0cc2001c1190056001c01a8415000a1714036800f053e005c0038035000a1714036800f053e003401582c3003e0024001802f0072) (ReplayFast.packedGroup 0 0x46400485eb04f6000c0038005251e5a4493b85c5006a007c0159581082a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36709 : (runProg 6 (evenMask 217) (s36709,get4 s36709 0) p36709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h116
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z7152 u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,(R (R Z5455 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u49 Z2706 49),(R Z6196 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3691,(R Z7319 u88 88),(R Z164 u36 36)⟩,⟨Z973,Z4885,Z973,Z973⟩,⟨Z2121,(R (R Z5679 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z6386 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z359,Z4018,(R (R Z7546 u88 88) u104 104),Z359⟩,⟨(R Z1205 u22 22),(R (R (R Z5025 u38 38) u76 76) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2258 44),Z5817,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3128 63),Z6616,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4482,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1445 u76 76),Z5179,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2504 u104 104),Z6016,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3269 63),Z6847,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R (R Z7203 u82 82) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),Z4769,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5487,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6230 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3746,Z7361,(R u1 Z201 1)⟩,⟨Z1023,(R Z4913 u76 76),Z1023,Z1023⟩,⟨Z2143,(R (R Z5724 u38 38) u102 102),Z2143,Z2143⟩,⟨Z2994,Z6444,Z2994,Z2994⟩⟩,⟨⟨(R Z401 u104 104),(R Z4106 u76 76),(R Z7617 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1317 90),(R Z5045 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2344,Z5846,Z2344,Z2344⟩,⟨Z3195,Z6698,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),Z4546,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),(R (R Z5238 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),Z6062,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,Z6970,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R (R Z7231 u82 82) u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4806,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,Z5601,Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6264,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3826,(R (R Z7490 u88 88) u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z4934 u76 76),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2169,Z5749,Z2169,Z2169⟩,⟨Z3018,(R Z6512 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4186,Z7651,(R u65 Z437 65)⟩,⟨Z1366,Z5094,Z1366,Z1366⟩,⟨Z2377,Z5870,Z2377,Z2377⟩,⟨(R Z3226 u94 94),(R Z6752 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z683,(R (R Z4613 u38 38) u102 102),Z683,Z683⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5277 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6120,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,Z7062,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R (R Z7277 u82 82) u104 104),(R u65 Z116 65)⟩,⟨Z941,Z4853,Z941,Z941⟩,⟨Z2040,Z5649,Z2040,Z2040⟩,⟨(R Z2882 u52 52),Z6346,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u15 Z317 15),Z3868,(R (R (R Z7515 u88 88) u94 94) u104 104),(R u15 Z317 15)⟩,⟨(R Z1177 u88 88),(R (R (R Z4993 u38 38) u76 76) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2193 44),(R (R Z5801 u38 38) u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3071,Z6562,Z3071,Z3071⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4334 u38 38) u102 102),(R Z7748 u104 104),(R Z484 u26 26)⟩,⟨Z1402,Z5147,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,Z4686,Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5299,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6164,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,Z7117,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,Z7162,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4746 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5461,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6203 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z173,Z3703,(R Z7332 u94 94),Z173⟩,⟨Z981,Z4890,Z981,Z981⟩,⟨Z2130,Z5694,Z2130,Z2130⟩,⟨(R u113 Z2956 113),(R Z6398 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z369,(R Z4054 u76 76),(R Z7555 u88 88),Z369⟩,⟨(R Z1259 u26 26),(R Z5029 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5823,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3153 127),(R Z6638 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4510,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1456,Z5187,Z1456,Z1456⟩,⟨(R u49 Z2511 49),Z6027,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z6873,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R (R Z7207 u82 82) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),Z4776,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1893 u38 38),Z5495,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2783 86),Z6236,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,Z7376,(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),(R Z4918 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2147 44),Z5731,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z3001 90),Z6458,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4116 u76 76),(R Z7633 u94 94),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5052 u76 76),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2349,Z5850,Z2349,Z2349⟩,⟨Z3200,Z6719,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4590 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R (R Z5249 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6088,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7026,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R (R Z7238 u82 82) u94 94),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4810,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,Z5607,Z2002,Z2002⟩,⟨(R u127 Z2846 127),Z6278,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3831,(R (R Z7501 u88 88) u94 94),(R u86 Z281 86)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2179,(R (R Z5789 u38 38) u102 102),Z2179,Z2179⟩,⟨(R u63 Z3036 63),Z6536,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,Z7684,(R u65 Z447 65)⟩,⟨Z1381,Z5123,Z1381,Z1381⟩,⟨Z2384,Z5915,Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R Z6760 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,(R (R Z4618 u38 38) u102 102),Z691,Z691⟩,⟨Z1617,(R (R Z5281 u38 38) u102 102),Z1617,Z1617⟩,⟨(R u113 Z2572 113),Z6130,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R Z7083 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R Z7293 u88 88),(R u65 Z127 65)⟩,⟨Z951,Z4858,Z951,Z951⟩,⟨(R (R Z2056 u36 36) u38 38),Z5656,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u116 Z2886 116),(R Z6354 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3879,(R (R Z7521 u88 88) u94 94),(R u79 Z334 79)⟩,⟨Z1187,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1187,Z1187⟩,⟨(R Z2237 u108 108),(R (R Z5805 u38 38) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),Z6567,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u90 Z495 90),Z4428,Z7758,(R u90 Z495 90)⟩,⟨Z1412,(R (R Z5160 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5983,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),Z6817,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4708,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5307,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 Z2682 116),(R Z6172 u82 82),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3451,(R (R Z7121 u94 94) u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R (R Z7177 u82 82) u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R Z4750 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1799 100),(R (R Z5474 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2738 113),(R Z6210 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3726,Z7341,(R u100 Z180 100)⟩,⟨(R Z992 u52 52),Z4896,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z2135,Z5707,Z2135,Z2135⟩,⟨Z2966,Z6404,Z2966,Z2966⟩⟩,⟨⟨Z375,(R Z4080 u76 76),(R Z7566 u88 88),Z375⟩,⟨(R u90 Z1265 90),(R Z5034 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,Z5830,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6660,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4522,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1469,Z5210,Z1469,Z1469⟩,⟨(R u49 Z2518 49),(R Z6034 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z6905 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R (R Z7213 u82 82) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4781,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z5504,Z1912,Z1912⟩,⟨(R u86 Z2797 86),Z6244,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R (R Z7400 u88 88) u94 94),(R u65 Z232 65)⟩,⟨(R u86 Z1053 86),(R Z4924 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 Z2151 44),Z5736,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3005,Z6470,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z414 1),Z4146,(R Z7639 u94 94),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5061,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2355,Z5858,Z2355,Z2355⟩,⟨Z3209,(R Z6734 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4598 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5257,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2539 113),(R Z6102 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3327,(R (R Z7042 u82 82) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3618,(R (R Z7246 u82 82) u94 94),(R Z87 u82 82)⟩,⟨(R Z887 u22 22),Z4835,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2022,(R (R Z5622 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u127 Z2852 127),Z6292,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3847,(R (R Z7505 u88 88) u104 104),(R u86 Z290 86)⟩,⟨Z1141,(R Z4964 u76 76),Z1141,Z1141⟩,⟨(R Z2183 u108 108),(R (R Z5793 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3050 127),(R Z6542 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,(R (R Z4219 u38 38) u102 102),(R Z7693 u94 94),Z455⟩,⟨Z1389,Z5135,Z1389,Z1389⟩,⟨Z2393,Z5959,Z2393,Z2393⟩,⟨(R u63 Z3239 63),(R Z6772 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z695,Z4652,Z695,Z695⟩,⟨Z1631,Z5286,Z1631,Z1631⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6144 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3399,(R Z7091 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3663,(R Z7308 u88 88),Z139⟩,⟨Z964,(R (R Z4871 u38 38) u102 102),Z964,Z964⟩,⟨Z2107,Z5661,Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z6364 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3883,(R Z7527 u88 88),(R u79 Z343 79)⟩,⟨Z1191,(R Z5008 u76 76),Z1191,Z1191⟩,⟨(R u44 Z2243 44),(R (R Z5809 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u116 Z3106 116),Z6579,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u90 Z505 90),Z4446,Z7839,(R u90 Z505 90)⟩,⟨(R u90 Z1422 90),(R (R Z5164 u38 38) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2454,Z5991,Z2454,Z2454⟩,⟨(R u127 Z3260 127),Z6825,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4716,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5431,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R Z6179 u82 82) u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3458,(R Z7127 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R Z7184 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z4762,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R (R Z5478 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6220 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3737,(R Z7351 u94 94),Z194⟩,⟨(R u116 Z1005 116),Z4903,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u44 Z2139 44),(R (R Z5720 u38 38) u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2989 u26 26),Z6416,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z379,(R (R (R Z4088 u38 38) u76 76) u102 102),Z7596,Z379⟩,⟨Z1273,(R Z5039 u76 76),Z1273,Z1273⟩,⟨Z2338,Z5839,Z2338,Z2338⟩,⟨Z3185,Z6670,Z3185,Z3185⟩⟩,⟨⟨Z618,Z4538,Z618,Z618⟩,⟨Z1491,Z5216,Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R Z6046 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),(R Z6949 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R (R Z7227 u82 82) u94 94),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4801,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),(R (R Z5589 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6254,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3811,(R Z7412 u94 94),Z247⟩,⟨Z1063,(R Z4929 u76 76),Z1063,Z1063⟩,⟨Z2155,Z5741,Z2155,Z2155⟩,⟨(R u90 Z3009 90),Z6490,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4170,(R Z7645 u104 104),(R u1 Z423 1)⟩,⟨Z1356,Z5072,Z1356,Z1356⟩,⟨Z2364,Z5863,Z2364,Z2364⟩,⟨Z3217,Z6742,Z3217,Z3217⟩⟩,⟨⟨Z671,(R (R Z4606 u38 38) u102 102),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5264,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6110,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R Z7052 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R Z7256 u82 82),(R u1 Z92 1)⟩,⟨Z925,Z4848,Z925,Z925⟩,⟨(R Z2028 u104 104),Z5637,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2873,Z6326,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R Z7511 u88 88),(R u15 Z305 15)⟩,⟨Z1154,(R Z4987 u76 76),Z1154,Z1154⟩,⟨Z2187,(R (R Z5797 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z472,Z4240,(R (R Z7714 u94 94) u104 104),Z472⟩,⟨Z1394,Z5141,Z1394,Z1394⟩,⟨(R Z2398 u102 102),(R Z5964 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3248 127),(R Z6794 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,Z4668,Z704,Z704⟩,⟨(R (R Z1656 u88 88) u94 94),Z5294,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2632 113),Z6155,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z7106,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z153,Z3684,(R Z7312 u88 88),Z153⟩,⟨Z969,(R (R Z4875 u38 38) u102 102),Z969,Z969⟩,⟨Z2113,(R (R Z5674 u38 38) u102 102),Z2113,Z2113⟩,⟨(R u49 Z2932 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3982,(R Z7537 u88 88),Z353⟩,⟨Z1201,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1201,Z1201⟩,⟨(R u44 Z2249 44),(R (R Z5813 u38 38) u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u116 Z3115 116),Z6595,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4462,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1431 90),Z5173,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2478,Z6006,Z2478,Z2478⟩,⟨(R u63 Z3265 63),(R Z6837 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4734 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1752 100),Z5443,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6188 u82 82),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3465,Z7133,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7154 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R Z4743 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),Z5457,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6198 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3696,(R Z7321 u94 94),(R Z165 u36 36)⟩,⟨Z975,Z4886,Z975,Z975⟩,⟨Z2122,Z5686,Z2122,Z2122⟩,⟨(R u113 Z2952 113),(R Z6387 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z363,Z4034,(R (R Z7548 u88 88) u104 104),Z363⟩,⟨(R Z1208 u22 22),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u44 Z2261 44),Z5819,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3140 63),Z6623,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4498,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z5181,Z1447,Z1447⟩,⟨(R (R Z2505 u104 104) u108 108),Z6023,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),(R Z6856 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,(R (R (R Z7204 u82 82) u88 88) u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z4772,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5490,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6231 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,Z7371,(R u1 Z206 1)⟩,⟨Z1037,(R Z4914 u76 76),Z1037,Z1037⟩,⟨Z2144,Z5726,Z2144,Z2144⟩,⟨(R u90 Z2995 90),Z6448,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4108 u76 76),Z7622,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1318 90),(R Z5047 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2345,Z5847,Z2345,Z2345⟩,⟨Z3196,Z6700,Z3196,Z3196⟩⟩,⟨⟨Z643,Z4548,Z643,Z643⟩,⟨Z1499,Z5243,Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6063,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z6975 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R Z7232 u82 82),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4807,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1978,Z5604,Z1978,Z1978⟩,⟨(R u127 Z2837 127),(R Z6266 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3828,(R Z7491 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z4935 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2170,Z5750,Z2170,Z2170⟩,⟨(R u63 Z3024 63),(R Z6518 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4188,(R Z7669 u104 104),(R u65 Z440 65)⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2378,Z5874,Z2378,Z2378⟩,⟨(R Z3227 u94 94),(R (R Z6753 u82 82) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z688,(R (R Z4614 u38 38) u102 102),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5278 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6122,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3376,Z7067,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R Z7282 u82 82),(R u65 Z117 65)⟩,⟨Z948,Z4855,Z948,Z948⟩,⟨Z2050,Z5650,Z2050,Z2050⟩,⟨Z2883,Z6348,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R (R Z7516 u88 88) u94 94),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R Z4999 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,(R (R Z5802 u38 38) u102 102),Z2229,Z2229⟩,⟨(R u44 Z3074 44),Z6563,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4336 u38 38) u102 102),(R Z7750 u104 104),(R Z485 u26 26)⟩,⟨Z1403,(R (R Z5157 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5978,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6802 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,Z4688,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5300,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 Z2678 116),Z6166,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3436,(R Z7118 u94 94),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,Z7169,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4747 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1796 100),Z5462,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2731 113),(R Z6204 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3704,Z7333,(R u100 Z174 100)⟩,⟨Z982,Z4891,Z982,Z982⟩,⟨Z2131,Z5700,Z2131,Z2131⟩,⟨(R u113 Z2958 113),(R Z6399 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z370,(R Z4070 u76 76),(R Z7556 u88 88),Z370⟩,⟨(R Z1260 u26 26),(R Z5030 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z6640 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,(R (R Z4518 u38 38) u102 102),Z567,Z567⟩,⟨Z1464,Z5189,Z1464,Z1464⟩,⟨(R u49 Z2512 49),Z6028,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3274 63),(R Z6887 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),Z4777,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),Z5496,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2788 86),(R Z6238 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,(R Z7382 u104 104),(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),(R Z4919 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2148 44),Z5732,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3002,Z6460,Z3002,Z3002⟩⟩,⟨⟨Z406,Z4122,(R Z7634 u94 94),Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5053 u76 76),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2351,Z5853,Z2351,Z2351⟩,⟨Z3201,(R Z6720 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4592 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,Z5251,Z1516,Z1516⟩,⟨(R u113 Z2536 113),Z6095,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z7037 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R (R Z7240 u82 82) u94 94),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4811,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R (R Z5618 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z6280,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z3832,(R Z7502 u88 88),Z284⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R Z4960 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2180,(R (R Z5790 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u63 Z3037 63),Z6538,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4210,Z7687,(R u65 Z449 65)⟩,⟨Z1382,(R (R Z5129 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2386,Z5918,Z2386,Z2386⟩,⟨(R u63 Z3235 63),(R Z6765 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z692,(R (R Z4620 u38 38) u102 102),Z692,Z692⟩,⟨Z1628,(R (R Z5282 u38 38) u102 102),Z1628,Z1628⟩,⟨(R u113 Z2573 113),Z6132,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3394,(R (R Z7084 u88 88) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R Z7296 u94 94),(R u65 Z128 65)⟩,⟨Z952,(R (R Z4868 u38 38) u102 102),Z952,Z952⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨(R u116 Z2896 116),(R (R Z6358 u88 88) u94 94),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3880,(R Z7522 u88 88),(R u79 Z335 79)⟩,⟨Z1188,(R Z5004 u76 76),Z1188,Z1188⟩,⟨(R Z2238 u108 108),(R (R Z5806 u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3093 u52 52),Z6568,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4434 u38 38) u102 102),Z7765,(R u90 Z502 90)⟩,⟨Z1413,(R (R Z5161 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5984,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6818 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4710,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5308,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6174 u82 82),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3452,(R Z7122 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R Z7178 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z4756,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1800 100),(R (R Z5475 u38 38) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2739 113),(R Z6211 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3730,(R Z7343 u94 94),(R u100 Z183 100)⟩,⟨(R Z995 u52 52),Z4898,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2136,(R (R Z5717 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2977,(R Z6408 u94 94),Z2977,Z2977⟩⟩,⟨⟨Z376,(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7567 u94 94),Z376⟩,⟨(R u90 Z1267 90),(R Z5035 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,Z5832,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6666,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4527,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1470,Z5211,Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R Z6035 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R (R Z7214 u82 82) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4782,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1913,Z5506,Z1913,Z1913⟩,⟨(R Z2800 u102 102),Z6246,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R Z7401 u88 88),(R u65 Z237 65)⟩,⟨(R u86 Z1057 86),(R Z4925 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 Z2152 44),Z5737,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3006 90),Z6472,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4154 u38 38) u102 102),(R Z7641 u94 94),(R u1 Z415 1)⟩,⟨Z1341,Z5062,Z1341,Z1341⟩,⟨Z2358,Z5859,Z2358,Z2358⟩,⟨Z3211,(R Z6737 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4600 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5259 u38 38) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2540 113),(R Z6103 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z7043 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R (R Z7247 u82 82) u94 94),Z88⟩,⟨(R (R Z889 u22 22) u26 26),Z4836,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2024 u104 104),(R (R Z5623 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,Z6300,Z2855,Z2855⟩⟩,⟨⟨(R Z295 u102 102),Z3848,(R Z7506 u88 88),(R Z295 u102 102)⟩,⟨Z1142,(R Z4980 u76 76),Z1142,Z1142⟩,⟨(R Z2184 u108 108),(R (R Z5794 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6544 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,Z4230,(R Z7695 u94 94),Z459⟩,⟨Z1390,Z5136,Z1390,Z1390⟩,⟨(R Z2395 u102 102),Z5960,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3241 63),Z6775,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z696,Z4658,Z696,Z696⟩,⟨(R (R Z1653 u88 88) u94 94),Z5288,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6146,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3412,(R Z7093 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R (R Z7309 u88 88) u94 94),Z141⟩,⟨Z965,(R (R Z4872 u38 38) u102 102),Z965,Z965⟩,⟨Z2108,Z5662,Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z6368 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R Z7529 u88 88),(R u79 Z344 79)⟩,⟨Z1192,(R Z5009 u76 76),Z1192,Z1192⟩,⟨(R u44 Z2245 44),(R (R Z5810 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u116 Z3108 116),Z6580,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z507 u76 76),Z4450,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1424 90),Z5166,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2465 44),Z5992,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3261 127),(R Z6829 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4720,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5432,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2688 116),(R Z6182 u82 82),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3460,Z7129,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R (R Z7188 u82 82) u88 88),(R u65 Z24 65)⟩,⟨Z758,Z4764,Z758,Z758⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5479 u38 38) u102 102),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2750,(R Z6226 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R Z7352 u94 94),(R u1 Z195 1)⟩,⟨(R u116 Z1006 116),(R Z4909 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u44 Z2140 44),(R (R Z5721 u38 38) u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2990 u26 26),Z6420,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z380,(R Z4096 u76 76),Z7604,Z380⟩,⟨Z1277,(R Z5040 u76 76),Z1277,Z1277⟩,⟨Z2339,Z5840,Z2339,Z2339⟩,⟨Z3186,Z6672,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z621 15),Z4540,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),Z5219,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2528 113),Z6052,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7228 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),Z4802,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1920 u102 102),Z5591,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2821 63),Z6256,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z249,Z3813,(R Z7423 u94 94),Z249⟩,⟨Z1064,(R Z4930 u76 76),Z1064,Z1064⟩,⟨Z2156,Z5743,Z2156,Z2156⟩,⟨(R u90 Z3010 90),Z6492,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z424 1),Z4172,Z7646,(R u1 Z424 1)⟩,⟨Z1362,Z5090,Z1362,Z1362⟩,⟨Z2367,Z5864,Z2367,Z2367⟩,⟨Z3220,Z6747,Z3220,Z3220⟩⟩,⟨⟨Z676,(R (R Z4608 u38 38) u102 102),Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5265,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6114 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R Z7054 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R (R Z7265 u82 82) u104 104),(R u1 Z100 1)⟩,⟨Z934,(R (R Z4850 u38 38) u102 102),Z934,Z934⟩,⟨Z2029,Z5643,Z2029,Z2029⟩,⟨Z2875,Z6328,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R (R Z7512 u88 88) u94 94),(R u15 Z308 15)⟩,⟨Z1167,(R Z4988 u76 76),Z1167,Z1167⟩,⟨(R Z2188 u108 108),(R (R Z5798 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3062 127),Z6554,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4250,(R (R Z7717 u94 94) u104 104),(R Z480 u26 26)⟩,⟨Z1399,Z5144,Z1399,Z1399⟩,⟨(R Z2399 u102 102),Z5966,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3249 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z706,Z4678,Z706,Z706⟩,⟨(R Z1657 u88 88),Z5295,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2633 113),Z6156,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z7107 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z158,Z3686,(R (R Z7313 u88 88) u104 104),Z158⟩,⟨Z970,Z4876,Z970,Z970⟩,⟨Z2115,(R (R Z5676 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z4006,(R Z7538 u88 88),Z354⟩,⟨Z1202,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1202,Z1202⟩,⟨(R u44 Z2252 44),(R (R Z5814 u38 38) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3120 u108 108),Z6599,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),Z4464,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1433 90),Z5174,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6007,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),(R Z6838 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4736 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1753 100),(R (R Z5445 u38 38) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 (R u100 Z2693 100) 116),(R (R Z6190 u82 82) u94 94),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3467,Z7136,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7157 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z4744 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),Z5458,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2718 49),(R Z6200 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3697,Z7324,(R Z166 u36 36)⟩,⟨Z976,Z4887,Z976,Z976⟩,⟨Z2125,Z5690,Z2125,Z2125⟩,⟨(R u113 Z2953 113),(R Z6388 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z365,Z4038,(R (R Z7550 u88 88) u104 104),Z365⟩,⟨Z1235,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1235,Z1235⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5820,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3151 127),Z6628,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4500,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,Z5183,Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6024,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R Z6865 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3551,(R (R Z7205 u82 82) u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4773,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z5491,Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6232 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3758,Z7373,(R u1 Z211 1)⟩,⟨(R Z1044 u22 22),(R Z4916 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2145,Z5728,Z2145,Z2145⟩,⟨Z2997,Z6454,Z2997,Z2997⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4110 u76 76),Z7629,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),(R Z5050 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,Z5848,Z2347,Z2347⟩,⟨Z3197,Z6710,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),Z4550,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1503,Z5245,Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6078,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R (R Z6985 u94 94) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3604,(R Z7234 u82 82),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4808,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1981,Z5605,Z1981,Z1981⟩,⟨(R u127 Z2840 127),Z6270,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z3829,(R (R Z7494 u88 88) u104 104),Z275⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4936 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2171,Z5751,Z2171,Z2171⟩,⟨(R u63 Z3025 63),(R Z6530 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4194,Z7677,(R u65 Z441 65)⟩,⟨Z1371,Z5116,Z1371,Z1371⟩,⟨Z2380,(R Z5886 u82 82),Z2380,Z2380⟩,⟨(R Z3228 u94 94),(R Z6754 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z689,(R (R Z4615 u38 38) u102 102),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5279 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6124,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3378,Z7072,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R Z7288 u82 82),(R u65 Z118 65)⟩,⟨Z949,Z4856,Z949,Z949⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5654 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2884 u52 52),(R Z6350 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R (R Z7518 u88 88) u94 94),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R Z5000 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,(R (R Z5803 u38 38) u102 102),Z2230,Z2230⟩,⟨(R u44 Z3081 44),Z6564,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u90 Z491 90),Z4422,(R Z7753 u104 104),(R u90 Z491 90)⟩,⟨Z1404,(R (R Z5158 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5980,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6804 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4692,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5301,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6168,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3437,(R Z7119 u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R (R Z7174 u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z4748 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1797 100),Z5463,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2732 113),(R (R Z6206 u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3706,Z7335,(R u100 Z177 100)⟩,⟨Z984,Z4892,Z984,Z984⟩,⟨Z2133,Z5704,Z2133,Z2133⟩,⟨Z2961,(R Z6400 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z372,(R Z4072 u76 76),(R Z7562 u88 88),Z372⟩,⟨(R u90 Z1262 90),(R Z5031 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,Z5826,Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z6652 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4519 u38 38) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1465,Z5191,Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z6030,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z6890 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3560,(R (R Z7209 u82 82) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4778,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),Z5497,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2792 86),(R Z6240 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7387,(R u65 Z226 65)⟩,⟨(R u86 Z1051 86),(R Z4920 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2149 44),Z5734,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3003,Z6464,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z408 1),Z4138,(R Z7635 u94 94),(R u1 Z408 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5054 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2352,Z5855,Z2352,Z2352⟩,⟨Z3203,Z6721,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4594 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5254,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),Z6098,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R Z7038 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z68 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4827,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2016,(R (R Z5619 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6286,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z285 86),Z3842,(R Z7503 u88 88),(R u86 Z285 86)⟩,⟨Z1129,(R Z4962 u76 76),Z1129,Z1129⟩,⟨Z2181,(R (R Z5791 u38 38) u102 102),Z2181,Z2181⟩,⟨(R u127 Z3045 127),Z6539,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4217 u38 38) u102 102),(R (R Z7690 u94 94) u104 104),(R u65 Z450 65)⟩,⟨Z1383,Z5131,Z1383,Z1383⟩,⟨Z2387,Z5956,Z2387,Z2387⟩,⟨(R u63 Z3237 63),Z6767,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,Z4634,Z693,Z693⟩,⟨Z1629,(R (R Z5283 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6134,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z7085 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,Z7299,(R u65 Z129 65)⟩,⟨Z960,(R (R Z4869 u38 38) u102 102),Z960,Z960⟩,⟨Z2096,Z5659,Z2096,Z2096⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6362 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R Z7523 u88 88),(R u79 Z340 79)⟩,⟨Z1189,(R Z5005 u76 76),Z1189,Z1189⟩,⟨(R Z2240 u108 108),(R (R Z5807 u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u116 Z3099 116),Z6571,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z503,(R (R Z4436 u38 38) u102 102),Z7768,Z503⟩,⟨Z1414,(R (R Z5162 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z6819,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4712,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨(R u116 Z2684 116),(R Z6176 u82 82),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3454,(R Z7124 u94 94),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z7180 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4757,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,(R (R Z5476 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6212 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3733,(R (R Z7346 u94 94) u104 104),(R u100 Z186 100)⟩,⟨(R Z996 u52 52),Z4899,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u44 Z2137 44),(R (R Z5718 u38 38) u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2987 u26 26),Z6410,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z377,(R (R (R Z4086 u38 38) u76 76) u102 102),(R Z7587 u94 94),Z377⟩,⟨(R u90 Z1268 90),(R Z5036 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,Z5833,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6667,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4530,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1471,(R (R Z5213 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z6036 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),(R Z6947 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R (R Z7220 u82 82) u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),Z4783,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1917,Z5507,Z1917,Z1917⟩,⟨Z2806,Z6248,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R (R Z7404 u88 88) u104 104),(R u65 Z239 65)⟩,⟨(R u86 Z1058 86),(R Z4926 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2153,Z5739,Z2153,Z2153⟩,⟨(R u90 Z3007 90),Z6478,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4156 u38 38) u102 102),(R Z7642 u94 94),(R u1 Z420 1)⟩,⟨Z1343,(R (R Z5064 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2360,Z5860,Z2360,Z2360⟩,⟨Z3214,Z6738,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4602 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨Z2541,(R Z6104 u82 82),Z2541,Z2541⟩,⟨Z3352,(R Z7045 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R (R Z7250 u82 82) u104 104),(R u1 Z90 1)⟩,⟨Z917,Z4838,Z917,Z917⟩,⟨(R Z2025 u104 104),(R (R Z5624 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,Z6310,Z2859,Z2859⟩⟩,⟨⟨Z300,Z3849,(R Z7508 u88 88),Z300⟩,⟨Z1150,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1150,Z1150⟩,⟨(R Z2185 u108 108),(R (R Z5795 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3056 127),Z6546,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z460,Z4234,(R Z7696 u94 94),Z460⟩,⟨Z1392,(R (R Z5139 u38 38) u102 102),Z1392,Z1392⟩,⟨(R Z2396 u102 102),(R Z5962 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3242 63),(R Z6779 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z697,Z4660,Z697,Z697⟩,⟨(R (R Z1654 u88 88) u94 94),Z5289,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6147,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3413,(R Z7094 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z146,Z3668,(R Z7310 u88 88),Z146⟩,⟨Z966,(R (R Z4873 u38 38) u102 102),Z966,Z966⟩,⟨Z2110,(R (R Z5672 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u49 Z2927 49),(R Z6372 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R Z7530 u88 88),(R u79 Z346 79)⟩,⟨Z1199,(R Z5010 u76 76),Z1199,Z1199⟩,⟨(R u44 Z2246 44),(R (R Z5811 u38 38) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3110,Z6587,Z3110,Z3110⟩⟩,⟨⟨Z512,Z4454,Z512,Z512⟩,⟨Z1425,Z5170,Z1425,Z1425⟩,⟨(R u44 Z2471 44),Z5996,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨(R u127 Z3263 127),(R (R Z6832 u94 94) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4722,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1736 u36 36),(R (R Z5434 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z6184 u82 82),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3463,(R Z7130 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R (R Z7195 u82 82) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z4766,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1848 100),(R (R Z5480 u38 38) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2753,(R Z6227 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z199 1),Z3739,(R Z7355 u104 104),(R u1 Z199 1)⟩,⟨(R u116 Z1016 116),(R Z4910 u76 76),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2141,(R (R Z5722 u38 38) u102 102),Z2141,Z2141⟩,⟨(R Z2991 u26 26),(R Z6424 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z390,(R Z4098 u76 76),Z7611,Z390⟩,⟨Z1280,(R Z5043 u76 76),Z1280,Z1280⟩,⟨Z2342,Z5841,Z2342,Z2342⟩,⟨Z3192,Z6694,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z622 15),Z4542,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),Z5220,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2529 113),Z6054,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),(R Z6955 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R Z7229 u82 82),(R u1 Z42 1)⟩,⟨(R Z810 u76 76),(R (R Z4804 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1922 u102 102),Z5596,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2824 63),Z6258,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z258,Z3814,(R Z7446 u104 104),Z258⟩,⟨Z1075,(R Z4931 u76 76),Z1075,Z1075⟩,⟨Z2167,Z5747,Z2167,Z2167⟩,⟨(R u90 Z3011 90),(R Z6494 u94 94),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4174,Z7648,(R u1 Z426 1)⟩,⟨Z1363,Z5091,Z1363,Z1363⟩,⟨(R Z2369 u38 38),Z5865,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3224,(R Z6748 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z677,(R (R Z4610 u38 38) u102 102),Z677,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5266,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6115 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z7057 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R (R Z7272 u82 82) u104 104),(R u1 Z104 1)⟩,⟨Z935,Z4851,Z935,Z935⟩,⟨Z2038,Z5647,Z2038,Z2038⟩,⟨(R Z2880 u52 52),Z6336,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z309 15),Z3864,(R (R Z7513 u88 88) u94 94),(R u15 Z309 15)⟩,⟨Z1168,(R Z4989 u76 76),Z1168,Z1168⟩,⟨Z2189,(R (R Z5799 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6555,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4326,(R Z7728 u94 94),(R Z482 u26 26)⟩,⟨Z1400,Z5145,Z1400,Z1400⟩,⟨(R Z2400 u102 102),Z5968,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3250 127),(R Z6796 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,Z4680,Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5296,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6162,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z7108,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z162,Z3689,(R Z7316 u88 88),Z162⟩,⟨Z971,Z4880,Z971,Z971⟩,⟨Z2116,(R (R Z5677 u38 38) u102 102),Z2116,Z2116⟩,⟨(R u113 Z2943 113),(R Z6378 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z356,(R (R Z4014 u38 38) u102 102),(R (R Z7539 u88 88) u104 104),Z356⟩,⟨(R Z1203 u22 22),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u44 Z2254 44),(R (R Z5815 u38 38) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3124,Z6600,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4470,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1435 90),Z5176,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6008,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3267 63),(R Z6841 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4738 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1763 u102 102),Z5447,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2695 116),(R Z6194 u82 82),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3488,Z7144,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,Z7159,(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R Z4745 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),Z5460,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6202 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3701,Z7331,(R Z167 u36 36)⟩,⟨Z978,Z4889,Z978,Z978⟩,⟨Z2128,Z5692,Z2128,Z2128⟩,⟨(R u113 Z2955 113),(R Z6395 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,(R Z4051 u76 76),(R (R Z7551 u88 88) u104 104),Z366⟩,⟨(R Z1256 u26 26),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5821,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3152 127),(R Z6632 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1454,Z5186,Z1454,Z1454⟩,⟨(R u49 Z2510 49),Z6026,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R Z6868 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R (R Z7206 u82 82) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R (R Z4775 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1892 u38 38),Z5492,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6234,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,Z7375,(R u1 Z213 1)⟩,⟨(R Z1045 u22 22),(R Z4917 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2146,Z5730,Z2146,Z2146⟩,⟨(R u90 Z2998 90),Z6456,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4114 u76 76),Z7632,(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1330 90),(R Z5051 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2348,Z5849,Z2348,Z2348⟩,⟨Z3199,Z6712,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z4551,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1504,Z5247,Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z6994 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7236 u82 82),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4809,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1993,Z5606,Z1993,Z1993⟩,⟨(R u127 Z2841 127),Z6272,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3830,(R Z7500 u88 88),(R u86 Z276 86)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z4955 u76 76),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2172,Z5752,Z2172,Z2172⟩,⟨(R u63 Z3031 63),Z6534,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4202,Z7683,(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5118 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2381,Z5891,Z2381,Z2381⟩,⟨(R Z3229 u94 94),(R (R Z6757 u82 82) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z690,(R (R Z4616 u38 38) u102 102),Z690,Z690⟩,⟨Z1606,(R (R Z5280 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6126 u94 94),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3380,(R Z7075 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R Z7292 u82 82),(R u65 Z126 65)⟩,⟨Z950,Z4857,Z950,Z950⟩,⟨(R (R Z2052 u36 36) u38 38),Z5655,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2885 u52 52),(R Z6352 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R (R Z7520 u88 88) u94 94),(R u79 Z331 79)⟩,⟨Z1181,(R Z5001 u76 76),Z1181,Z1181⟩,⟨(R Z2236 u108 108),(R (R Z5804 u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3083 44),Z6566,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z492,Z4426,Z7755,Z492⟩,⟨Z1411,(R (R Z5159 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5982,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6805 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,Z4696,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5303,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6170 u82 82),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3446,(R Z7120 u94 94),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3508,(R Z7176 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R Z4749 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1798 100),(R (R Z5473 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2733 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z179,Z3725,(R Z7336 u104 104),Z179⟩,⟨Z987,Z4893,Z987,Z987⟩,⟨Z2134,Z5706,Z2134,Z2134⟩,⟨Z2965,Z6402,Z2965,Z2965⟩⟩,⟨⟨Z374,(R Z4078 u76 76),(R Z7563 u88 88),Z374⟩,⟨(R u90 Z1264 90),(R Z5032 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2317,Z5827,Z2317,Z2317⟩,⟨(R u127 Z3163 127),Z6658,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,(R (R Z4520 u38 38) u102 102),Z579,Z579⟩,⟨Z1468,Z5192,Z1468,Z1468⟩,⟨(R u49 Z2515 49),Z6032,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3561,(R (R Z7211 u82 82) u88 88),Z35⟩,⟨(R u15 Z768 15),Z4780,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1911,Z5503,Z1911,Z1911⟩,⟨(R u86 Z2794 86),Z6242,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R Z7399 u88 88),(R u65 Z227 65)⟩,⟨(R u86 Z1052 86),(R Z4922 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 Z2150 44),Z5735,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3004 90),(R Z6468 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z411 1),Z4142,(R Z7637 u94 94),(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5056 u76 76),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2354,Z5857,Z2354,Z2354⟩,⟨Z3208,(R Z6731 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4596 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5255,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),Z6100,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R (R Z7039 u82 82) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R (R Z7244 u82 82) u94 94),(R u65 Z70 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4829 u38 38) u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2019,(R (R Z5621 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z6290,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3845,(R Z7504 u88 88),(R u86 Z287 86)⟩,⟨Z1130,(R Z4963 u76 76),Z1130,Z1130⟩,⟨Z2182,(R (R Z5792 u38 38) u102 102),Z2182,Z2182⟩,⟨(R u127 Z3049 127),Z6540,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4218 u38 38) u102 102),(R Z7691 u94 94),(R u65 Z452 65)⟩,⟨Z1388,Z5134,Z1388,Z1388⟩,⟨Z2390,Z5958,Z2390,Z2390⟩,⟨(R u63 Z3238 63),Z6769,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,Z4638,Z694,Z694⟩,⟨Z1630,(R (R Z5284 u38 38) u102 102),Z1630,Z1630⟩,⟨(R u49 Z2610 49),Z6140,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R (R Z7088 u88 88) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R Z7307 u88 88),(R u65 Z130 65)⟩,⟨Z961,(R (R Z4870 u38 38) u102 102),Z961,Z961⟩,⟨Z2104,Z5660,Z2104,Z2104⟩,⟨Z2912,(R Z6363 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R (R Z7524 u88 88) u104 104),(R u79 Z341 79)⟩,⟨Z1190,(R Z5006 u76 76),Z1190,Z1190⟩,⟨Z2241,(R (R Z5808 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3101,Z6572,Z3101,Z3101⟩⟩,⟨⟨(R u90 Z504 90),Z4438,(R Z7829 u104 104),(R u90 Z504 90)⟩,⟨(R u90 Z1421 90),(R (R Z5163 u38 38) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5990,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6822 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4714,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5310,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R (R Z6178 u82 82) u88 88),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3456,(R Z7126 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R (R Z7181 u82 82) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R (R Z4759 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,(R (R Z5477 u38 38) u102 102),Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z6218 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3735,(R Z7349 u94 94),(R Z188 u76 76)⟩,⟨Z1004,Z4901,Z1004,Z1004⟩,⟨(R u44 Z2138 44),(R (R Z5719 u38 38) u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2988 u26 26),Z6412,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z378,(R (R (R Z4087 u38 38) u76 76) u102 102),(R Z7590 u104 104),Z378⟩,⟨(R u90 Z1271 90),(R Z5038 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2327,Z5837,Z2327,Z2327⟩,⟨Z3177,Z6668,Z3177,Z3177⟩⟩,⟨⟨Z586,Z4532,Z586,Z586⟩,⟨Z1490,Z5215,Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6038,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R Z7226 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),Z4800,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1918 u102 102),Z5587,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6250 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3810,(R Z7410 u88 88),Z244⟩,⟨(R u86 Z1059 86),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2154,Z5740,Z2154,Z2154⟩,⟨Z3008,Z6488,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z421 1),Z4168,Z7643,(R u1 Z421 1)⟩,⟨Z1355,Z5070,Z1355,Z1355⟩,⟨Z2361,Z5862,Z2361,Z2361⟩,⟨Z3215,(R Z6741 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z669,(R (R Z4604 u38 38) u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5262,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6106,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,(R (R Z7046 u82 82) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7255 u82 82),(R u1 Z91 1)⟩,⟨Z922,(R (R Z4840 u38 38) u102 102),Z922,Z922⟩,⟨(R Z2027 u104 104),Z5636,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2862,Z6312,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z302 15),Z3854,(R Z7510 u88 88),(R u15 Z302 15)⟩,⟨Z1153,(R Z4984 u76 76),Z1153,Z1153⟩,⟨(R Z2186 u108 108),(R (R Z5796 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3057 127),Z6547,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z470,Z4238,(R Z7708 u94 94),Z470⟩,⟨Z1393,Z5140,Z1393,Z1393⟩,⟨Z2397,(R Z5963 u82 82),Z2397,Z2397⟩,⟨(R u63 Z3247 63),(R Z6786 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,Z4662,Z702,Z702⟩,⟨(R Z1655 u94 94),Z5292,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6148,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3417,(R Z7100 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z147,Z3670,(R Z7311 u88 88),Z147⟩,⟨Z967,(R (R Z4874 u38 38) u102 102),Z967,Z967⟩,⟨Z2112,(R (R Z5673 u38 38) u102 102),Z2112,Z2112⟩,⟨(R u49 Z2930 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,Z3978,(R (R Z7532 u88 88) u104 104),Z349⟩,⟨Z1200,(R Z5011 u76 76),Z1200,Z1200⟩,⟨(R u44 Z2248 44),(R (R Z5812 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u116 Z3112 116),Z6588,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4458,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1429,Z5172,Z1429,Z1429⟩,⟨(R u44 Z2472 44),Z5999,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3264,(R Z6835 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),(R Z4733 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),Z5440,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z6186 u82 82),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3464,Z7131,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R (R Z7202 u82 82) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4767,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5486,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2775 u22 22),(R Z6228 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3741,Z7356,(R u1 Z200 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2142,(R (R Z5723 u38 38) u102 102),Z2142,Z2142⟩,⟨Z2992,Z6428,Z2992,Z2992⟩⟩,⟨⟨(R Z400 u88 88),(R Z4100 u76 76),(R Z7612 u104 104),(R Z400 u88 88)⟩,⟨Z1287,(R Z5044 u76 76),Z1287,Z1287⟩,⟨Z2343,Z5843,Z2343,Z2343⟩,⟨Z3194,Z6696,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),Z4544,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1496 u94 94),Z5236,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),Z6056,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),(R Z6957 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R Z7230 u82 82),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4805,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,(R (R Z5599 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6262,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3823,(R Z7489 u88 88),(R Z268 u22 22)⟩,⟨(R u86 Z1112 86),(R Z4933 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2168,Z5748,Z2168,Z2168⟩,⟨Z3012,(R (R Z6506 u94 94) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),Z4176,Z7650,(R u65 Z434 65)⟩,⟨Z1364,(R (R Z5093 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2375,Z5869,Z2375,Z2375⟩,⟨(R Z3225 u94 94),(R (R Z6750 u82 82) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z682,(R (R Z4612 u38 38) u102 102),Z682,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5267,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6118,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3373,Z7058,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R (R Z7274 u82 82) u104 104),(R u65 Z115 65)⟩,⟨Z940,Z4852,Z940,Z940⟩,⟨Z2039,Z5648,Z2039,Z2039⟩,⟨(R Z2881 u52 52),Z6343,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u15 Z314 15),Z3866,(R (R Z7514 u88 88) u94 94),(R u15 Z314 15)⟩,⟨(R Z1176 u88 88),(R Z4991 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2191 44),(R (R Z5800 u38 38) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3068,Z6556,Z3068,Z3068⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4333 u38 38) u102 102),(R Z7741 u104 104),(R Z483 u26 26)⟩,⟨Z1401,Z5146,Z1401,Z1401⟩,⟨Z2401,(R Z5973 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R Z6798 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z710,Z4682,Z710,Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5297,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6163,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3433,(R Z7111 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3690,(R Z7318 u88 88),(R Z163 u36 36)⟩,⟨Z972,Z4883,Z972,Z972⟩,⟨Z2119,(R (R Z5678 u38 38) u102 102),Z2119,Z2119⟩,⟨(R u113 Z2946 113),(R Z6380 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z357,(R (R Z4016 u38 38) u102 102),(R Z7545 u88 88),Z357⟩,⟨(R Z1204 u22 22),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2255 44),(R (R Z5816 u38 38) u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3127 63),Z6608,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4478 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1438,Z5177,Z1438,Z1438⟩,⟨(R Z2503 u108 108),Z6015,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3268 63),Z6842,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4740 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨Z2700,(R Z6195 u82 82),Z2700,Z2700⟩,⟨Z3489,(R Z7145 u104 104),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36709 ok36709)
