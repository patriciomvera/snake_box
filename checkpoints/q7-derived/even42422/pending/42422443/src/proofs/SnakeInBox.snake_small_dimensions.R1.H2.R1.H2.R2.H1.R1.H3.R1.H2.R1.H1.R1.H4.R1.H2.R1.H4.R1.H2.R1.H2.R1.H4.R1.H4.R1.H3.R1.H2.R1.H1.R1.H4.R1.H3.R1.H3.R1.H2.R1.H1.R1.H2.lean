import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s31605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 8707745998485074772004) (lf 57349)) (node (lf 221199) (lf 8264825971336519286800) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 8855274920576303972398) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837160) (lf 105015306240048) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1188963496839159812) (lf 878287698908119056) (lf 990899676335603760) (lf 1188963496839159812)) (node (lf 1368201) (lf 123154966773776) (lf 1368201) (lf 1368201)) (node (lf 15101255833) (lf 8855419045659984740416) (lf 15101255833) (lf 15101255833)) (node (lf 8389615675) (lf 134153976143946) (lf 8389615675) (lf 8389615675))) (node (node (lf 44531361898505) (lf 107214061027372) (lf 1062977062656868432) (lf 44531361898505)) (node (lf 7717969971) (lf 927825091759816728) (lf 7717969971) (lf 7717969971)) (node (lf 876647) (lf 860278797419986952) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 8707809033486695284744) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 1080971125838446656) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 95663149137964) (lf 532543) (lf 532543)) (node (lf 1908965) (lf 1062972117538930708) (lf 1908965) (lf 1908965)) (node (lf 3309867) (lf 738671708118220820) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3514795) (lf 8707854084876131860516) (lf 1597575)) (node (lf 1564815) (lf 9297861653864642740240) (lf 1564815) (lf 1564815)) (node (lf 1071978770998018190) (lf 1080959575597416494) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 16376389680) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033385995) (lf 927848735286345744) (lf 16375218224) (lf 5033385995)) (node (lf 129205167055019) (lf 8855419019271705673744) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410684874907) (lf 16912449620) (lf 120410684874907) (lf 120410684874907)) (node (lf 1711438235534573676) (lf 134154513014866) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 87970662170764) (lf 13086916652) (lf 87970662170764) (lf 87970662170764)) (node (lf 1499191) (lf 819740897712635932) (lf 1499191) (lf 1499191)) (node (lf 1925283) (lf 134149546172424) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 1098959682334261260) (lf 3187075) (lf 3187075))) (node (node (lf 10805780629) (lf 16107462768) (lf 10805780629) (lf 10805780629)) (node (lf 581699) (lf 864793387331960876) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 909832139095752740) (lf 16040943787) (lf 16040943787)) (node (lf 3506485) (lf 945837291111579668) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 7748524314949199642662) (lf 4630683653)) (node (lf 12953329821) (lf 7084333429808762830864) (lf 12953329821) (lf 12953329821)) (node (lf 102158438002440724053245970) (lf 1080963973643927606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 134152364744754) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887580933094851559428) (lf 107212584615960) (lf 8707908135768241799218) (lf 9887580933094851559428)) (node (lf 11068532859376786292748) (lf 837753097467297816) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 68725987057693) (lf 981897974504915022) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980484317) (lf 630578717843881992) (lf 16980484317) (lf 16980484317))) (node (node (lf 14161240211) (lf 1080971124630487086) (lf 14161240211) (lf 14161240211)) (node (lf 16711688375) (lf 8264925057125391384604) (lf 16711688375) (lf 16711688375)) (node (lf 15906676933) (lf 1004418175020449804) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 765688907835981836) (lf 3408145) (lf 3408145))) (node (node (lf 12550627475) (lf 117660831105108) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 14362001452) (lf 47834057990151) (lf 47834057990151)) (node (lf 138554573168874) (lf 105014500917286) (lf 138554573168874) (lf 138554573168874)) (node (lf 3440961) (lf 1044916484390387732) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 1098976177022189610) (lf 2617319431)) (node (lf 1466531) (lf 102264245534736) (lf 1466531) (lf 1466531)) (node (lf 1531274456545771540) (lf 9298239979323086733370) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 136905775554793) (lf 1004413780866187334) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301723143) (lf 1116982327987077144) (lf 1044943972181082182) (lf 5301723143)) (node (lf 35737416622125) (lf 8855256894083166552088) (lf 35737416622125) (lf 35737416622125)) (node (lf 778327) (lf 8265123247394833252438) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 1098968478158979080) (lf 2056439) (lf 2056439))) (node (node (lf 85772108734610) (lf 927843788759089210) (lf 85772108734610) (lf 85772108734610)) (node (lf 12550824107) (lf 131951865233436) (lf 12550824107) (lf 12550824107)) (node (lf 16577781927) (lf 860285395295158292) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 8707754992490189996044) (lf 3522845) (lf 3522845))) (node (node (lf 10537361549) (lf 1117015865977405536) (lf 10537361549) (lf 10537361549)) (node (lf 1613961) (lf 1008923970718318636) (lf 1613961) (lf 1613961)) (node (lf 8855513644349823500462) (lf 134155385225254) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162443) (lf 8117333094534983532580) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3359067) (lf 1098987171735978020) (lf 548869)) (node (lf 86441664369572614215221262) (lf 702640709660016656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523139655) (lf 8265006131814288850990) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663525096) (lf 122608834625584) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10268778629) (lf 107212047745040) (lf 108857020432432) (lf 10268778629)) (node (lf 1908901) (lf 927820693713305616) (lf 1908901) (lf 1908901)) (node (lf 1843353) (lf 13825114190) (lf 1843353) (lf 1843353)) (node (lf 16980599019) (lf 122609640030288) (lf 16980599019) (lf 16980599019))) (node (node (lf 44533509398541) (lf 107214866432044) (lf 1099005866520936530) (lf 44533509398541)) (node (lf 133603213631667) (lf 1008889885857841176) (lf 133603213631667) (lf 133603213631667)) (node (lf 106994141370981130044981282) (lf 860285394489851912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 1099008060578168840) (lf 8657838145) (lf 8657838145))) (node (node (lf 13745439023113) (lf 13826023502) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 1116988373152940076) (lf 1581247) (lf 1581247)) (node (lf 2040041) (lf 134155385077780) (lf 2040041) (lf 2040041)) (node (lf 3359023) (lf 8707601874500905631764) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3228003) (lf 1099008062457217060) (lf 1335443)) (node (lf 2214830105) (lf 864770297587662864) (lf 2214830105) (lf 2214830105)) (node (lf 62127843434513) (lf 9298239972726016966702) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028069) (lf 1004411580500721714) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476770955) (lf 981891930814890000) (lf 1062970465587003440) (lf 11476770955)) (node (lf 1053944578863022218) (lf 9150666003643397701648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9224371956933029675162) (lf 136353804124246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 1062972122370768988) (lf 16980599029) (lf 16980599029))) (node (node (lf 1812111379) (lf 123151745122339) (lf 1812111379) (lf 1812111379)) (node (lf 11437260579116744491030) (lf 927827290380140572) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1876069) (lf 860277698176778252) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 7231862344203410636812) (lf 3293443) (lf 3293443))) (node (node (lf 10805780617) (lf 16912769148) (lf 10805780617) (lf 10805780617)) (node (lf 1630403) (lf 1080966172666970156) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 945860936114782244) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 134150351093780) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3506545) (lf 134151559315494) (lf 11074084997)) (node (lf 12953329809) (lf 9150368766067990708240) (lf 12953329809) (lf 12953329809)) (node (lf 120410953375891) (lf 9150666024534118629430) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 909834889686761540) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321394720901) (lf 10939990040) (lf 1098989372906750020) (lf 86321394720901)) (node (lf 26941189349415) (lf 83568521216024) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709890977949) (lf 8043744299713359953998) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 6051198663690790535176) (lf 1056879) (lf 1056879))) (node (node (lf 1677893651) (lf 13087719478) (lf 1677893651) (lf 1677893651)) (node (lf 2040001) (lf 819740899725983772) (lf 2040001) (lf 2040001)) (node (lf 15369543845) (lf 1062972117002059788) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 801717702841729036) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 981902379597906006) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504384708614) (lf 16643981356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 1004410480183771174) (lf 7584211023) (lf 7584211023)) (node (lf 3547567) (lf 1098993767732101140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 8707854088174666743850) (lf 13355786375)) (node (lf 125355399856260) (lf 105562780467216) (lf 125355399856260) (lf 125355399856260)) (node (lf 12618104422856248672278) (lf 119859653066816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 1004423676470984774) (lf 2040055) (lf 2040055))) (node (node (lf 11745239183) (lf 837759151358033948) (lf 1098993771087544390) (lf 11745239183)) (node (lf 62126769446959) (lf 105563317338136) (lf 62126769446959) (lf 62126769446959)) (node (lf 1827031) (lf 9150593986731289870426) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 8560054936911655288840) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 981886984287633466) (lf 1237015) (lf 1237015)) (node (lf 16845856939) (lf 981870486714220572) (lf 16845856939) (lf 16845856939)) (node (lf 66528037642343) (lf 1004411578487455764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 1062926485121794060) (lf 3490079) (lf 3490079))) (node (node (lf 10805813389) (lf 1117024662070427760) (lf 10805813389) (lf 10805813389)) (node (lf 1663051) (lf 1117012562409111596) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 882810541734133802) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359055) (lf 891802890870849572) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1044925280483409956) (lf 1106053)) (node (lf 1564833) (lf 7084252365015470014480) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929432590) (lf 11677630510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 6375997488) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268844169) (lf 837759150552727568) (lf 111056043720752) (lf 10268844169)) (node (lf 1400875) (lf 8855364976076177129488) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 131955220676686) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 129757338239056) (lf 16846315707) (lf 16846315707))) (node (node (lf 82208726765350394861289480) (lf 107215269134380) (lf 1099008067020619880) (lf 82208726765350394861289480)) (node (lf 1089973376620322978) (lf 8855419023669752184856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1876163) (lf 1004411577682149384) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 666609713886167052) (lf 17249050817) (lf 17249050817))) (node (node (lf 1261021641035644936) (lf 14362632278) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581121) (lf 12214255660) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 1004396186398179364) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 1098969578475929620) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3211625) (lf 990883183661023270) (lf 872488965)) (node (lf 2214797329) (lf 963849490866208784) (lf 2214797329) (lf 2214797329)) (node (lf 1513271052884099088) (lf 8855301946572114755638) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 136355885498596) (lf 1004418177570586674) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11476885643) (lf 1080953530431176720) (lf 134156257165360) (lf 11476885643)) (node (lf 59926672416811) (lf 6420169582758764707864) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332555817045) (lf 138553095848026) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719069) (lf 134155989409896) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570453523) (lf 131954482479148) (lf 5570453523) (lf 5570453523)) (node (lf 12282388647) (lf 1080949679992438812) (lf 12282388647) (lf 12282388647)) (node (lf 7315693637) (lf 1004396184787566604) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 8560027917512914272268) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 3959660571) (lf 3959660571)) (node (lf 1459221260487139394) (lf 105558753935404) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 110016824881924623630630956) (lf 1044940127917113380) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391803) (lf 1098986071150592020) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 882798990016774186) (lf 13221601413)) (node (lf 1335331) (lf 100065222246416) (lf 1335331) (lf 1335331)) (node (lf 1089988771729391762) (lf 131953878499386) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 1004423676336767044) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771571798154) (lf 107212584943640) (lf 134153572581444) (lf 85771571798154)) (node (lf 131403384971431) (lf 1080947480969183256) (lf 131403384971431) (lf 131403384971431)) (node (lf 123160135155868) (lf 8855446074954330406990) (lf 123160135155868) (lf 123160135155868)) (node (lf 1007711) (lf 8707529810309797806088) (lf 1007711) (lf 1007711))) (node (node (lf 1677893637) (lf 1008906383028650038) (lf 1677893637) (lf 1677893637)) (node (lf 32439015923739) (lf 864776895999770652) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 860277698713649172) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 1044912086343614476) (lf 3424537) (lf 3424537))) (node (node (lf 10477894764999764770828) (lf 1008926174237950042) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486466157489704943750) (lf 1008919572671741996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 1004418176765280294) (lf 16175194343) (lf 16175194343)) (node (lf 3260741) (lf 1099008061383475220) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 882803388063301680) (lf 13355901063)) (node (lf 12282355879) (lf 8043645186436697161744) (lf 12282355879) (lf 12282355879)) (node (lf 14430134423) (lf 138551351017536) (lf 14430134423) (lf 14430134423)) (node (lf 16712114409) (lf 134153707708486) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745222791) (lf 927831143905607708) (lf 1062960569982255178) (lf 11745222791)) (node (lf 62125695672337) (lf 113259898847256) (lf 62125695672337) (lf 62125695672337)) (node (lf 12986944728738600452128) (lf 9298276037806919712880) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1827007) (lf 1044909887320358920) (lf 1827007) (lf 1827007))) (node (node (lf 5838675991) (lf 1135014320964337722) (lf 5838675991) (lf 5838675991)) (node (lf 16980074653) (lf 8855446047466539712540) (lf 16980074653) (lf 16980074653)) (node (lf 1621361844068098148) (lf 122605479264276) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3227941) (lf 8707908114877520871436) (lf 3227941) (lf 3227941))) (node (node (lf 14832345237) (lf 6715299469142098378768) (lf 14832345237) (lf 14832345237)) (node (lf 58829979607051) (lf 1135030259721961516) (lf 58829979607051) (lf 58829979607051)) (node (lf 70926084186161) (lf 1004418177033715754) (lf 70926084186161) (lf 70926084186161)) (node (lf 3178833) (lf 1044925280483147812) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 8560235096289913225252) (lf 1597573)) (node (lf 1564827) (lf 8043483056850111528976) (lf 1564827) (lf 1564827)) (node (lf 131405532684431) (lf 136351119769646) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 129749620351024) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812045835) (lf 878307490117713936) (lf 115454224498736) (lf 1812045835)) (node (lf 90068884532267570048622626) (lf 1116971880478834704) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 104576584825608357357961242) (lf 14630469716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 1004423677276291154) (lf 2072701) (lf 2072701))) (node (node (lf 79724190736521) (lf 113262784528428) (lf 79724190736521) (lf 79724190736521)) (node (lf 3422855189) (lf 9150666008041444212760) (lf 3422855189) (lf 3422855189)) (node (lf 1892547) (lf 1044940126038065160) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 666609716033650700) (lf 17248952513) (lf 17248952513))) (node (node (lf 10268893333) (lf 15033172003) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705503264) (lf 1008906378532012076) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16846266603) (lf 882810541331480612) (lf 16846266603) (lf 16846266603)) (node (lf 3309873) (lf 801722100888240148) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 801731998506172454) (lf 1409392645)) (node (lf 6509830161) (lf 1116971880478507024) (lf 6509830161) (lf 6509830161)) (node (lf 63227757764691) (lf 131953610063926) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147507) (lf 1044957721042681906) (lf 8121147507) (lf 8121147507))) (node (node (lf 1155085) (lf 1116999919636250640) (lf 1098989371698790450) (lf 1155085)) (node (lf 26941055082509) (lf 8855139800492854706200) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133398294557) (lf 136355548954736) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050845) (lf 134156257165407) (lf 17249050845) (lf 17249050845))) (node (node (lf 14161191059) (lf 138551552344108) (lf 14161191059) (lf 14161191059)) (node (lf 16577388711) (lf 6862972507520915324956) (lf 16577388711) (lf 16577388711)) (node (lf 16443580645) (lf 1004410478438940684) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 8707610877302113878028) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 1080977171206242382) (lf 10537361555) (lf 10537361555)) (node (lf 15369543813) (lf 1080969471201902636) (lf 15369543813) (lf 15369543813)) (node (lf 139104396091621) (lf 134153237725220) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522875) (lf 7748542319452104507412) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 1062942977795948586) (lf 7231862348606289805445)) (node (lf 417827) (lf 8264961079325340647440) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 1080966172667183162) (lf 51132995624981) (lf 51132995624981)) (node (lf 206716776947830) (lf 1062972120760156228) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 1140973579) (lf 1008895936929988632) (lf 1098999268511547460) (lf 1140973579)) (node (lf 1071961176664260774) (lf 95667712540696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138553499295900) (lf 1008926169741606996) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105591) (lf 7231862342004387381256) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657363) (lf 1116992774085738550) (lf 86321931657363) (lf 86321931657363)) (node (lf 11584834533905444192282) (lf 10469670940) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16577798375) (lf 860280997248581652) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 8117369110137863028748) (lf 3391773) (lf 3391773))) (node (node (lf 10478164980977407000588) (lf 1135026965952036954) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1908935) (lf 123151745450028) (lf 1908935) (lf 1908935)) (node (lf 16040943791) (lf 1062954526560845862) (lf 16040943791) (lf 16040943791)) (node (lf 3211591) (lf 765702099828031524) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13745036271621) (lf 123156241842243) (lf 134152364376112) (lf 13745036271621)) (node (lf 8486322024707295297670) (lf 113259361976336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 135804116164807) (lf 1080969471202066496) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105593) (lf 1004418179181199434) (lf 2105593) (lf 2105593))) (node (node (lf 1187857) (lf 1008895937198424092) (lf 1099008065007353930) (lf 1187857)) (node (lf 11216124826914795126800) (lf 123155503644696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 17248821469) (lf 127558314950719) (lf 17248821469) (lf 17248821469)) (node (lf 8658067569) (lf 1044909887320621064) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429659287) (lf 963875884313002048) (lf 14429659287) (lf 14429659287)) (node (lf 138551351525532) (lf 837765192095219756) (lf 138551351525532) (lf 138551351525532)) (node (lf 136905372803301) (lf 1004423673115541524) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227943) (lf 738671705970737172) (lf 3227943) (lf 3227943))) (node (node (lf 270359) (lf 7600743184681767469072) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 100067235512366) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184976) (lf 1044957720505810986) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3277139) (lf 1098976176619536420) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 1098986072224333860) (lf 90117)) (node (lf 778267) (lf 8855121781696298680336) (lf 778267) (lf 778267)) (node (lf 1053962173196812426) (lf 9150422825756193669166) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507124990184) (lf 122607492284464) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731907719) (lf 79167790276624) (lf 1044942872669356080) (lf 9731907719)) (node (lf 1908903) (lf 131951059927056) (lf 1908903) (lf 1908903)) (node (lf 2040023) (lf 8855446067257749012544) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 134153975357514) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143082815497) (lf 100066497314860) (lf 134155988697168) (lf 18143082815497)) (node (lf 7718002739) (lf 7896134288639582126104) (lf 7718002739) (lf 7718002739)) (node (lf 942183) (lf 1004393985495842824) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 8560280116893024223240) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429905047) (lf 1116998271643877440) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 963865983540641836) (lf 516155) (lf 516155)) (node (lf 16712081641) (lf 134150351216660) (lf 16712081641) (lf 16712081641)) (node (lf 3375405) (lf 7748371182666264117268) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3539297) (lf 1098999266364063780) (lf 1204363)) (node (lf 1826959) (lf 783705503087034384) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 8855401021365870575662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 882810542271004722) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 107212048072720) (lf 990907372917112880) (lf 5033517067)) (node (lf 837765199679471754) (lf 8855446040869469945872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 138003407855771) (lf 119861129461846) (lf 138003407855771) (lf 138003407855771)) (node (lf 1711438235534573660) (lf 134154512228434) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 87970662170760) (lf 117658683621420) (lf 87970662170760) (lf 87970662170760)) (node (lf 30239992635415) (lf 837755296490553372) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990851) (lf 134155384979464) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 6125057699778824273932) (lf 3219847) (lf 3219847))) (node (node (lf 10268876937) (lf 16107724912) (lf 10268876937) (lf 10268876937)) (node (lf 614467) (lf 12482723884) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 1004413778584485924) (lf 16846250187) (lf 16846250187)) (node (lf 3522869) (lf 990873288056373268) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 8117459196424061763622) (lf 4630814725)) (node (lf 15100813469) (lf 95667175669776) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020455122562727954) (lf 8855401025763917086774) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 134155385323570) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887652990688889487364) (lf 819744752580083736) (lf 1099005864373452850) (lf 9887652990688889487364)) (node (lf 11068532857727317475340) (lf 864774695634173976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 68725718556701) (lf 1008919572671791182) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 8559919828922833928200) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161436819) (lf 837769597188259894) (lf 14161436819) (lf 14161436819)) (node (lf 1499289) (lf 8855220867485170778140) (lf 1499289) (lf 1499289)) (node (lf 15906676901) (lf 1004423672578670604) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 8560054939110678544396) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 119859854393428) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 14630469676) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554371817700) (lf 122606686961702) (lf 138554371817700) (lf 138554371817700)) (node (lf 3473729) (lf 1062930883168305172) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 1044928579018293290) (lf 4764803079)) (node (lf 1351717) (lf 8264979093723850162192) (lf 1351717) (lf 1351717)) (node (lf 1761367) (lf 113262583201856) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 108864469598278) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301985295) (lf 1134996726496591896) (lf 1062958370958999622) (lf 5301985295)) (node (lf 26941189365777) (lf 102264782405656) (lf 26941189365777) (lf 26941189365777)) (node (lf 778319) (lf 9150566962934502342742) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 747672308155727880) (lf 2056431) (lf 2056431))) (node (node (lf 83572884127876) (lf 927848738104918074) (lf 83572884127876) (lf 83572884127876)) (node (lf 12550824091) (lf 136349911810076) (lf 12550824091) (lf 12550824091)) (node (lf 15503777959) (lf 882810540257738772) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 8560199054298754662412) (lf 3359007) (lf 3359007))) (node (node (lf 14832345243) (lf 1135030262339436640) (lf 14832345243) (lf 14832345243)) (node (lf 15637979273) (lf 1080981565829988396) (lf 15637979273) (lf 15637979273)) (node (lf 1974385) (lf 105014769352746) (lf 1974385) (lf 1974385)) (node (lf 3195211) (lf 8707628904894762926116) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 90119) (lf 3391835) (lf 8117477209723059650596) (lf 90119)) (node (lf 1319067) (lf 6420169578360718196752) (lf 1319067) (lf 1319067)) (node (lf 61028331806795) (lf 8855301942174068244526) (lf 61028331806795) (lf 61028331806795)) (node (lf 1990771) (lf 111063492804656) (lf 1990771) (lf 1990771))) (node (node (lf 10268778629) (lf 878297594512916496) (lf 990900775847247920) (lf 10268778629)) (node (lf 15637717129) (lf 7896134284241535614992) (lf 15637717129) (lf 15637717129)) (node (lf 2039961) (lf 117661569302606) (lf 2039961) (lf 2039961)) (node (lf 16980599003) (lf 122610311200848) (lf 16980599003) (lf 16980599003))) (node (node (lf 26940249612297) (lf 105557411594275) (lf 1099008065544224850) (lf 26940249612297)) (node (lf 133602945163411) (lf 1080947480969510936) (lf 133602945163411) (lf 133602945163411)) (node (lf 1892581) (lf 882810539452432392) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 6051198665889813790732) (lf 17249050873) (lf 17249050873))) (node (node (lf 18143619751945) (lf 688163) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564859) (lf 1135002771930857516) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 860278799299035172) (lf 1925227) (lf 1925227)) (node (lf 3408175) (lf 1098968478964285460) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3309923) (lf 882796790993518630) (lf 1597587)) (node (lf 2214830097) (lf 9664036880) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192721) (lf 102266795671606) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135043461982863588) (lf 909832140035276850) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624254603) (lf 1008895936393117712) (lf 134155183292464) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 9298239956233342550032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029609626) (lf 138552827412566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 134155385667676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3422724115) (lf 123156241842220) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578662) (lf 85767544471580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7315726437) (lf 1004392886252634124) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 738667310071709708) (lf 3326211) (lf 3326211))) (node (node (lf 1319065) (lf 16913031292) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 1116994970222805036) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1004418176631062564) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 8560090972305744085012) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 1098993768940060710) (lf 13221568645)) (node (lf 15100813457) (lf 9297942718657935556624) (lf 15100813457) (lf 15100813457)) (node (lf 133605092909203) (lf 9298239977124063477814) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 1004413780731969604) (lf 16577880247) (lf 16577880247))) (node (node (lf 702640716170477700) (lf 13087473688) (lf 945863679390908484) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 963853888912719896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 139103053766813) (lf 8265105228598277226574) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 666607514862911496) (lf 1056863) (lf 1056863))) (node (node (lf 5704425491) (lf 927841589735833654) (lf 5704425491) (lf 5704425491)) (node (lf 2039961) (lf 8855256896282189807644) (lf 2039961) (lf 2039961)) (node (lf 9003074085041038983332) (lf 134153237528588) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326229) (lf 882782497342357516) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 1008923975214694486) (lf 1286173) (lf 1286173)) (node (lf 14430101703) (lf 16912449580) (lf 14430101703) (lf 14430101703)) (node (lf 7584210991) (lf 1004411579695415334) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 1098999265290321940) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 8707908131370195288106) (lf 11208351879)) (node (lf 1368103) (lf 7600923328666862616592) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248573974) (lf 123158187999296) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283625) (lf 1044957722384859206) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892722831) (lf 878304192388087836) (lf 1098999268645765190) (lf 13892722831)) (node (lf 62125695688721) (lf 864774696976515096) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827023) (lf 9150666047623862812768) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 8707628889501600137224) (lf 2023615) (lf 2023615))) (node (node (lf 1677910035) (lf 1008908582051905594) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 1008892084881096732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1621357445551800420) (lf 909832138022010900) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522847) (lf 134149814485004) (lf 3522847) (lf 3522847))) (node (node (lf 14832378013) (lf 5756068777307456864272) (lf 14832378013) (lf 14832378013)) (node (lf 58829979639883) (lf 1135026961187029036) (lf 58829979639883) (lf 58829979639883)) (node (lf 70926084186217) (lf 1004410480452206634) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440975) (lf 909817289648767012) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 1062939679261327396) (lf 1138821)) (node (lf 1826977) (lf 85771570872336) (lf 1826977) (lf 1826977)) (node (lf 131405532717255) (lf 119858445107246) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 122609640030256) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187977) (lf 864770297587589136) (lf 990902974870536240) (lf 1187977)) (node (lf 32438747504683) (lf 9150512881256066826256) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626206978123) (lf 136353267253326) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 16375218239) (lf 16846250203) (lf 16846250203))) (node (node (lf 82209907356971112272592904) (lf 1335340) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1089971177395601554) (lf 8855446045267516456984) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1876131) (lf 105012487913480) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 7231790286609372577804) (lf 17249018097) (lf 17249018097))) (node (node (lf 1261025489527685128) (lf 14362894422) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1441187619047604256) (lf 927841584031383596) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8255266891) (lf 105014366699556) (lf 8255266891) (lf 8255266891)) (node (lf 3178801) (lf 765693303735009300) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1044926379994775590) (lf 1409359877)) (node (lf 4362346521) (lf 981863889644126224) (lf 4362346521) (lf 4362346521)) (node (lf 1513271053890756624) (lf 12214501430) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 138554908754148) (lf 990896933328093234) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13624369291) (lf 1080943082922860560) (lf 1098986073163857970) (lf 13624369291)) (node (lf 24741897609229) (lf 7084252369413516525592) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725987057755) (lf 131956428636256) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050869) (lf 134155988697183) (lf 17249050869) (lf 17249050869))) (node (node (lf 10134659219) (lf 136350381572140) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 1116978477548273692) (lf 12282388631) (lf 12282388631)) (node (lf 7315693605) (lf 105012756086796) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 8707601870102859120652) (lf 3227913) (lf 3227913))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259480481796) (lf 963875879145439276) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429734148749317144620) (lf 1044957720103157796) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440955) (lf 7748524305053594992660) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 891806189405732906) (lf 11074183301)) (node (lf 303139) (lf 7600878292670588829712) (lf 303139) (lf 303139)) (node (lf 1089990970752647314) (lf 136351925076026) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 1044942878508122180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85771370446980) (lf 963859940656201752) (lf 8117513256112264724548) (lf 85771370446980)) (node (lf 131403384971407) (lf 1116976278525018136) (lf 131403384971407) (lf 131403384971407)) (node (lf 1135030266232520860) (lf 9150593980134220103758) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 1098959682065825800) (lf 974943) (lf 974943))) (node (node (lf 5704458261) (lf 1008913531129298998) (lf 5704458261) (lf 5704458261)) (node (lf 67623924949035) (lf 8265006121918684200988) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 1004392886789505044) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 1062926485121531916) (lf 3490073) (lf 3490073))) (node (node (lf 85837127537679366701088780) (lf 1008926176385433690) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630405) (lf 1080977167783411756) (lf 1630405) (lf 1630405)) (node (lf 16175194319) (lf 1004423674323501094) (lf 16175194319) (lf 16175194319)) (node (lf 3293509) (lf 747687701318516772) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 97861903990832) (lf 13356032135)) (node (lf 11745419399) (lf 8265006115321614434320) (lf 11745419399) (lf 11745419399)) (node (lf 16577650887) (lf 927847081992372288) (lf 16577650887) (lf 16577650887)) (node (lf 16712114409) (lf 134153706922054) (lf 16712114409) (lf 16712114409))) (node (node (lf 13892706439) (lf 107212853379100) (lf 134153975234634) (lf 13892706439)) (node (lf 62126769446929) (lf 10201235480) (lf 62126769446929) (lf 62126769446929)) (node (lf 12987084341976450695200) (lf 105014367084580) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 1062924286098276360) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 12886237248) (lf 5838921751) (lf 5838921751)) (node (lf 16980123805) (lf 9150666010240467468316) (lf 16980123805) (lf 16980123805)) (node (lf 16175145191) (lf 945860935041040404) (lf 16175145191) (lf 16175145191)) (node (lf 3309861) (lf 1099005861823315980) (lf 3309861) (lf 3309861))) (node (node (lf 14832345229) (lf 6862873421732043227152) (lf 14832345229) (lf 14832345229)) (node (lf 12175256455500754599946) (lf 1117024657037197356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722499121) (lf 990896932791222314) (lf 62129722499121) (lf 62129722499121)) (node (lf 3211601) (lf 1062939679261065252) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 8707809048879858073636) (lf 1138823)) (node (lf 1826971) (lf 8264843985735028801552) (lf 1826971) (lf 1826971)) (node (lf 1071978770998051014) (lf 138550143057966) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 129755190755376) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 10939924496) (lf 120952453726256) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 1134986279256752144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003542139083) (lf 15033172052) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019293) (lf 1044957723190165586) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 720655664502898824) (lf 5637505059) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 169328146415636) (lf 9298239960631389061144) (lf 169328146415636) (lf 169328146415636)) (node (lf 1892515) (lf 1044957718224109576) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 8117234002149041668108) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893321) (lf 15033720928) (lf 10268893321) (lf 10268893321)) (node (lf 1581217) (lf 1080963973643681836) (lf 1581217) (lf 1581217)) (node (lf 15906726091) (lf 1004410480049553444) (lf 15906726091) (lf 15906726091)) (node (lf 3375413) (lf 882786895388868628) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 1098976176753754150) (lf 2483134469)) (node (lf 6510092321) (lf 1134986279256424464) (lf 6510092321) (lf 6510092321)) (node (lf 63228026216531) (lf 136351656640566) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 1062954527366152242) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740152582155) (lf 1134996725959720976) (lf 1044932977064804402) (lf 24740152582155)) (node (lf 59926672416805) (lf 9150287705672744402968) (lf 59926672416805) (lf 59926672416805)) (node (lf 68725718605853) (lf 138554572243056) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 134156258107500) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7084333436405832597532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241477) (lf 891817738975625228) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 1098969577939058700) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 1080977173353726030) (lf 10537361547) (lf 10537361547)) (node (lf 125357547602052) (lf 1116998268757737516) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399416036) (lf 134151425220644) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3350935) (lf 1098989369685524500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3187075) (lf 134151827488810) (lf 1105927)) (node (lf 1351843) (lf 8855256889685120040976) (lf 1351843) (lf 1351843)) (node (lf 46734814781461) (lf 8855446063959214129210) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161192) (lf 134153573490756) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3154255887) (lf 1008913529116033048) (lf 8707908145663846449220) (lf 3154255887)) (node (lf 1071961176664260750) (lf 8855220865286147522584) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1826911) (lf 1080983764853276756) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 7748371176069194350600) (lf 2105583) (lf 2105583))) (node (node (lf 86321931657349) (lf 864793393975787578) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957909034) (lf 117658213859356) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040911047) (lf 1004396185324437524) (lf 16040911047) (lf 16040911047)) (node (lf 3440925) (lf 8707664920497642422284) (lf 3440925) (lf 3440925))) (node (node (lf 10478164982626875768844) (lf 1080987066810892384) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630345) (lf 131948912214060) (lf 1630345) (lf 1630345)) (node (lf 16040911055) (lf 1062972118746890278) (lf 16040911055) (lf 16040911055)) (node (lf 3227975) (lf 7305676355290286866468) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 734170311808974864) (lf 891820483057057840) (lf 9739988966106397196292)) (node (lf 1368229) (lf 9664364560) (lf 1368229) (lf 1368229)) (node (lf 9076798001593970114710) (lf 8043744292016778559552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040041) (lf 1004423676739420234) (lf 2040041) (lf 2040041))) (node (node (lf 9346855575561) (lf 1008913529384468508) (lf 990907372917112912) (lf 9346855575561)) (node (lf 11216124835161333661712) (lf 131951596797976) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101304993) (lf 129757338239039) (lf 15101304993) (lf 15101304993)) (node (lf 8658067553) (lf 1062924286098538504) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 981890282822516800) (lf 12282159251) (lf 12282159251)) (node (lf 16912957596) (lf 864786790262095916) (lf 16912957596) (lf 16912957596)) (node (lf 16175145189) (lf 1044940126843371540) (lf 16175145189) (lf 16175145189)) (node (lf 3309863) (lf 7231862348601457147924) (lf 3309863) (lf 3309863))) (node (node (lf 270351) (lf 684626313834856464) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 8855256906177794457646) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991998988336) (lf 1062972119015325738) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3391829) (lf 7748515306650433257508) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 8117459195324550135844) (lf 155653)) (node (lf 188431) (lf 9150269686876188377104) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 105564793733166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 107764957872176) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268778631) (lf 89619861700624) (lf 1062957271447273520) (lf 10268778631)) (node (lf 15637733513) (lf 136349106503696) (lf 15637733513) (lf 15637733513)) (node (lf 1761433) (lf 9150666030031676768320) (lf 1761433) (lf 1761433)) (node (lf 114248065300118170422165562) (lf 134155385520202) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 26939175837705) (lf 107214597963820) (lf 134156257165392) (lf 26939175837705)) (node (lf 63225878470707) (lf 8265069170114444247064) (lf 63225878470707) (lf 63225878470707)) (node (lf 843811) (lf 860280996443275272) (lf 843811) (lf 843811)) (node (lf 8657969249) (lf 8707854069482969071624) (lf 8657969249) (lf 8657969249))) (node (node (lf 7896026202252887867526) (lf 1135012670153392192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 1008901980485435436) (lf 516151) (lf 516151)) (node (lf 16712081641) (lf 134153237594132) (lf 16712081641) (lf 16712081641)) (node (lf 3440941) (lf 8117306064141126238228) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3162467) (lf 8707908128071660404772) (lf 1335435)) (node (lf 8191210140627507527822) (lf 819734300642869264) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192783) (lf 8855446057362144362542) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 1004410480989077554) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 963877532305375248) (lf 1062964968028782640) (lf 9597722763)) (node (lf 1053944579064422562) (lf 9150593946049359642640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956933029675210) (lf 123159664394326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553884) (lf 134155385585746) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 87970662154376) (lf 117660831105068) (lf 87970662154376) (lf 87970662154376)) (node (lf 65424633258023) (lf 864776894657429532) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990819) (lf 860268902083624972) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 6272631652368769122316) (lf 3227907) (lf 3227907))) (node (node (lf 10268876937) (lf 16644333688) (lf 10268876937) (lf 10268876937)) (node (lf 680003) (lf 102260219002924) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 105014366961700) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 1044916484390125588) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 1044926379995037734) (lf 9463472261)) (node (lf 10805780625) (lf 8264925050528321617936) (lf 10805780625) (lf 10805780625)) (node (lf 102158438020456222074355730) (lf 8855446061760190873654) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 891820491177246788) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887652997285959254020) (lf 837759151089598488) (lf 1099008063396741170) (lf 9887652997285959254020)) (node (lf 11068532859376786243596) (lf 10200907800) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12839492374438441811996) (lf 1080977167783460942) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056891) (lf 8707493781512778776584) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039991) (lf 9150368772665060474908) (lf 2039991) (lf 2039991)) (node (lf 16443547845) (lf 1044940126306500620) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 8707628891700623392780) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 123158389325908) (lf 12550627467) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 15033172012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554573168868) (lf 860285396503117862) (lf 138554573168868) (lf 138554573168868)) (node (lf 3506497) (lf 134150351355924) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 1062942977796210730) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 8855274904083629555728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 65426781003847) (lf 12885590080) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 945864786217418822) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956875) (lf 89620667007004) (lf 134153706799174) (lf 9731956875)) (node (lf 62125695688749) (lf 8264979098121896673304) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843423) (lf 9150593984532266614870) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 8707610875103090622472) (lf 2056415) (lf 2056415))) (node (node (lf 85771907383428) (lf 102265520816186) (lf 85771907383428) (lf 85771907383428)) (node (lf 16845856947) (lf 138548935098396) (lf 16845856947) (lf 16845856947)) (node (lf 9076870068535266164902) (lf 1004410478975811604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 1098989369148653580) (lf 3408159) (lf 3408159))) (node (node (lf 10805813397) (lf 1135030264486920288) (lf 10805813397) (lf 10805813397)) (node (lf 1908873) (lf 1117010363385823276) (lf 1908873) (lf 1908873)) (node (lf 62129856946281) (lf 122606955397162) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244363) (lf 1098971778572959780) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 8707773020082839044132) (lf 155655)) (node (lf 1319063) (lf 6715317483540607893520) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 9150449847353957941294) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896947) (lf 122609103093808) (lf 7986896947) (lf 7986896947))) (node (node (lf 1122437) (lf 819744752043212816) (lf 1062958370958917680) (lf 1122437)) (node (lf 1908873) (lf 8043708236831480463376) (lf 1908873) (lf 1908873)) (node (lf 136354475983000) (lf 119860592590926) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980598971) (lf 127556167467088) (lf 16980598971) (lf 16980598971))) (node (node (lf 44532435656713) (lf 105564055535660) (lf 1099005867192025180) (lf 44532435656713)) (node (lf 133603213598867) (lf 8855401009271242670104) (lf 133603213598867) (lf 133603213598867)) (node (lf 1925349) (lf 1004410478170505224) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 6124985642184786214924) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330320810210796666888) (lf 1335380) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564855) (lf 837769590141796396) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 1004393987374891044) (lf 8255283307) (lf 8255283307)) (node (lf 3440943) (lf 747678905225494548) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 891803990382477350) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 927820693310373904) (lf 4362346525) (lf 4362346525)) (node (lf 1513271053890756686) (lf 8855274924974350483510) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135043461982863588) (lf 1004413779524010034) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476787339) (lf 1008913528579162128) (lf 1062977062656868400) (lf 11476787339)) (node (lf 26941055131685) (lf 9298275985030361579536) (lf 26941055131685) (lf 26941055131685)) (node (lf 9224371956382669815962) (lf 123159932829786) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599021) (lf 1062977068226936936) (lf 16980599021) (lf 16980599021))) (node (node (lf 5570207763) (lf 123151745310764) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 963856087935975452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7047258181) (lf 860278797688422412) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 7748371178268217606156) (lf 3350935) (lf 3350935))) (node (node (lf 1253513) (lf 113255335444515) (lf 1253513) (lf 1253513)) (node (lf 1728707) (lf 12885426220) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 990896932388569124) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 1098976175545794580) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 1099005863568146470) (lf 10000375941)) (node (lf 15101075617) (lf 6863008529720864587792) (lf 15101075617) (lf 15101075617)) (node (lf 1089990970954113218) (lf 12482936890) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 107764957970500) (lf 16577781975) (lf 16577781975))) (node (node (lf 702640716170477700) (lf 927831143637172248) (lf 1044942872669454404) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 981868287690637336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 139103322218653) (lf 9298122896727891165262) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 7231790284410349322248) (lf 1007735) (lf 1007735))) (node (node (lf 1946361877) (lf 927848737836482614) (lf 1946361877) (lf 1946361877)) (node (lf 136352328237208) (lf 102265050841116) (lf 136352328237208) (lf 136352328237208)) (node (lf 1892455) (lf 134149814607884) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 76971183046668) (lf 3375385) (lf 3375385))) (node (node (lf 51129505521677) (lf 1008923977362178134) (lf 51129505521677) (lf 51129505521677)) (node (lf 13893165191) (lf 113255335444524) (lf 13893165191) (lf 13893165191)) (node (lf 7449731119) (lf 1004413778718703654) (lf 7449731119) (lf 7449731119)) (node (lf 3195205) (lf 8707908119275567382548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 1099005863836581930) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 864770298930003984) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430134471) (lf 131954281152576) (lf 14430134471) (lf 14430134471)) (node (lf 17249018101) (lf 1062958376529264710) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745222795) (lf 10940022812) (lf 1099008064738918470) (lf 11745222795)) (node (lf 35737416605713) (lf 8265006119719660945432) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 882780298319101960) (lf 1958111) (lf 1958111))) (node (node (lf 1677910023) (lf 1008913531397734458) (lf 1677910023) (lf 1677910023)) (node (lf 12953542813) (lf 1080949679992766492) (lf 12953542813) (lf 12953542813)) (node (lf 1621361843598311524) (lf 1004413777510744084) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178789) (lf 1098993767195230220) (lf 3178789) (lf 3178789))) (node (node (lf 10537312397) (lf 684626311150501904) (lf 10537312397) (lf 10537312397)) (node (lf 50033081278475) (lf 1080987063388209196) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129722695761) (lf 1004411579963850794) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457359) (lf 90165322580004) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 134151425097764) (lf 1204357)) (node (lf 1269911) (lf 7600761199080276983824) (lf 1269911) (lf 1269911)) (node (lf 113813078204559) (lf 123156980039726) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 122610311200816) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253513) (lf 864780748316999696) (lf 1062960569982206000) (lf 1253513)) (node (lf 25841543503883) (lf 1008885487811330064) (lf 25841543503883) (lf 25841543503883)) (node (lf 51133398212635) (lf 138552290541646) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 16376389712) (lf 16846250171) (lf 16846250171))) (node (node (lf 82209907429036952849072140) (lf 1597484) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376418857106) (lf 9150593950447406153752) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925351) (lf 1004418174752014344) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 7305577262904345001996) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261025489527668744) (lf 14631067738) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1441222253865320480) (lf 100061195714604) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7181262891) (lf 860285396368900132) (lf 7181262891) (lf 7181262891)) (node (lf 3211569) (lf 8707628896098669903892) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 1062940778772693030) (lf 2483101701)) (node (lf 6509830169) (lf 1008885487811002384) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 117659958689846) (lf 1728595) (lf 1728595)) (node (lf 138555110105316) (lf 1004423675128807474) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13624500363) (lf 1080971122617221136) (lf 8707755013380910923826) (lf 13624500363)) (node (lf 59926403964965) (lf 85772107743256) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332555816989) (lf 136354475212896) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 134155989672040) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10403094675) (lf 136352529055788) (lf 10403094675) (lf 10403094675)) (node (lf 16577388723) (lf 1134992876326191132) (lf 16577388723) (lf 16577388723)) (node (lf 6778560549) (lf 860285394758287372) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 1098968478427414540) (lf 3293449) (lf 3293449))) (node (node (lf 6107389979) (lf 1008919577168183374) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 981890277923356716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 1062954526426628132) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473723) (lf 8707754996888236507156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 93463857463338) (lf 13221666949)) (node (lf 319523) (lf 819734302656217104) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 138550948364346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 1044957722250641476) (lf 2039929) (lf 2039929))) (node (node (lf 85771571798148) (lf 963877532842246168) (lf 1098993770953326660) (lf 85771571798148)) (node (lf 131403384938639) (lf 1134990677302935576) (lf 131403384938639) (lf 131403384938639)) (node (lf 1135030266232520860) (lf 9150666037728258162766) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 6272631650169745866760) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5704491029) (lf 1080963977066709046) (lf 5704491029) (lf 5704491029)) (node (lf 67623924949019) (lf 8855301932278463594524) (lf 67623924949019) (lf 67623924949019)) (node (lf 6912794663) (lf 860278798225293332) (lf 6912794663) (lf 6912794663)) (node (lf 3244315) (lf 134149814222860) (lf 3244315) (lf 3244315))) (node (node (lf 10478164982626875818004) (lf 1080983770423492698) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15637995717) (lf 1117005965339246636) (lf 15637995717) (lf 15637995717)) (node (lf 16175194287) (lf 1044940128051331110) (lf 16175194287) (lf 16175194287)) (node (lf 3342661) (lf 747687703466000420) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1044932977064558640) (lf 1122313)) (node (lf 15503581351) (lf 8855301925681393827856) (lf 15503581351) (lf 15503581351)) (node (lf 14430036119) (lf 8855365002464456196160) (lf 14430036119) (lf 14430036119)) (node (lf 2040053) (lf 134155385487430) (lf 2040053) (lf 2040053))) (node (node (lf 13892968591) (lf 981874339434151964) (lf 1098993771355979850) (lf 13892968591)) (node (lf 11215908654132681342992) (lf 117657945423896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 106390194929471084095471648) (lf 122606687084582) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105473) (lf 134149545787400) (lf 2105473) (lf 2105473))) (node (node (lf 10268893331) (lf 13087801408) (lf 10268893331) (lf 10268893331)) (node (lf 12886425756) (lf 9298239962830412316700) (lf 12886425756) (lf 12886425756)) (node (lf 16712016103) (lf 1004418175557320724) (lf 16712016103) (lf 16712016103)) (node (lf 3326245) (lf 1099008060846604300) (lf 3326245) (lf 3326245))) (node (node (lf 8117288054694580748428) (lf 7084234350616960499728) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328513094792527882) (lf 1135039055815114796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084153425) (lf 1004423674591936554) (lf 70926084153425) (lf 70926084153425)) (node (lf 3244369) (lf 134151424835620) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1098993768805842980) (lf 1204359)) (node (lf 1237135) (lf 8855139796094808195088) (lf 1237135) (lf 1237135)) (node (lf 999912930287337614) (lf 9150512897748741242926) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 16376127536) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 13087408144) (lf 127550328799280) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 8855401004873196158992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003542139035) (lf 16107044948) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889492573) (lf 1062972121699680338) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 720655664502898824) (lf 10939433004) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 20669939732) (lf 9298275989428408090648) (lf 20669939732) (lf 20669939732)) (node (lf 1990891) (lf 1062954524547579912) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 8559955859918876213260) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10268893321) (lf 15033172035) (lf 10268893321) (lf 10268893321)) (node (lf 2105537) (lf 1116992771199516716) (lf 2105537) (lf 2105537)) (node (lf 15906726059) (lf 891817740586237988) (lf 15906726059) (lf 15906726059)) (node (lf 3391797) (lf 909808493555744788) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 1098986072358551590) (lf 4630618117)) (node (lf 10805813401) (lf 6715398548333900709904) (lf 10805813401) (lf 10805813401)) (node (lf 50033618214931) (lf 138550679928886) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 1062972119552196658) (lf 8121147447) (lf 8121147447))) (node (node (lf 24740957921293) (lf 878287699444989976) (lf 134152364621874) (lf 24740957921293)) (node (lf 59926672416781) (lf 783709901133545496) (lf 59926672416781) (lf 59926672416781)) (node (lf 68725987057749) (lf 138555109113976) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549869) (lf 5460866824533992112136) (lf 16980549869) (lf 16980549869))) (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (node (lf 1581239) (lf 95667980976156) (lf 1581239) (lf 1581239)) (node (lf 15638241445) (lf 1004411577950584844) (lf 15638241445) (lf 15638241445)) (node (lf 3326221) (lf 765688905688498188) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 1117005968225271886) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 13825065004) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 134155385208868) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375425) (lf 945837291111841812) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 801734197529428010) (lf 1006706695)) (node (lf 1368227) (lf 9150404794865009737744) (lf 1368227) (lf 1368227)) (node (lf 51132995510293) (lf 9150593969139103825978) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756623464) (lf 134153572704324) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5301739535) (lf 1080953530968047640) (lf 1099005865581412420) (lf 5301739535)) (node (lf 1071961176664227982) (lf 100065759117336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794719) (lf 1080987063388209236) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 8117306057544056471560) (lf 2105567) (lf 2105567))) (node (node (lf 702645114753925252) (lf 12483584058) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104751532957909018) (lf 119857237147676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040911015) (lf 105013292957716) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 1098976175008923660) (lf 3473693) (lf 3473693))) (node (node (lf 10537361557) (lf 1080987068958376032) (lf 10537361557) (lf 10537361557)) (node (lf 15637995657) (lf 136347495596076) (lf 15637995657) (lf 15637995657)) (node (lf 16040911023) (lf 134153237741606) (lf 16040911023) (lf 16040911023)) (node (lf 3293511) (lf 7453250307880231714852) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188959098322862084) (lf 878285499884830736) (lf 107757508788272) (lf 1188959098322862084)) (node (lf 11208532105) (lf 117657408552976) (lf 11208532105) (lf 11208532105)) (node (lf 1843415) (lf 8855401031261475225664) (lf 1843415) (lf 1843415)) (node (lf 2056315) (lf 1044957722653294666) (lf 2056315) (lf 2056315))) (node (node (lf 26939175854093) (lf 1134996726765027356) (lf 134154512121936) (lf 26939175854093)) (node (lf 1466419) (lf 136349643374616) (lf 1466419) (lf 1466419)) (node (lf 1153045214564941984) (lf 860264503768612872) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 134149546049544) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 1008911880586788928) (lf 14429642899) (lf 14429642899)) (node (lf 16913006748) (lf 11677319212) (lf 16913006748) (lf 16913006748)) (node (lf 16175145189) (lf 1044957719029415956) (lf 16175145189) (lf 16175145189)) (node (lf 3326247) (lf 7305649324896429572116) (lf 3326247) (lf 3326247))) (node (node (lf 778273) (lf 7895891089861657165840) (lf 778273) (lf 778273)) (node (lf 1053962173398212802) (lf 9150404811357684154414) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279995991730552880) (lf 134153237774378) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490133) (lf 8117450188125295378468) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 8707755005684329529380) (lf 286725)) (node (lf 778263) (lf 9297843639466133225488) (lf 778263) (lf 778263)) (node (lf 1695823) (lf 7896071250339426730030) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 122608700391472) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1122439) (lf 79169333854224) (lf 134153572483120) (lf 1122439)) (node (lf 1351817) (lf 138548129792016) (lf 1351817) (lf 1351817)) (node (lf 2040033) (lf 9298239982621621616704) (lf 2040033) (lf 2040033)) (node (lf 16980599027) (lf 115461539381328) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 102265520603180) (lf 1098999269451071570) (lf 44531361882121)) (node (lf 102816619585683) (lf 8855364980474223640600) (lf 102816619585683) (lf 102816619585683)) (node (lf 942187) (lf 105012487651336) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 8707908112678497615880) (lf 8657969217) (lf 8657969217))) (node (node (lf 1253401) (lf 13825761358) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 1080959575597105196) (lf 516143) (lf 516143)) (node (lf 1974505) (lf 134150351478804) (lf 1974505) (lf 1974505)) (node (lf 3457325) (lf 8560027921910960783380) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3195235) (lf 1099005863433928740) (lf 1597579)) (node (lf 1318945) (lf 837748699420786704) (lf 1318945) (lf 1318945)) (node (lf 53331750412305) (lf 9150666020136072118318) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104933028083) (lf 891817741525762098) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403029131) (lf 981874338628845584) (lf 134154512121904) (lf 10403029131)) (node (lf 1053937981793255562) (lf 9298167898639304491024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8191345281055680184474) (lf 131955757547606) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1711438235534458972) (lf 1044957723861254236) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 1204243) (lf 119857706909740) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 10469343260) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929278100447367282850) (lf 1004384090159480844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 738667307924226060) (lf 3285391) (lf 3285391))) (node (node (lf 1253525) (lf 16644595832) (lf 1253525) (lf 1253525)) (node (lf 1614019) (lf 1008908577555300396) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 122606553006116) (lf 15772246187) (lf 15772246187)) (node (lf 3408183) (lf 1062930883168043028) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1062940778772955174) (lf 10000343173)) (node (lf 15100813465) (lf 8855220860888101011472) (lf 15100813465) (lf 15100813465)) (node (lf 133605361377491) (lf 9150593966940080570422) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 1004411581708681284) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720907) (lf 864780748853870616) (lf 1098987173883461700) (lf 86321394720907)) (node (lf 1433647) (lf 927825091356885016) (lf 1433647) (lf 1433647)) (node (lf 139103322218715) (lf 1117005965339295822) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 1098955284019249160) (lf 1056887) (lf 1056887))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 1581209) (lf 100066027552796) (lf 1581209) (lf 1581209)) (node (lf 16443547813) (lf 1044957718492545036) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 1098971776962347020) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 131954482479188) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 16107044908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 1004400584578973734) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 8560235087493820203028) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 8707809052178392956970) (lf 11208302727)) (node (lf 15369281669) (lf 9150422809263519252496) (lf 15369281669) (lf 15369281669)) (node (lf 47834326425623) (lf 117660629778496) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 1004418178912763974) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731956871) (lf 878301993364799516) (lf 8117513257211776352326) (lf 9731956871)) (node (lf 35737416622097) (lf 8855274908481676066840) (lf 35737416622097) (lf 35737416622097)) (node (lf 1827035) (lf 8855446081551400173658) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 765686706665242632) (lf 2056383) (lf 2056383))) (node (node (lf 85772108734596) (lf 963872585778118714) (lf 85772108734596) (lf 85772108734596)) (node (lf 12550758555) (lf 7896134290838605381660) (lf 12550758555) (lf 12550758555)) (node (lf 1908841) (lf 891817739512496148) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 1044912086343876620) (lf 3440927) (lf 3440927))) (node (node (lf 121506840682645) (lf 1117024659922944112) (lf 121506840682645) (lf 121506840682645)) (node (lf 127556637982856) (lf 1080983764853276716) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129856946257) (lf 860285396771553322) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342667) (lf 882795691481890852) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 1098989370759266340) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 6862891436130552741904) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929465358) (lf 113261375242286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332403) (lf 12818448432) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268844169) (lf 878301992559493136) (lf 134153706717232) (lf 10268844169)) (node (lf 127554490237064) (lf 8265069165716397735952) (lf 127554490237064) (lf 127554490237064)) (node (lf 1794139) (lf 123159127523406) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 127558314950736) (lf 16846315739) (lf 16846315739))) (node (node (lf 44533509398537) (lf 105557613084716) (lf 1099008066215313500) (lf 44533509398537)) (node (lf 837769598262853778) (lf 8265123213309972791320) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1990885) (lf 891817738707189768) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 6272559594774731063308) (lf 17249050849) (lf 17249050849))) (node (node (lf 1261025489527685140) (lf 1597524) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564847) (lf 864791188308672556) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 860280998322323492) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 8707610881700160389140) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3178857) (lf 91264834207782) (lf 1089541)) (node (lf 6509830173) (lf 79170474704912) (lf 6509830173) (lf 6509830173)) (node (lf 1513262256791076880) (lf 864791189650931766) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 138555110105330) (lf 105015306485810) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13624270987) (lf 1080943082922598416) (lf 134155988697136) (lf 13624270987)) (node (lf 26941055131661) (lf 702645107706527768) (lf 26941055131661) (lf 26941055131661)) (node (lf 1810525) (lf 131956025983066) (lf 1810525) (lf 1810525)) (node (lf 16980599005) (lf 1062977070374420584) (lf 16980599005) (lf 16980599005))) (node (node (lf 3422773267) (lf 123158389325868) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503480342) (lf 1008892084880769052) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047258149) (lf 1004393985764278284) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 8117306059743079727116) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 113262784577614) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 927847081589604396) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 1004423674189283364) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 8707745989688981749780) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 1099008062591434790) (lf 11074117765)) (node (lf 8265006124671490523280) (lf 7084369458605781860368) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 981902380672499858) (lf 123157785346106) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 1004418178778546244) (lf 16577781943) (lf 16577781943))) (node (node (lf 79174300680324) (lf 927848735823216664) (lf 1062957271447371844) (lf 79174300680324)) (node (lf 96218744414351) (lf 1008889885857513496) (lf 96218744414351) (lf 96218744414351)) (node (lf 138553499295962) (lf 8265123242996786741326) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007727) (lf 8559955857719852957704) (lf 1007727) (lf 1007727))) (node (node (lf 46731190542357) (lf 107214598209590) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 105563585773596) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 134155385012236) (lf 7986815079) (lf 7986815079)) (node (lf 3408153) (lf 990868890009862156) (lf 3408153) (lf 3408153))) (node (node (lf 51129237020685) (lf 1080981571400237142) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 963883575726948396) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 122606687223846) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 1099005862360186900) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 1099008062859870250) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 7896071233846752313360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16577650899) (lf 136352327729216) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 1062972120894373958) (lf 17249018101) (lf 17249018101))) (node (node (lf 13892706443) (lf 13087506460) (lf 1044946171204337738) (lf 13892706443)) (node (lf 62126769446957) (lf 8855301930079440338968) (lf 62126769446957) (lf 62126769446957)) (node (lf 12987084341976450695248) (lf 9298276029010826690656) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1958079) (lf 74772159791112) (lf 1958079) (lf 1958079))) (node (node (lf 3691192343) (lf 1116994973108994106) (lf 3691192343) (lf 3691192343)) (node (lf 16980123835) (lf 1116978477548601372) (lf 16980123835) (lf 16980123835)) (node (lf 1621361844068098150) (lf 105013293219860) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3195173) (lf 1098999264753451020) (lf 3195173) (lf 3195173))) (node (node (lf 121506572181645) (lf 6420151563962208682000) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829174300683) (lf 1117015860944044076) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129722695729) (lf 105014769614890) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490127) (lf 990882084149395492) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 8117513238520078680100) (lf 1335429)) (node (lf 1269903) (lf 702640712344371216) (lf 1269903) (lf 1269903)) (node (lf 131405532717199) (lf 131953073193006) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 127556167467056) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 864770297789153296) (lf 134153975185456) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1080943082922999824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 67626072629275) (lf 14362001492) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846119099) (lf 990907379560972370) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429036952849072136) (lf 113260637044780) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8929061901273685835922) (lf 9298167903037351002136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990887) (lf 1004423672310235144) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 7453151215494289850380) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893333) (lf 14631329882) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705503264) (lf 963870381587218476) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040960235) (lf 1004400584444756004) (lf 16040960235) (lf 16040960235)) (node (lf 3244337) (lf 1098971777499217940) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 134151559053350) (lf 4630585349)) (node (lf 4362346513) (lf 1080943082922672144) (lf 4362346513) (lf 4362346513)) (node (lf 50033618231379) (lf 123157516910646) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 1044940128856637490) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 1116982327450206224) (lf 1098987172675502130) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 8264843990133075312664) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718605909) (lf 138553498501216) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050861) (lf 134156257845356) (lf 17249050861) (lf 17249050861))) (node (node (lf 12013707411) (lf 138549404860460) (lf 12013707411) (lf 12013707411)) (node (lf 12282290327) (lf 6715398554930970476572) (lf 12282290327) (lf 12282290327)) (node (lf 15906709733) (lf 882810539720867852) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 747674507178983436) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957988797898440714) (lf 1008919579315667022) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11953940565910645915652) (lf 1008911876090232876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 1062972118612672548) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506491) (lf 1098987170662236180) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 990885382684278826) (lf 13221798021)) (node (lf 352291) (lf 7896026197850478526480) (lf 352291) (lf 352291)) (node (lf 51132995625029) (lf 981886979388637242) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756623464) (lf 1062957277017636932) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1171471) (lf 981891931351760920) (lf 8560280149878373056580) (lf 1171471)) (node (lf 855780147877691534) (lf 7084333434206809341976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138553297944732) (lf 9298239990318203011150) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105595) (lf 738665108900970504) (lf 2105595) (lf 2105595))) (node (node (lf 83418980732527781374738436) (lf 1080971125167358006) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 67623924883483) (lf 113260167282716) (lf 67623924883483) (lf 67623924883483)) (node (lf 16040927463) (lf 1004393986301149204) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 7748434228663000907788) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875817996) (lf 1135026963804553306) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13356277897) (lf 119852807913516) (lf 13356277897) (lf 13356277897)) (node (lf 16040943823) (lf 1044957720237375526) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 8707610890496253411364) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 1062947375842476080) (lf 13745036271623)) (node (lf 15503646887) (lf 9150449830861283524624) (lf 15503646887) (lf 15503646887)) (node (lf 16577650839) (lf 1008911876090396736) (lf 16577650839) (lf 16577650839)) (node (lf 17249018089) (lf 122609103142986) (lf 17249018089) (lf 17249018089))) (node (node (lf 7600842263877932630150) (lf 981891931620196380) (lf 1098999268914200650) (lf 7600842263877932630150)) (node (lf 11216124835161333678124) (lf 119856968712216) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12987084341976450596896) (lf 122608834625599) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 1098976174740488200) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893319) (lf 927847087293972544) (lf 10268893319) (lf 10268893319)) (node (lf 16913006778) (lf 819750793317302316) (lf 16913006778) (lf 16913006778)) (node (lf 1908967) (lf 990896931314827284) (lf 1908967) (lf 1908967)) (node (lf 3162407) (lf 6272631656766815633428) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 83572547584016) (lf 270363) (lf 270363)) (node (lf 12175328519691862294538) (lf 1135043453861691436) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129454063665) (lf 1044940128319766570) (lf 62129454063665) (lf 62129454063665)) (node (lf 3162451) (lf 801730898994544676) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 8560280132286187012132) (lf 1335431)) (node (lf 1564823) (lf 9150287701274697891856) (lf 1564823) (lf 1564823)) (node (lf 1071978770998050958) (lf 981880382318870574) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 16375341104) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885902347) (lf 927831143100301328) (lf 129749620490288) (lf 2885902347)) (node (lf 102816082649227) (lf 8265123208911926280208) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003407855819) (lf 16643981396) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227553884) (lf 134154512121919) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 79724123619464) (lf 5637693484) (lf 79724123619464) (lf 79724123619464)) (node (lf 20669825044) (lf 783712100156801052) (lf 20669825044) (lf 20669825044)) (node (lf 1925315) (lf 134153237495816) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 8707529812508821061644) (lf 3162371) (lf 3162371))) (node (node (lf 1253527) (lf 15033983072) (lf 1253527) (lf 1253527)) (node (lf 565315) (lf 1135007169977434156) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 1004411579561197604) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 81369229557780) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 891803991053746214) (lf 2483200005)) (node (lf 10805813393) (lf 6862972500923845558288) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020456222141603906) (lf 8855364996966898057270) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 134153237839922) (lf 7986667575) (lf 7986667575))) (node (node (lf 80999653353768227677749252) (lf 89620398571544) (lf 1098993769745367090) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 819738698689380376) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332555767837) (lf 963883575726997582) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549853) (lf 6051162634893771505672) (lf 16980549853) (lf 16980549853))) (node (node (lf 12013756563) (lf 927848737299611694) (lf 12013756563) (lf 12013756563)) (node (lf 12953510041) (lf 783712102706954268) (lf 12953510041) (lf 12953510041)) (node (lf 16443613413) (lf 1004413776973873164) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 6567806579146423091212) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 1135020368882270286) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 688172) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957302051044) (lf 1004396186532397094) (lf 131957302051044) (lf 131957302051044)) (node (lf 3408193) (lf 990873288056635412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3244411) (lf 8707664936990316838954) (lf 1543577607)) (node (lf 1400995) (lf 9297978747454954586128) (lf 1400995) (lf 1400995)) (node (lf 1531274456545771588) (lf 9150666026733141884986) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 206716776947816) (lf 134155385471044) (lf 206716776947816) (lf 206716776947816))) (node (node (lf 5301723147) (lf 1080971123154092056) (lf 1099008064604700740) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 8264961083723387158552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778331) (lf 1117024657037197396) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 8707601867903835865096) (lf 2105535) (lf 2105535))) (node (node (lf 702645114753925252) (lf 13087752250) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104751532957843482) (lf 123155772080156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577781959) (lf 122605479002132) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 1098986070613721100) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230805) (lf 1117015863829921888) (lf 121506572230805) (lf 121506572230805)) (node (lf 1908933) (lf 138546787287084) (lf 1908933) (lf 1908933)) (node (lf 16040714415) (lf 134151559438374) (lf 16040714415) (lf 16040714415)) (node (lf 3342663) (lf 765702101975515172) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188963496369373188) (lf 734172510832263184) (lf 945863679390810160) (lf 1188963496369373188)) (node (lf 15637733541) (lf 119856431841296) (lf 15637733541) (lf 15637733541)) (node (lf 16711950551) (lf 8265123235300205346880) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 1062972121162809418) (lf 8389615707) (lf 8389615707))) (node (node (lf 26939175854089) (lf 1135014318951071772) (lf 134155183292496) (lf 26939175854089)) (node (lf 3959873587) (lf 138548666662936) (lf 3959873587) (lf 3959873587)) (node (lf 843877) (lf 1004384089891045384) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 8117513223126915891208) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 927837185984806956) (lf 1564735) (lf 1564735)) (node (lf 16712016101) (lf 1062954525352886292) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 7453223277486374420500) (lf 3162411) (lf 3162411))) (node (node (lf 221207) (lf 8043465042451602014224) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 102266258800686) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011731837160) (lf 134155385258026) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3359063) (lf 8560172045895129923620) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p31605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeac8c75175874245d28abc38f22ad44ce26591328efb15243be42d9871e0b6216fc38f05bd108e27584228547097c15142a784be0a9a152c25f0549129627384a487770e9c1dd4405875610121ffc3ab07fd0ff61d583fca2570984895441d89d6107220dc4eb08351086275842086770e3419d444d875a11321b5c38b06d509e612e82788553097c154430f84c20c3a189c261062511561d68454889f0eb4227447b89d211ea18bc261062d0c461308310862b098418a42ab84be0aaa1e8c3a907a110061d5840088070eac2014453875a114a256c4e7095912a627384a8894f139c25344ab89ce12aa0f3c3ab03cd13f627284fca3ff0ea48ff5017875a405a8edc25f23b545ee130917aa437015489e52198baa181a90bc0b9023548560c7921390361d4642a87508ecb1d941045211897a3ff2907c041076948368e083b4900b208440247a990aa1ea2905c06b044948262ea8600a40f091409152058a820eea901c5b70b72149a900c6f305aa08928ffc0730ac60f42078c0f101da00b21dac39f076947f626e870909e511461d68450a3f712fc7fe51f9871e03a48ab480b845a06c40ea48018e0213847fd84371012202c4378865102e200427981f908d147de38084bf23de47a6117882303aa1d863e487609ffb08ec8f44ffb836a1a0c21b84989f073e0c7fd8f7b08b23ff227bc4dd09ed47d62e885cf0a4d47ce0dc802ca3e3206c429c85510a547be26e822f097e13ca86ccfcb21b2116c883504b8db21b8436144518c46114281ecf912096116c81e51ed9b123a9422d8e5ea3d7421c7d4845b214d11460a18450a2ff1c348bf8f850a4d47a626e870909e646141cb51e780ae0eea8f2c4e909ca123280bc4e709d211327c2c5610aba1bca7c1d0171f06115c7c2501788ba116c80b517f8e1a45fa8f1c3ad08a147862a880630ada01fc8efc8350e6b205439a50c7a18e432420490d0a3bb036c16651db8b4e02d415451d98dee1a8a16ec38f05b909a612d854704d1475e296856c852f095c04d8296a3ab17742ec8526853b095c04d829c8e8f0adc3a351d38a5a0ed28e8c05302b9473e6578cbb096632ca8e6c03d076d472e12b80a30539471e12d91c6876f14c41db47478a6216441cf8257013600f414e8747076d1f4e40a87d2a393151c3164749902a1d228e3c04f04d1471629f86bd0c59470e35f862ea3831f543a5c7bb0e9546fe0aa81d4a37b172c1c382eb01b60b2a8ddc0e9024146e637e8394a36f1374382842b09e946d68a1876ca367464c38586f2a3630ea427584e907a146be12580d48cef199c33b86f2a35b028c14d4125978a16b465b411f824a083c08f51aba00614cc86f51a982861152196c3850659469e01b83b300f61cc639887cc87330e041cc51a5806e0eca036c3a900da03d41e851a384ae096482e51a181560ffa8cfc1bf03760ffa8cec42b084a29e28cdc7bd0f1321bc3c451998422088408e519789ba13d40e9919590321d664328758a3271a243438526a323092406ac0e902450346068801301a9463e0558400a31b168c20083fd004a1a3c293518b87520924091806d01d60f4220fc4eb01ea107a8c4c0ab0805461e29b859b0b7d46163e2881f9042207a8c1c24902450e6611d8398a3031a0c0da835ca2ff173c379517d89ce0e2c34b86f2a2f7188c0a18312a2f303a4124811aa2ef184c29386430c61457e284915f0b6945d62aa8065079145ce132917180fa45be3b7873190ba1cc28b6c5d50c0945ae34686f2a2d31c34361516790761dc28b2c7ff10de1d328b1c6c102fd45861568264a2bf20e442d8824a2bb0d9c112515b876616d4420c7cf1077213441d477f83c208923a3c7470efd1f863f0874790b61f2a335c8410e8d1986330866b0de545663a9882110ad455e2ea82dca2ab0e140b7863d065e19743d2886f109d059e34584a882c3059c00a81609d7f3afc15d82b91d893afe75f82bd1dbd454e05480caa29f0eac8a74609826608940cb815c8c07180c36d8608a2a3163c2da514f8b4e02d420041358a0215aa099c135026608928a2c553000e15b43bbd1450eed107e2ef841e85b70e3c16d514d830208928a5c4eb083d1df629e854721b91cb6396877c8fbb20543ee513fa27e1dfa8a4c85b0fc11f5e2a491388e431c843eb4007800e00042a9826ca28f1f5c8a2c85b105d44f61d3913ca287216c3bf51418fb21f8a3fcc17904491c9e39387f88013002400088318aa20f1a391c72310611f6639187d8a27f216c41c513d8a8a0eea16bc38f05ad44ee42d8776a273096c13451378aa615b289ac13902c91d0e40e85c5908e1d0a2e0c23f019207d20c0c17d030200b20bfc5c50a1a17020bbc17f02f600b20bac17702ea00b2899c68b037e12a2898c0db05ce045a897c6050a6e181a896c7af10de21821cbc381072d44ae09b83128c6b02f4088462f8c6a143c31751299e8a3cf415f90589e8b0aec15c82ad1e89449e7938ff3056e3f62892d0291fea0af479a5123857e0aec7aa41e7837606fc20141df8dbe1b740ef81e704494486198834c84cb094c132511f932e10dc4c9511da23a250417388b4a237446c4ba511d85d20bcc445511b927a0ba44d1511980d601bc112511780a20eea88ad115222e00c401a8f0aa22f4454764803b1d7944560198039007e3afa889c23b0729) (ReplayFast.packedGroup 6 0x1d4439580ff03194bf697e81c3061d4c269848cb8a62314fc316530f80c209ba970c5df25c14c3616b821d06754bf68bd92fd06214c2e2d282a8a6131a640bf8bc905e216b4983c62f21614c160ea81ff03194c0e33f86a4a6030bac2fd52ff83261d4c3d552fd8c4212a297dc2d7053e05da97cc30701e14bde20787ed8fda207297ac2fd06754bce17f9180a5e312f411a92eca5d705cc97552ef826e0c3a976d21f234f469c35152eb89c20e0c31f82ff25d30cb4973c7ad0da9496e37d925aa5cb03c416e52e3875a0eac25352e181ea0b7296fc63f06594b7620f91db23a548b691681d0a5b71c6c27e52d98ea21d528d6c1a702c144c62d682f108561bec8db91ad103a1b3c89852d78a5a0eca3b0c7610d4512660d98498a3a703d48e952d581864b4e39e87d4a5a315b4967c7230f994b360498122a53f090c94f52cb80a24812964d1a7243d4b1e10b8122a58b1d443e08396a5870f3420e52b3845e053c95991eea46b08ec91a52c18a1a147431852bf872e075c95ec75f0f894aee06e8114a4af1c3c92b52b98e2e49ea95bc07507cd06ee0dc81bb00594ad627b92b3a4260652958c5450c614abe2da883f8e7a20fa956c6490de54aae2e6840e8c3b187437952a98b9a0b2a953c05322714a96391876ea547130437d84f4a54306c4340835ea53f1c5c27e529d8b3a0a92142c5d501d2181c14281229e830ae47a047f989d21fe294dc7190c0d4a6642687bea52f056c0ac802c850b0a148ab529585260d7a949c7ef10554a4638d824309fa07cc90e524b81ae0804925528f801e1f7c1e4528d89ee484c0c951ad8e0a46b48db528b80ea4a26135828ea50f0b5c16e85d905514a163ba87d48e7f1e2439f5283872a48a40c9528181c6104291dc4c1247549fe34b84aca4fb175493dc5870c0d49e60499264a4ef024c8c8523b845e10ac17880bd236e48ec40e82010b8a045293ac63f02e611aa939c08f048a046a938c2e701b64902937c04d019949061cb924102290c36348830ca4db039c091430d83820c341b5486b812646ba3b0c76110d5456e2c3915aa4d7150c14752698126047a933c5870c0549960758122a4c70afc7a05261836a1a0c1af525f83ae1d7408a525d854e0daa1eec3dd0245496e8d684f4a4b349041cb52578486133427e5255837e12aa929c3db024548ee117923aa45748ac2fd5251838e1a5c255524f87961072926c14f03a9492e1af829105b549261169242a48f48f4922c7c5103e13da921c707072d49063a287c4a47f03a416d42c5872e0b143c387c2a47b1c241cb523ba36e48e68ca81d6a46f03a48ee52358e120e5c8c284f4a46706c40eb52318156034a917c68b0955212e3e3884aa45b1d643a7522ba40213da914c7530f89489e2e19208a44b07cc08f5223836619fc21b8498a403207c42451dd8baa0b6a8e9c5df05b50b362e682cc8ebb17143ae47278e4e1f428dcc67f093146b635291a7909a20628d2c743022d465e4138816a31b1cac40b47298e521d9a8bfc209105545ce2e985fea2c3037408b515b8ba6181a898c8450bf5444e2ea82d89ff7050c311831490ef2134353487584ba45fa439c38f240121c61cf915a900318ec400486f845e465a436c39f234d219601a917289e71c042794635845618d2431c4df1ff5217e01b91d290bb0e1c8ee485b870246e21dbc39f076d21561cf91a4908f16548d64831874220c2410c3ab23192056297916085970e1c165429984ae0a6214dc2570535203e11b913089eb137427a43c387420f0a1e4c3a107910cbe1c2832e84df0954137426d84aa09b2166c38705990fd61d183f486570e141954329870a0ca21adc38306b51f261c09112872b0e041ca439387020e4a1d9c39f07650ec61cf83b088830e9422043c587420f121e3c3a1078d10fe1d2843e888b0e94222440f89c6103a3b1c7c90ec51f1e3e487c68f731f243dc47ad8f921eb23d1c7c90f45082641082088ffb20843fe475f90421d7a3f7c8210fdd1eee410880e8e8b20843a2475390421d4a007c7bb001d1dd63dd87748e7b1eec39e47378f761cda394c8150e511cee40a873a908b211c42247ed908e1fb23c7c8470f1d1e1e42387868f3f21543cf480390aa200a426c86510c51fee43287fa8f6321943d8479d90ca1e72413c86f104d1cae437872a901321bc40447ff90de1ffa3f4c86f0fd11ebe43787ae8f4b21bc3d24685909a1a120dbc84d036d1fd642687f48fcb21343f24797909a1e5a39cc84d0e711fce42e87f28f2b21743ca476b90b61daa38fc85b0e3d1fde42d87f68dab21dc36a482d90e21b52415c8750da920a643986d4904f21b436a468590be1a12284c8290a11209641385088ed720942844769905a14223b3c82b0a1108263b482088ec71dac10447558ece0822395c763041106de3aa81b6801f1cac00747298e52003a392c725001d1c7e38f800ea44301541dd435987060d621aec38306b90d7e1c1835e8933137c24c446989c211a2235c4e108d51046271841087e70e8c1f943f787460fda221c3a50885487e26e84f289df137427744f189ba13c2902c3a7240947f611d91fc82cf139c0b35117874e445a8f3c3a723cd46de11c91b687331c241cc51cb8b2a472a90ec2492375467e1d5919ea3430eac8d051a98c4646a28c4c3ab231146061c19180a31f)) (q (ReplayFast.packedGroup 6 0x26c061425986fe183412c82811a15096612c82811a39096612c8303008630ac2d48da48607382c02183031a0a0ad4180430380860e341c7806704f2145453e830184ca0c0c3b9425980860e7c61582590b1e0c04181876698574e5c1c6838f0a9a154413c80671a1d16a6373838b0dde0e341c78a7d0a2a16a413c801b05450c0e3e983b286030e2c1c68303060230aa53ec38b071e0aec15a82a51bc518369cb86ef0dbe0e3c1c48d9d1b6a15443008d930bde15ac419883b0c1a36842c78c6d182e0b842d9460d9c16363c2c882b10b650dfe9cb838b07120dfc7228d9d1cda010c1d987d50eea099418c82bf1ace34b469d437f86fe34646cc8cf31b6a29f43068da094fb00dc2a88063074209642c783b30f961f543e687210ed61cdc53e460d806e33cc2a88063074209641bf8e0b1b1e164470788350ece15ac2b686110c1e183437f85e5105620141d987cb0faa1c8439b83c9268a01fa717c7731c1f1f4c42a4d198aa2018c01a8d191cae383c3b687730ede1c8439a8723106201f42b584291c99383e1c5838904ca0c646b18375057e07b469b4d1990aa00d42a880631a31382e1c5838f1bdf169c05a82aa9b4b09943b78e0b0e4635be2f7856a9ad7215468cc38d07121f543e687370e46344e03f856d19fb061c9bb4a7d8e4620c41e486110c1e183403f856b0ada17249a286ff100a20aa3b4cd01272e0e2c1c6838f0ed2142c294850d0a1e152429d85450a8209e402d801b003a019c15583171a3e39c47588e3f1b723adc6fe83a10aa2096401a8591056a09943b687210ed60f24308846323c63a823b4c3df0ed20f8468c8d130dde1b7c1dd8051233233f468386070bee04245414a79802a0eea3b4cd01272e1bbc110838d071e10843b483bb0022004c13c851508011da6680939704421bbc21083df14fa118c03a86e7071608641c6838f23ce0eec0088013002a00bc02a805104f2466428a85170a9a0aac18b91e3273212b46b5809d0746383c0318a791ade468c7468e871b4a37bc717812d001e14bc2ca86110ed1383e7318e65020e29ec21b8a7e94fb01d4680939707161bbc110838d071e479c1dd8011002a015402883df04f210848cc8517062e4e6453e847d1c1d4e7e35f862a94f3041c2048a789c1f1bbc36f838f0712181c9cf8a4315022a0c8ce8a6905d2383a53eca7d273f04140838e0ea2df45bc132539d89c6038c104539b8546379a715c2a51bcd35ae6b58da1063238aa9cccd251a6a0c646945397871a0e3c9cac56300e609e29c9c5152723006c13c51898b36462295ed2bd03a90f0e2a883c2a71f028c2ca83f68b6317bc2d8538d8a8a445a9c4c753031d37761c5838d0286188c18b4dd98a76445a6eac38b071e4de26e0c38b071e4a726c5c52b1aab17bc2d94d2d83da0dd2680cddd271235546c5938d1a021b9c1c586df0712471c1ba854703e61b0a680cdc1271237646aa8d8b0dde088436f82111a5a0af414382891a02046c6ea8601020a17bc51b538d87160e241bb538987160e241bb8d552712362a9c5c61906214e269c3838b042208641c486c126f54e1e2a191c6a70b014c134536d813603126e2c53110e135569b68dc5063235546eecddd27070e341c481a7270319d41a6537f8c2e4df629c8630a6f707d41ba537981520a8a182c3050ed54dde32a834ca6eb154403183c8a6e715448eb53718272058a9b7c54526d54db61c5838d062218646ee536b80960eea9b4c6bd06ed4c062e59300a6cf0e0c3408826a6cb1e943de528580860ec49428264a6c7097c12e82d8a6c3112c23d535f8e264d762c286008c3b188430e535b8c7a0bfc19553598e2e4d5e12584fca6ab038c95553538db21ba430053518c7605c423551a7896619fc37d822f234e4a8a97bc23901ba4bdc27b534f8c7605c43808235031e1d343a987ff10ae11ac32e83bd0ace0f9a9a6c1c70d2e12a2976c6fb25d94d2e07280e700594b6e12692daa57708e421392baa69318fc0b9832ea68f0db4943534582e218ec23453438f521eca9a0c7b110594cfe27b933d0f5a208a91cc22f036612d491c921ea67b05bc31e832ea6774cec15f82bd1fe14cee7a882bb1e614ce681290ad05723dc2092c12519654cde2d686a6a66b060c23d5333a42613da998c67f24b54cbe11a8192a65b18ec32c532b82de05c45cb414182de4c9a09ec141027a0892994caff09822ad2993c701251b08d494653258022006c069523d8466216a66ac38b037a0892669c4c909f90a1692b923d196a0a14552c42519250a161428cb895272a4c6758aa9084e3352549ca93085610a46694a93954a109454953238bbe03d421053218566364a98fc3d707aa0a3a96fc17325bd49861499260a63b0d7c1cb87b10f7d4c6e05486c8a5a34b441d9523d850a495c98c8787847e49e2364c59d054d0a16386915b0d920dcc11f870d050a495c1b88c53196a324c60c8c6f179208ec2e680e305260b8491e919b05951e0e15380ad01520482364d25726350b0614982c10f061e1c3c487c305961b241cb531b8e1a32d4542842722b6324a98cca85196a10ac65c53178c3218c298ac1b3097246fa3a1c0dd0456109c951874302294c4e0b9863f04121eac196518d808a032a07fc4dd02e2463427b40fd83620e0c11580ff03a203f408287550ea2063207fc75b0eae) (ReplayFast.packedGroup 6 0x1afc26a53e3839e3a9c0e593e189ca139c26853df8d321352906c12d241a055a9eecc8b09ce2bdc579843727814f6e27384eb07fe0ff4009850d077503862128afa81bf037c070871ea7b3084c10d93d7a7624e1c0fa53d58a8e471a9e9c65523c94f4627484e7226d4f3e1b08374a79b0cec1a653cba70a1b0a9e4c05502c54aa62598afe9957038c9544ca389d2139c65184b319554f1e27384e503e213428e0d1c102ad322e64586ed0dba181a9e2c6ed0dba1802653d21b1ca9322e27284e9194a329c27484eb1d1e109464553c388b64f0675a93bfa76a3a6a8dbc7390e65329e2748ca68bfb1c1421591b7240217f29a0c68326824bca9dec0a90b3a05fc1b782a8a7774a6435153b98062041415c916fa2de020269ecd3d1a8d4ede35d84cea76713a427393b2a76b185c80b53b38272113a89bc3ad235134f69d9852d07661f3439191370caa34146a74d2d8ad634b403e4d2f9a7a47fc69753b3808601046958d272763150c95353af89ce13ac9d6c59b07f94eae27284e70d82133a89bc52d09d213ac9b98d3d23fe44dc69753a98df61a9a9d3c4dd097a13cc9d2d1f10cb145ae386916aa7474b3c2b553a180ca09b2974c63d25d1450604e9140a73f1ec41ae53998eda09929b4c435095e4da29c9c36105514e0e34584a4a6d3129499ac49119314afe2ce85c2a50b16742df51898a5e099289ac59b08013a862d384029d2f14ac7468e81a54a099204cc0990e3d38ee0d58e33833e08926fec4cf037e13626f9c4cf09b2379e0df84ac9bbb17b42d94db98aa601841364da1813a163c1fa4d998aa2018c1e34d858b220adc14e4d7f8aa64c3a6bbc331062535ce32893349ac709b417c87798f2e1de26acc02301a51c9e39383b49a4b0e5441e86588e931d242478d251c460c646b14d358046033a692c749091e356469a83191a49358633a91c29ab336646ac8d6108ba38cc6d08e3e9ab336646ac83191ae635dc6d08d849ae7115c6c28d730c2e14d402186750c5e471434c8d7f056a16444384db5845a4afa6accdd51ab211746f98da11bf936666ea8d991bce0c646ac4d999b3238fc6cc83191b09366629a804307160e246cc83b50faa1dd46dc82b506ee1af46bf4d999b6a0c641c5838926d238ea098c1311b3136e629a804304c936d615a8dad8a6a4a126d4c77504c936861c5838903e61afc1bc4d998c22110a6c7d39d1055354629f86329a97166c2e14d2d85d609b2694c6750c61315e33a862e983f1c0c32c8397107b1f1c42c47499b3234a41c5838906ee0dd40f681f31aa21d246da86bd1b711d2602087490dce1b7c2d585310d860ed43e9883d07160e246ea83771b1e1a6435e8db50a6216442da82b11b251d2660f8da907160e243a48dad03e60de435f8db8983f116c6a893831b711d2622e8d51009a1d222d4c50d0b511d260f691348de30e2c1c48d2c8c1b1cb43ea448f891e18346948ddd07160e341c78389061e4bbc18880230a3a18641558d8f06ee36a46cc8d5108b61b9c1c586f10dbe0e3c1c4837503e644cc6d686c3231236842488c57183e0a4c5eb460d87160e3475b83110a1e471c6a5448f85fa123c29a860c891f123c740916727321d2475b8d4a8e934e4c3a48eb71d611d2633d8ddd0e92116c22e8ea11d2e14e430c939e9c4f008c06647499c4e3adc0218067051a387468f806127421d2413282ad1baa37f23a4c39f00ce09541c5838d0eda1dcc38f8749012e055c0e5830f002a03329d0c38d0712061c1a64e27824e389a9cdc6c10b854e668b38e81091e4e4c9cc8eb701f237740338ea11a3e116c8d153999d6e0a3475853939d6e36128d1c0611c1d3ade1c5838d27153a061c5838d25dd123e1c5838d25de0e2c1c6848f27163612247d1670086019c2a98ddd07160e341c7830f0622049c011860b0a3a18641558d4b1bfa3a8422d848f102a3872247c39f00ce09543b687f70ed6110c2c88595091e3adc8c48e80a2cf0bf43065151857e09928a0c49107ed3ab68b385b29d1b15442f6856a9d0f031425d91509ce315447314e6d80fa477c2b54e658ec6201c9a24e638bee15aa726c721105e15aa605c2e305da302a722c5510ad538be8a083f48f031e0439d936c9a03185c8f140679a020a0c0334e2b83da034a713c12d07160e346ee83170c323a82707c037076a1cc403e40679a0209ec0334e0b8a16471a6d2c011227136763ea83b29b2b14542e1476987160e341c782a527260a8a033c76900ce3654297852d1b31365672985351b61019e3b480671a0135ae3d487549acf1bbc36f86069a7714542dd4a7d8a7e29f268ec51d0b7534660b8932d1a1f45640c74d0b8bc615aa684c59b231d0dfe29f86bb0c55019e1bf80669a0b1af43174cf380c601fa615c187270129f62dd85a98a3a18b21bfc38b07120dfc9b48e5a86ff0dfc12c8db886ff0e2c1c4936900864e5c7388eb10aa20a0468f80631ad509661c5838926d1019e12c837f272e0e2c1c785a90c1a29f46ca8e3b0086019c28a8c2b04ca0ad47154c2b8aa21dbc391856b0bde3802033c04307160e341c782790036019c6848e2f04ca0ad49cd4a7d87160e341c7876786220c3c28b801d04f118361c5838d1cb64e2c71145a987160e34713938b1ce10dfe1c5838d1d624e2c71b425984b2394c6d880431d5a385c15d83008607))) (q (q (ReplayFast.packedGroup 6 0x1ca422a8e9c9ad313a427585530aa235a2394ce2527ce3554297825309ce13ac394858b07f938969f38d55007614bc9cc4729874a450c3b5829d0c220d3c71e8e391d7510f60308864817f37942c8809b001a4f9c39d8d55017e00ec03d852f04a6139c275845507fe0ff4709801b0a2a46c47048551074a13a427384eb17862ef45e0843d078210ec3944dfb8b22450c3b58d850c220d3c7128e391cbd379600693e7017e37926aac2bf056637ea39dd3af001902fe00693af00f63a1c3b787230a5e003405f85071ade360205fc07b017e4ecc743877110761dcc3e982b9007614bc27384eb27b60ff42c58d551d523a7472c8457076916c672c8deb0b22355205fc07b1d0e1dc441d87730e760ae401d852f09ca139c27583ff09a2133c1fe809703961a642c580bf021216c47484e87807614bc15c82649cdf15248f34d9f88120f1a1f5c4e509ce1f543e7873d1b3d00361f593c70019367e41d80c50b6a072c9ef4d699cde47fc6ed44d583e2139427384d49aaf16741544c8b8aa61544546cd8d23fe367a3f2c2bd1abd1f8627284e719150fae00684e509ce133c35f8d88801b0fac0068d888a0f13a427585530aa2355c8ff8d68801b0fac05c822309ca084c27384eb0fca00349d98e8507a60f8408e85071d12399c68a8409020e2a2454784b11519141e1f5800d1d0a141c74a80b90446084c1e983e11cea047469185e78812041c2f3450787d61f948e08e84887f069c8f2400d8fca0fac72f800d1d0a01ec29693b31d4a00f422b91410fc20ed2006c3eb27663a941f5800d1d0907368ff83e6801b1f941f58e5f007a01ec2968457076a1f2c3fb91490a0e140404e849107e610fc221800d039a348c1ed8e7508123a520e6c7cd0e461f5439b803d0a5a475c2b581cd00fe395637f8d189c8f1d343ff846a9b674e243d04d4789d213ac2a9855116d337248ff8e46839b07340818cd90181262e27484eb1bc247fc73a47e587d63aaa1fbcdd323fe39a21f5c07b16d2486c3f283f71ca200f403d852d276a3a6404e83a309d2139c2758d47192e3264644898b076a10ec21e83eb0f961c7c3b5805b078239526a3d3b51d32351c27484e7178610dc5e04d47a70a36bc15f82b31d5235f46fa43f78fca02749da86e51d3614b401e8ea71b660ecc3ea87cf0e7a0fdc74e853f1cd603149c28dab0566351c6f84e6b89ca139c25c8e869b674ed47358db31d393a9e22b93689d374ed437284e509ce393c2489369195a12f465886bd1cb22f0c9c282bf1b35367601e80c50e7a3672747c59d0b79392e90085fa8fcb4ed473c8e7b1c96115c3f28e7f1b6713942738c99193612cc35e8ca08fcb4ed473c8e7b1c96115c6d98bbe87ef1f9439c83f696d34ed405c82230426086c2738d791ada07d46ba84911d1e2da422b8d6526de33fc6b8811d020e2862747cd6d1af24ed46ba84910dca4da427284e71d0f12fc6564e7d892204c2735c03d076a1f2c3ea87cf22921cf41fbc83b07ed39562a691b11cd138e630c8df9826e0c526d9c2bf270a368a1fbc09d0b1e45041fb8db3057e4e146d54db3813a3a1a6bec53f1a8f1af495f4d1b89ce13ac8d04cf98cae214c4144cd9a36e01f2653c1070812179c5444c8b8d7e133a545c6bd0c651d5627284e90ea90f1e0328555078d01ee75a84e509d201ec3aac1870cea12322fec4e909ce113c80b801d0a2e46c22f3c4e909ce13ac54584371519141611a8701243e47c432e446790061d52086d215243d01ee75a807b1d360434653407b821a3a9c757807b1caa13a427383ad235238e49d98d7d0082117409583b70faa1d2c0ab81cf0632351c75a93d51b650fd603491b0821b12bc75785ab0dda1b7474785ff08ce043428293c11d5e01ec72a93dd191610f421d85e71a360fd43e583b7008206946be43f59d5e01ec72a85311bf239f42c783a309d213ac8a483f5081239ac8ff80691bae46c412a854d0ed5179e757807b1caa14c46fc8e7d0b1e0e8c27484eb006e21543e5914907ea102473591ff1bae0954030871e8a0b119c757807b1caa14c46fc8e7d27ba1394275800b07da330c66285e70be617f4544886d0122346a233ceaf00f639542988df91cfa163c9ee8c8b278635f49d98e9b086e069468d803710aa1f2c3ea91490e6e0fdc005807e88cb139427381f309a1043627584e71982139466c86ed0dba3a3c2ff93b680f701ec75a41018a1e29e203dd3bf0a8a3abc2d58df91cfa0e8c6458cf90dda1b7427284db09d64dac68d921b1afa04b4019867507a63a3c2ff8e6b08ce1194204806327d61f9c3f187370fb201ec1e380f9021a04042828a93001e196c05088530ea94fae7478df91cfa0f4c73584091d5e36849c68d469b2b142c6ca4eafa7823abc75a53b7884a336a757ceaf276e329e6538ea6a76f139427393b6994f37e473e849127d6116422b8ca71af94fae2738c98a7cb150491051c18dca4da26fccdf91d36115627484e709d60ffc1fe80230a3a11526fcc4e709d637e48d08d469bf347046be8df9270a3ad26fccdb300764ebc75782bf0a664f9c6fc93e527d31cec3b98264a7cf139c27580b50b4e10129f2c03b238235f49d78eaf057e0c0c9f28d1b020e3a3a9f2c1a527b94f8e30c8314a38347049d78eaea3834f8c8e093db1ca9470601c812d074a116c8e091cc89ab) (ReplayFast.packedGroup 6 0x10e422f83f08873052c02b800f1b92159c1f7852d076a1f34391818723ca19549b943f199e6340a1d0c0132271003e2818dd10872052c02b84e709d637849b78d031b9e00cc9ed8dcd0812003c660852b0922376c9d58dd2801f018c1d083f509d2139c2758409135a32fc6608d9908761f7c3ec800f07e22092281d3b51bc110e627484e7025a04ac6e891371b8d0fbe0208043017e36320a5c05702960fbc21c81530a9a117c281454da76a117422d8d611d31140e9da803f0a5e393c686845923c2394432a91c288bf13942748675035a123221cc3ef0296051c27484e723da0eb48d4850287df0fbc6de827b1bc10fbe1f793b51b5609ec6e843ef8296116c22c8e5f1ac239421e4c5471a51052e02b83c90a92143c80b85450a9e11941f0814a87934dac02b84e909ce479c2a69117029629e4227414b82961f84691414b828e44549ed83af0446084c0a58d2b1b4636ac08e85e71b4d052e03184af07420fd4129852f02a633cc8f0872f0e6e195439088371b320f242b5863b0dfe052c32c871f10ae1ff422f84390ed60fbc8e18e848a9b15342a7874b08b236ac68a8e89006a018c2fe872f0e42366420493db1cf11d2e2a783f509ca139c6d78e991a2e3a2c297803500c61d2c39787370e4220dc6cc83c90ad610dc2128cac8e97345c03185fd8eaa01fa2a7ceab08b23a922a6c3a709d2139c8d493b50a0f36f4281c3191c8510163ee877280af015c6e5840504f6140a02bc567080a140c05f85071a2217f46cb83a51316151c2a68a8d0022015c8d8854f0a2e217c3e687230e9618c2546c4050a06159c05f898b0a8e15342fe8d97074a141c68880330776153c42f87d50f9a1cdc391874b23ca061c31885171af11d2e1fa865523ad15362fe8d9708b60f4c2a7450389d213ac5464405880a262a233c8370eea4622202c567080a10fc39c4405880a0c6423344058eaa186433a84e909d6140c8ff84048a0718648e2852f07ea370c6ed8d6f254a1532202c5071a2200d42978dcb1c12140c19893b90a2a0c446978405069e0d847308ded102a0ab48da91ca8a9f13a42758b688a9b372c2838d11006a14bc8c49151056a34bc6df80a906c20aa418a8515003a46c2283c3db1bc9110e0f6926e87eb15342a98551088634441fa8de48a071bb41118dcb06620c4c188801d06c20b6c13c44438aa2154c221898a88cf13a42758ddc888715442a9843f0a0e19d46458d47006e33d42a784ff0a06139427484db276a12346cb818708b604b41da87cb0faa1fdc3a587370882110c0ab81b3010201fc115805f00ba119c2354c8b9be20f4c2a88553131619d42a286310c3238a418c8cf7191537c62a885530ace003439c8d2f1bd707b48d64cf784f6372a67ac4e909d633dc8ff8cf49bcb0a046e5483b8f9e16be41d85ae9bbb38a48ff8dc69b2f13a42758dd123fe399a6bcd1b100b601fa688c4e909d634448ff8d029a5f13a42758d2e9ad344ec3974d5f8a3a143c2e14d5b81524e4a645c4e909d6322a69ec0a9054d10fe33a843e9a7307b40b04d318e6e1f7a693c457266921c669e8d388e7302fc006807b1a4e354c39c8d8110e23622685c331062121c629792cb1aca010c1d987cd0e461f543ba853f10e2356c40a8d5e999f14bc73148718a5e141c2ce8d0b0b7d1ce639c8d888e77010c1d9473980f602fc6a9852f0e76151439c8d64880b139c27580ab08091cee05f8d53001a349c03d873b222e359239dc52f0e73010c1d987d50eea0994394c2bb1abd02fe3948465017d07be05f872903de4f82394c0bf001a349c34ec1f12359031669893e71a7d02fe37286dd017e03149e580c5001a1a7437686e50446086c0f691c704f60b741be837b0a1a143c1a3833d23a244ac011925c8d3b4e146a745b186260daa26ac18f08ab48a41ca43eba7a2384a098ce7f09223a72062cd89001a4f5469340bf801a4ec49c38d26801b00349d7800d00f6115406280bf27ce356c29593db1aca00f41f540bf818a362403d8455018a00349f38d5b017e354c6bc813127b63592098c5470b220adc283852b007a1ca4438860b0d3218ca062c455017e003426a807b27ce36442d88daf018a4f6c6cd40c58b220adc04d852b073e00f46de93b31b56115c8e687470f961f543e7834f0fee1cf441d8e39018a16d46cb84bb026116c69f38d9127b61ce46cd44d580f6115400693db0b621a7426a8e5e8d3b4f9c34e8739807a14ac1f5c3b30b220adc04d803d07d51a7626a8dfe8c734b3c8eb45b1a7b64f9c31c85b11bea37ac1cf93b31be2115c8e687cd0e4601ec39c91d68b630adc12b93db00f614ac9f393b30e721a7472783a51bf620e42d88e068d3b01ec9d987390a561a74394860b270a3a9422b86110e8e390c1a78df88e7301ec2a98551270a262a394c03d073e164415b82570a121dac8af87390f964db426191cc8d3b4e147554639a7b601ec9c28e5f27ce0fa46ff803d056e1cec2c882b7013600f429584e509b6139c27588710e520ecc34e869b0c721f2c3ea87cf22861cf441d8d8505364db41818ddd0b660e0c25d84c101b61794667929325551cee75585910caa14ac43887290d32182c8e447298b22095c295839f07661f2c3e7876b107615a42d94455801a360405f8db709ce13ac1fe850d254d02fe006807b0e76379405f8d811ad2)) (q (ReplayFast.packedGroup 6 0x2894504877d1a8d01e629e850f0b8e4ad4713810b0532143469e85f10be614f42a3865f10ae207c27b807905d628948aa82c920d901e603c8a22853314f408585c7058e177c14c410b8216062c1148a251f5628243bec2ff06da289a14cc3910be217cc32f8857103e1d4c3f784f700f2221c4418a2505ea28b40b791550f26063c030913b0066052413680df0aaa104203cc65f10ae1d4c427807700f20a645cc847d172a2e5c2c6c1531a310a663d2853d0a8e143429483850c7a05bc8aa818f1a8e09540a9814905fe1df4759839f076a209c3e5858d22861c7c14c809720da032c1b682a8963f3abc9c982870be614f458f8ef8a09b07c40b04b1f9d5e4e4c133828704f61ba4826865525562c7c5d682e92346143428585e1157a49c60759206963f4aac2a38eaf272609ec1438267209a19542f88bad05d208cc1ca87c50ebe047c288850d0a161b8c37686db017249c42f080eb0b821b0c25781f3274e2c7a955ceaf272641342f885f327d64fbc17989ed05e64aac11d848914694fbe5148ac302160d0c5c7863d27dd4fc605482d6a7df197442b881f09ee4fb62448bb6a7d72eb411992ab872a1f04429865ea527083c0f4915305ad4136133828704f617c42f9929325560d2c8268ac4a7bf08fc8b552ab8dd22eec1748b89234749c4955504d84f60d145d68233072a49143e08751234641340c751a382e205bc5cb847f173141360a980f90a7a151c294877d234641329eec23f04962cba9e7c14d279b485427b5293a66a0d141a5929327972b0c17989eca5274f2c514929314494f2e179810b171e05bc2438bb717624f1e27b815324294f0e1b78314a78318f432c53bf831e07fc0e853b98aa615aa9dbc37301a14eae11d9244a7274e4c75753a7829a076a9d1c233021e49142438beca72717bc5e34eaf9d5e4e4a9cec6ef0dda07b49ccc13302b94e4e29e85472221389e188831306da389a9c4c5930bbe48ca9b4ca2f05e62ec28b5d16b043a046a9b0d19124c94cee07491cd02461dac1b0820d048a4f328fed1fd267346143e452458e1249143e451dfa3be01f2878d18f21e14cde03191e0a66b2eec998c2f3147149be16886e30dda1b6c374837706fa06f40f4926f10e54bde5c18b1f0d0b05349a7459394720bac5c445098b261a14284523394722b4c5ce8bd525ee05bc271837306de2ccc9198baaa6273da40828efaa5ef2fdc9848a38a5e3143428592f124cb49942f052f18a1a47343b580a906da034a95ac1ed1c4e0572955d1cd01d249cc08d834d041a08fc9e7833aa5470bcc515529382de08cc1ca87c10ea2063c0a98a2e8b830ddc1be80c70b8149c6288850d0dda4734074876b0152034c2e0c1ed03e607a466a81770b820d32757c28704f6151c2a4852921be413c7578f08a4df457c1b5525da4ba0bac1748a28a4bb2dec1798a22a48307cc0685233829a03f2911c153165545ae286850b0dde45ac08d8b6f01d217828f8d1f11455483e31e865ca40318f497351e1806e47828f8c2f31759479e2138bd2a3c301f48e8c73110a917e62fc865d10a6210a8e6c0e905ad211640e88450bf147263e98dc6a3830b9c5c351b785de0b9460651b58bee404a8d8c2d10bc146a6074823f0245466e05480cea3131e9475a516b8416085c08d515f82760c4a8a8c03700c236e46b4807c800f154c2b5882f106a44ec3e98007076545069d183b29d5f154c75751338b1e3712895c23f0235405e4138eb5909e1962757c0371b8e34b603087cb0faa1f3489d87370e4634b2753c2d105493a6e27093129d2308d495a42c185c20b0207fc23501fd3a3611b92409a0708dc6814e898dee4e9a6b7c52b1add39fe25993309ccf109c97b4e63a6764ce2730c6f9266d396637d92f09c7308dc9384d118aae344246ac22f11a917f625a85fc9c5300ec8a84e258a5a483a704c38b22d537fe01e83b49bf714ac7464df1870e4e726f6c4b9244513ce26e84f29bcb1c048aa473b8a6a1cea6d3c2b71b4d377601a91889bb7174c21046498c924d82669c24319a5375e11792a290bf0e7c42f484784ae211a3e4c7090f9107be0a381ee9ba7139c899400f801e375a6e8c20b042e04826e7c26104be37361bb8dcb86fa37260de836a9b8f14b442a4dc380a248c26dfc549238d369e04d85910535365e09981649b1b011c0d281629af3155c2ac86f29a8f18f41964d2f89924a7a694c0a9014a0b6a68ec1bf0951345637486e30c4a47d2688c5970a6e149a681c2e70726466c42e4cf7847e039c1124cf58aa609b266dcfc5063242f2660d0b706323eda645d0c306323f3a5b7c4eb01d608922e0c2150b812da6119818e96a309741d485632325235625a921e91a7234c46a852695d708b411b823313d52aee55d815316dd2a365468155029a2baa546cab302a62d4253cc2ff063926b6303828f0ba209e24c5d3870c0520962eb85268b8308fc0fa85c1018e05d23fec2ef24911f6606e84290b9210423b5c0a905511d5636d86e30d851d2e12581208bfb06cc11781d68bcf08b4919454f85de0bcc51a454d8e024cb2281c4091921117e080844e887f3a149f38dfe8877214c32c44398a7e471435e8d1c87e3337466d83ef8e0248e20a5ccc519ba109c54b400f8ace003c39c843f1bc1003e02b85670296003c6e4852d07de0ed43ea87371bc2) (q (ReplayFast.packedGroup 6 0x4044605808d05024a4c7ee81290bbe0254288850d0db61ba42a5834d256a099c97c86bf220a1dac27e85c105ae2a5c10e8f831ff60cea7eec28727f53f6e1f080069faf03b40674f2386da4632003cfd7057a3ca40038f229faf40040038fd69c8f404c15e8f2a80e316040384c2585de0b946024503993a16b46504071984a01c403c828f2022140a6e1d26f0c520d32281c50d0a161b8c08f85030bc2320669e80eb024608fc122824904164c242a583d327ed140e2868c81023e1b8c2ef80e905a246440918e470416091411f85292612152c1e98dc3200e0ac47ed85031fb9401e812900d200e102473891471b314c2633a837522420daa8b5cbe722d54bd60e3836aa4cb01449c947318e6202028d1c05101a530960388c2500f13f8e03091e09e673f8c1578f32984b16046125105a02606dc15e876b1e553c960878a82984b30941cd93650a1a142c37786ed06920d1c19e828f19023c9413c8011003601bc0358073044a0f9c9f7854522493c9613582d11c8e043c5548a0314b62a5c99e94051dbf1e743d34ed581da4fc2757c5531b721dde3bb856a9c8f3b7c1588ed49b670af41588f249903404c0db82bd05a234f47954c25a6ca302c2ef8581051e0b4413881b725e22a32603c70304663aba546ca830b830bb463a8427190506de80982b11fbd01c60db9413036e047c13d804f017201e460380711446151c288850d0a161b8c37686db0dd2468c2f0941101d6048c2e08227041a091411f86c3151a4bd41a640718916120c0384c2198f24eac66e4071944614f42a385490a1a142c08f83e70172462c13d8345184201c49324c218dc61b6c113823f06fa1b0c2578c25184231e48fe8cdc984b2bbc8fe8b129843201c0a9818f0e9e1d443ac87c103b62d543e48b70910750140a98db2900f05c40b78c4284cf04a41a692f906ed06de603853d0a9201e428583e7077a06dc1cd8267090e122423e827b067a4414a0a888305c62aa454e8a9702e218ec4034883984e2fec6118c2102de18f4403d40508d620143d04267836e0e6c2a4853d07ce0ef413d8267068e0cf41a488830bbe0f2ca0a8c2515462aa454e8a5b02e218ec9a7846b029a201c50e87ad06da351c17f8a64984b0b8ca068c27184a2fec611810f02de18f4723932e91071444287850d0a161bbc37685e1025201c423a846d044a03c4640888315462aa45018a9714b62aac643c2350fd932061b9836f02c20c440a2488381422bec1188cbb193a30e465987ed8c7a3a2227dc2bd1e4106de2a4853d07ce151c2858c0b04f606dc882824309f64e9a0dbcc0b0bbe0ef42e381b70e4a2a8c53a91fd095e1d5455584bd152d1c961768c8318ea321411c80dd084e1c0420887ed09ed06de60581290bbe143c28586e30696120c03883d1049e00740f581e523c61d542548c81190e0bb486c8c788253085c44182d681434c2467840778dee037427182310cb2215c42787530fde08249b38827031e064c2078129014219fc0a6815100ee06dc3925417838e06fc1bd541594060b8c56d52fb86c60c5297cd2f9043a4bea97cc6ef0dda1ba411292f90675321e86c8a96990332041768a97154212dc5554c8198f2320425b8c86a8270e6c9b0541199060b846124a8d895e47f45aa8a8d03b60c6ca07c79f0eb5502e11a940aa81b0b8c6138bfb281a3092605cc0b14ea0b84523540d8472502e31e91038e02440aa04c6590f471e8c42c510587ce11f40385103a74a13da603c53d0a8e301c7e1c5f70be64442603d1030bde4412038c5df0dde1bb41e8806d003601c259dcb3b0d0a301a7e0cfc31f814cce52089f5149e29cc53685df02de1c1411a8153266629aaa03c2ff1a8d468e133827b0dd2468a7e1c5f70be63f327e0cfc30bde3f02a02c153063d4cce0c784252665500e5cd8bf3280305bca00819102a62f6aa00c63d0e9a1d4c3d28857065a0bfc5d4836f17ea4ffe37b8658a7fb18f40b7917ea7f70f849ef535b8e0238ce11a84f697cf09e4008806f27262dba195c34317360a3c1358bb90dde1b8c37682d505a20cac113822d046e2cc451b927303c238ca195c63d17721c0c1ca87c10f8a1ea43af832b26b60bf45d4836b037a071c5988be7262a2f6a681c26b1772143428586e30b8e0d3489082710bc22e1c6818a3727f303ac08f81231a7a082c11f836b06e94fde08f8123083a08fc6e1407980f22f1a9fac10f14554fce0f680d0a7df078406552b5809a4ad29b0c50d0a164d82038c071250e457416b53eb80224e4a3eec77b0fba45d23bcc26d0ef20bd29efc6750a954e9e3aa837c80f301e49b2526f8a1e0df493793dea727029c0f080d2a6cb160480852f18912121c1a652ab93da0bac55e51b596ee0bac5125011a02246d481250118be617bc8085245820a28aa836c0631c1d389e7138bba9f572eb476cc2e916f93abe99e93650729389e1748b88963f1d4c3f7841103f6063a511c24b0a1a142c8d79264910f00cc76c488386ce02c4943477d86ce0aa203cc079178d17c6119924482170ba45c040799d5e4e4c58f810b00f10a6637786ed06260c441b1813b0449042e1cd828704ce09ec978916a80f30a1c29e80790be63be203cc347158a0d241a3833d2712099c2f8853d0a8e01e40854097812e1002085c65f109e21443d2879d063e06240a68f73020a) (ReplayFast.packedGroup 6 0x4fda6d3c513000e00d404b80f90a5209943b9873500fa018c02e805b1b5208cc383826301261604147826b0a16171c6d382790bbe3be42128bbc9df313dc40d88170f521fa42088ef917a9369e1c880930a1a142c3718da69b5336a4783834b06922b0a783c513012e024c511800704c636a47838acf068e2eda783c0930b020a3c135870528263bae7758ac317762e3c2428bb31df74d243d2884f26593bae19e83431585398e01a916e9b53144c0038263012e024c2c0828f144603e46d48349068a2edc7758ec51cc53bae294850b006a09943b987710e6a1e5c03e82f500b60b1c13c4ee9879617826d4c513012e024c2c0805f1d8a398c6d44ec58be617dc7834da98a26025c0038263012616041478da904d6288c5f78b990dfe3b0e99e863d2311398e2898097000e098c0498581051e36a4382928d02de504c5c74da98126143428586e3067a369e138833127f2178202fc513000e098c04b80930b020a3c51180f90a1a14a428586e3006a09943b987710e6a1e5c03e82f500b6017402f82c7070e178413c80eb067a0cc408f8123176e34f4113820b047e13741b58b25174205340d88d99a5b2063a22ac233029a11540c84c29a8022e6a43bc8770f7d211e2ef8bbc902b10940a047df8e123f5a3bfcbb705d22e12203c0351bba018c8b84097800e1dfc20382bb0572025c13185811cc63d143ef8095011a1434294850b0dde1bb41408f390aa615ac417913b102a0b1c17185e114820a94153941507360db40e280ef0c1228740a68f1e902b0ae415d93a107b63d823efc50d0a160a3c1688a41054e0cf49c8476d8e02104e0c991590cb1101e003877f012e2f1a14dd33d02de4bfa04bc09705760ae42c08ec2812f211c14d8096878f0bac515429b868e177c14d84070b0214a414087df0be617bc8228f671c521db43909149078e3684870841321dd1f7e2948ec3007609943b687211d8a101c82383c707b6438a14dc4070b02098c28785290a160a3c19e8279002200741e6831307ce0a6c0b187df222a36a214dc54502c64c246458d991981025e2c0850d0a52142c2f082c7012e0a6c2f985ef102a0b447b38e290eda450c6d39062902b14a47b3803b1c521db43b9913b0fa614a482293a121c20f5c1d990cc8537025c286850b0bc2211c1638581072214a41408ec3007609943b8879705ea042429482650ee61f4c3b6913b058e44048238c2921c60f5c77540978a1a142c2f082c70b02211c1c882630a520a3c16888150bde0a6c3b6877122861e5c7748f430b22025a40ac50d0a16178416383910a52205477d82650ee21e5c98982f49df34cf45c94eeb8a520ecc8674ee9858e0b4417a8da7020a3ba2423c26323e20aec15c8581108e398a762c10914553b0e7b888478bee3da214dc2651c5200d476140979b4e211c14d80971ec5205601a803b1d891e565d782f314591dfe003850f0a1a3be440a877f008a1e5415d82ad21e234f406880cf06da07b4011831526c91e563bf8075068e2b4419e834928051dfe2c083470722098c28785290a160a3c19e834904d61dfc13c82c705a20b543ca82bb055a0e6c95a829926c91e565688a3717362fcc17b8231267a05bc3ca87ab0ede1d4c1328035007e063240ac0071df2144440a8087231a205404380450a1a142c87885e1068e1bbc37680d1019e090401180a50156089420e833d0796061240ac58104c6142c147833d0efe09e440a82bb055a50323bfc6ef0dda004400d806b00de032c120877e9dcb3bac1688ee4a81b0a3c16890650bee41aa77cc0070db63be415d82ad1482177ca06941b008a034406780a92831506ea068ef91482177c00382ad0576160413186db051e0b440689419a48207a483284fd1519503677c93fb85e24fd61778a689df33be45e3925d21e3011406782811da90c060218300a19f433c2fb90da9df3001c5e382630b020a3c92e8815858e177c1688ef91df620548324efb8bee4fd47834ef98a1a14a42f985ef1df2418c01a82650eda450c423918f21dd20562868efb220200d440a876d2286211c878518d808a029c8f9918ca74315549d053f78fde10429f8c1f30ea94fbe5c782f314494fa63a686c70f4a0cba97dc13f25f54f7e3ca876f04c94ce699c84f4a74f1f1c3e4430380764fa418150c1a1820c647e653659f2a0c6482f534f8cf64f7a984ced306323bda0edd417095507660ec81f703b54c1601f8264832b12145f14191832a07e40c852f982aa47da8cac22b0982375c8ca881b103204143a88759260907560ff81d4a5270bf418e528390c21a82937cfd1063241bc6ad90c4a32b13046eb919503b5451e1f38485220b47fc03682d68763475c96783b0a0230bbc1788a6ca01b3f74803c2ef05e229da799c1f306f936ce3818fd69817309c1718aa89417282c0a689ee9483302c17782f105ca2902038cdb31e65001e03883e500e2024c0034fd784664a0a67acc6d05c2305a614c06519e9099e61482e3155502860508aa880f3029c9f7400780e20a0414380790a5240441338e6307c2001c1718a8284cf01c4133808d05023f5c286850b0bc20f6c80380ef019d401e20e8fdb8156033a7ebc50d1fb63f5c16b4fdb8ed60db48a9426780f201c41439011050214a460582c704ce3f6c7314fdd95520bb4642426780e20f840388079050e))))) (q (q (q (ReplayFast.packedGroup 6 0x29042ef811300ea001c3748fdd108a0bb414f847d1b6605c454e429f85da024c03a884702e20a7c54e484785da2a8c3818a8d25190a7e1ed80931546023404380750a8614fc54b829f14b62a340a0429f9482144c288827103060cec6b981431ff6054c0168d8d053e288a422c11318d91156089805f000e2ee40498a3705ce2e1c0498a37012a2b4403a884517da211c5988455090e2fca22ac70308a921162ef8bd3084e17c21dcd16503250a6e11a829a8227211417982ef0772044c02f8075000e02549e5884714121c1c22a4847a4ae05fa422c3b9175a0bc4534416b94824972089c05f02260ee417882ef14e629042ef8a6b00ea05ac04a89f482d710943828e9102a64042089c05f000e16ac1dc925d0bbe1e54089854f084a02542f893ca822702549e5925d0bbe1e5403a85c7176e28a4382842b02264cd41a28844822728a406e823908561c14487890b05362f9c7338569102e20743f485c50fb2044c04e93271d2205c40b5816d02a24a3a1dcc09300bd0cae0ff886e838705bc6a34195895612940e191e280bf017c2ef80070a82150c29b828f0656017c00385430a6e0a3c1388195108e0ee4618826b1fba36a41768dc3180e12245014dc380be177c42383b9032a36a41768fdd000e150c29b828f04e230c4168826b0a82142c6e191471405370e1768aa30e062a346114da9908e31b26d3c3e708fa47fa618ca5b05da30c26cbc7092671340e5898ab924722c42660cc8515de320c3808c22990305bc56bc14d15ad309e9148b68908f065402f80070a8614dc1478271058e0bbc1788847184e0d2c2439332984f001c02f85df0a8614dc1478195108e0bbc1788271149e0b442a0850b200e1bfc13583e7228e47fc4fa847d22aa29cc2fb8c23846a4cfa423c05f000e150c29b828f0bbe1504195884697cf1c1427b4be3846a2ba259dc70509dd2b6e660900895af08a4916818e908f065402f80070a8614dc147827305aa0b4429f86e30dda1b6c3748847048a49cc0cf81a710e62b5c05385130a2203248f94ad785de31945a7815514473e5c1568f8a8bf31bfc2fc4847800e14dc02f8543079b1dfc147419580be001c2a18537051e09c413583b9079a28dc5dc8b9b046e06541a58ad102de4e8c7eb93e90325065651b8bb9046e150c29b828f04e22e6c1358bf30e061dfc1ca87c10f524d240ca477f84e20d321e6c05f000e150c29b828f0bbe1504195805f000e150c29b828f04e20ee49f785410a164cd41e682f30dfe0b4413585df228e0f9c4f691ff267a1eac40f823322aa11f42fb84f714690f3602f80070a8614dc14782710a82142c1e6468589124f2a1e6c2d104d6177c8a383e723fe11f414c43b980be001c2ef85430a6e0a3c2a0832b0a8614dc14782d504e2481c1a64299976e2b0c11a829886570f9c24191fe85332b0c5db8b8f175e2eec3828425267d017e02f80979482497451b8081a3822ee202fc50d0a16178451180eb000e15042a18537051e020404b805f07ce048c1e683cb047e09e41a2829928220cac1708c2716861a14611432b990a31f43428b5485330b9417791b71676302204bc0eb024608fc04b8ad117da2cc41f383cd079609e45f183450d0a2fca04bc26b0efe1c141f383cd079609e41a28e27012e3bac1748e62812f025c17492f6812f2c943428bb2810303ac3778343048a2f9c93940078a26025c049800680bf2b6c17282ef15ad001e1dc8513000e017c15682bb012e03e4131850f0b020a3c135832b01d20b441388ee51e8a00d40408737106e0a641248347108d0a6615d8263051e0ab4168906b1e8a09c40748529053209141a6940d0caa15c214cc50f0dde1bb414c905f06323e5402681ed1b2d0cae289800704c6160414783b900be0ab415d80970a1a142c2f0832b24e2047c69e906b20ca17dc56dcaef05c22b6a617c12904490ee6289800700be0ab415d809704c6143c0c380930b020a3c61780e905a209c47a283b90492211e14c884726c90ee6289800700be0aec13180970126160414782ad185e0b447a2827101d2061c2868dc30a960ee4091823f01a6008c0af926e985f144c0038263012e024c2c0828f0a1a142c37185e11902047a614c0430769211e026939c908b3a44946816f02a630ba195c50d0a161784124833d0dde0a048b5429b8e0a211427b405f8a26025c00382630a1a142c04985810536017c568834b068e49c45f9832b0bc1017e28980970126288c14d8bed000e098c2c0828f04d608d402f8349068a2ee45cd8709072a1f043d4934909062f8a02fc513012e024c14d8187000e098c2c0828f00be0e440498d0280bf0a6c5f98bb900be0cf4614429b8a26025c0498a231b520a6c6d3834b108e2b3a731c34304e22af26d3c513012e024c2c08529000e03e414d8e631d8a36a43838263051e09ac51193ab159e2fbc1a1848517323bec5f0429b9b52144c0038263012e024c2c0828f04d6288c14d834504661c1c1ca87c10f521d444238b9902de0ca418c8b68908f0e449d58425108e3eaa14dcda904660ba4289800704c6025c0498581051e09ac5118da71d8a4eac5f78b8504e20a6c5cc4da78a26001c01a809701f214a413287730e6a01f4031805d1b521c1c174826301261604147826b1446171c6d38bef170a177c1388bd117324cf48aa87ab0bee) (ReplayFast.packedGroup 6 0x1c2bc85d31e851d963d887648af33cd400385d50af23d9c822cad905c22ba27b8c093135915e602f80070ba63dc42bc86030a8615040e649ad823e26b47a280110036402611f80d2839b024c24181cd051d3dc67b38f35000e17547b88c1505c231aa7b8cf671e6a001c7b882e118de2af46324f718baa306455e8c1086b71a041ad4f678db6017c00382490baa15f419e86030a86024c7a2c12301ce26b25dcc853109a2ee27a1c6030a8615040498da69e6b3cd402f80070ba615ec78c85430a82024c1f3828f23fe120c5e448778dee21dc91e4f3580be001c2e9857b1e32150c2a080931b4e2b145e28abd177d3c662bd86029b4f369c14740719e8a01c255ec2351d121b3472c405f957a017c00385d514562e1e53482e11485291653982e114892af602f80070baa2af45bfc2ed05c6301255ec05f000e17543534a9b89964952353cbad05ce2df22b4cbaf05ce2dfa21dcabd05ce2b0a1aacbb705ce2e1202fc0070afa143c28685690c0616ac29f85430b720d2402f833d25b6490421d8a0514720d5454c443ba48212bc21d86a7140e2a6c1aad04d06a91a9e37b86a710ce214c32c932d0c7a295e23e8a56887728ec51286f70c7a10ea02fca851456175402f836d054a0cf41888a4314c22e1c528405f950227dc509805f150d343e687865897ff0d841524bd38c7a4d9a5a0c33d0cb218f44f845698ad20b8c003857d0baa2d0408786030b5616e41a4833d18322b642ea85d31e32171c5e9836d1a5e2ffa607c4df09e92ffe6078c1b17fe2fe460984e30dee18f427a4bd3967a306c0a68bd303213c6660a8427181d2d062b482e3000e17545a08ad888771a9c21d886696833cd42b482e3000e15f42ea850f16820db419e83111ece30525a0cf350ad20b8c00385d501a22d0405e8b3c9683001c2ea8f1916824b6c6b08f6a9e33053478c4f358ad2001c79a82e30baa0d2460c4f358ad20b8c00385d5067a502c5fc4efb8e0213da2b4cefb000e174c2b481091ec23d0c56280070afa180c2dc85410a8614fc1c385291e6a174c2e380d106da07cc96d833d20113cd679a83011ebd3d862138bbc9d6b4d9c75a4569958a3bec1c380070afa15a41a4833d1ec2143c1b683111ee23d9c5f74f7186e60db42e985c71ee240267b18bf09ee3143c1b683111ecf180c96d853f0a8607c47134f638dee2f445d38b9909c61a0417f816f25d13d865e4940b172115a659380070ad23d0c2be8f611ec53c660b08f189ec72f2c2dc86029ec3053411886f71a322f1423e8bc08ad315a47a1c34917913ce690a84f08ad31c042b4432b897e08c4380832b020a4aca77dc0070baa2df2195c14d0e020cac9e64ee183060cea02fc2290dee130496493a8800f017c1a380069d8b214c9e04007800e2bec02f8ec51dc20bc402f8347000e27da770c05f068e001c5624de59daa4a1a698c14d1a610d560a983549a63054c5b643559f160ae4790400780be0d5451e800699db1b0496d45f9829a488a1aacee100be001c77d8355069214dc2a185f9178e21be54182e3182d17e6487859310de502c0a085f700ea4a246f2435586aa17e46594cd78c7a0e142e3836d06e6316c67682ff0d021bdc648d2e71a8d17e602f8349000e017c7708efb0bbe0d542fc8c4902de3244050c373014132465498aa909ba30b65b9814d01fa465462f836f19e117e654185ab19220db41b985f9021e109c61f8cd702de2f4c99745f98e0208d4a0584f7185a312c2fc8818992314245c6c42719211426380940b0ad22d2a1aac5df0a120d52496c5c706da0dcc5318b8d154d14264968ee10a110d562ef892d00be001c1a48efb1dc216ac2e38bef17322f4437f863d09c60d541b68373174e2fc45c6c68126ce4a0a1aaca350462177c2d5852906a924b602f80070a6e0d2477d8ee10a8616ac382892905e224b42fb8a93084a294c0a0928b22a924b6003805f108a3bec770800700be0d242d5892905e208d410245f9909a17e2494c705030e48cc772860f846a502c27b8a25103221342b48b2106da0dcc5c68b9f0bf31a043504569846a13dc40c8759029a4f3474881ff020a0742284c2f1150113d61c2934086ab171c5f78b99125a24a45e88a35165e053406e842909c618f40b783850dfe063c2fc80770e9a15a43d287e90e56209c6a3840f06aa06cc3078508840b1c142e38205143e3ce452e429ba3d213d2102c7052816283452984f70536053440b8819279a3a443f48759040a07fc0b8841103a200c46984ee588563b9279cc16f279d3c1e6058bf29df70cf402f4eeb9fca0abc79a4ee5884a28b2770c05f1d8b0924049936096932daca058b489cc72e54a058bd89917322c8134e2799b64052698c06326ea34c403e4dc3a6123b826d4cdc305c62fec6d48c009b87296c5328da982de501a5e9c6f70e9e1d4c426885717731a843668658970f0a4c17f9060968728741718b428b27164c55dc2e505e2292251ed16325b5243e8da890b85ca0bc451e486f90de0bc41758b8490df29141728a348fbb1f749d0414182de1bfc0a0932f0bee211e3a98857241d21161b9817e88ab061c0a68aba853f054c51141138496458c27e405f8226017c22a8093012a0a7c3efca0305da2bba14fc45500be024c0898075053e0d142418487100e31b417687df15450a7e22a805f0126)) (q (ReplayFast.packedGroup 6 0x213c40287a51a8e0bf43128435268a28c42148bce8d8f1bfc99585c70af20e1431e86c70f2b1e54118865a8f2b18f432d815304521964504885106da1e7453c8a268ef3214c99646c7945e2f3448d891f09c601dc5ef837306de2cac2fc80fd174915e69958a25172e2e54118863b0cb5125e37f932b0bb217742bc8231092e18f448e865b82a6343a24bc903120a475214cc47d00b90506311833a80bb01740038141176e0a642458345159e125c5cc454f829a135224bc16f046617742ec892109062f8424b818f02a62f6224bc63f02de1b8c374874d0ea21e943ff87c1065a11a491e82fd086a2fc431386248533050402e8bb70a9e024c0748299240e2b3a14cc2990783061c24642f584e20cec8e683090ed50a660a08bd90dd2001c2ee85d9124201745db854f05322e640b78233012603a4383812327ba053c26a4299812609c40c191cd06760c243b5811e82830174003814105ea0a6432d84970ef2122c2ec85dd11822b2c1a28abf04762f9c40d88230f8e0f04363477989162b0a32dc48b27950f06313885b15a90bd60a0805d05320bd41e0849781d2177c2128093240e2b1a1e0d3ab17590bd62ef93350f2a4f2c1a193ef0c7a109438282f504764e945f342f5870a109438284dd0dc6171c5148bb304720374733817317ce0fa440d88171006209c3958469035e125c21a84ad17690a660a085df053210942428ac6853301740a0848527562b0a0a0c05d02820d1417a932b0e0a177c1e080e9053210940498123047e2ca45c48bcc85331c14995823505310f061a2932b046a177c3ca84250e0a0a669e693ab05310bd624181408533054c5d841418e0a01742ef83c1028217dc2128baf17aa2e4c90793a710b1050602e8299046a2f9c40d8853078201742ef82c70282502c9f74299a7562eea0a0c0f90be2061c38282f5171e0a643c98141241e44ec6dc43c184e201742ec86e90782196c049933b023d196e2ef93350f2a10949d5823517ce206c4298705265a2eca1e0c2710bb217742ef80070dd2060c19d83c1012611ac6b983d9051e183e8e3811e88d709841d686230a4d0f0611a8795084a2f9c40b87e907824eac51443c184c20bcc3ec8911077a149c3118d72877f28e4a058a2480bb0d245e2865b0bbe24a419e834707220b1c2e384dd0e0a01745f28ad317aa2e740b88235070a18fc27b881b102e200c3d4882708d211ac21a83c1077e183c3bc93488c1f137437185c701ba399c39583e9092e06bc2568be880bb1c1432d85df12520cf41a38391058e171c30780f905ea1e4c3cc913b0e6a303411a932b251a4f34019807d00ba018c0308ef88c1f1c1432d85df12520cf41a3860f09ba1b8c2e38ac7157e27b4565838502e618f411c80dd09ee399c40d881707d2200c413872b08d2125c0d78435095a2b32307c65b0bbe24a419e940b0e0a08d427b881b10a62e5c31d865d0bde183a32dc4830cb60cf42ef8929068e2b4c5f78b9d0e0a05bc5ee8b1f846a4f1a32dc5df1252195432d492992522f442149277146924a6212842b24ee28b232dc6ff067a0d1c2ef85c71252196c5678bd1173205bc31e8bd902a6196458f88568cb724a437f833d068e0e442ef82c70b8e30245638abf1592196c40b87e90fb20bd43c9913b1e31302693b86ff046a13dc40b87e912520cf42ef940b144a1f645c949298dfe0cf42318347058e1f744948acf1d862e62494c463058e1f7437f833d08c60d1c1c885df058e171c49480f905ea1e4c390913b181230365638f19157d302661182351df62e5440d815310a615ec9ba8e9092530cf42ea85df0dfe0d1c4948abf159218f49d2865a925308d477d881b10a615ec2f78928918322fc4608526925f24cc49a8526924324ac4978526923b247449085268d8f18fc0b986e30dd2200c3d486c6971308d40a7921523dd29de12f825d239929162fc8ac902aa2aba363c46925be10d417e86248cbf185c318465b97ce2cec8f78235097a2abc1b98ad48af7197c363865a8af32224442852680bf16fc003c0070af6001c2ea857917120bb402f8f7114ee12245224b89800e2e242bdc5d30af6017a5c4ca771ee2017c00385d509120d525bdca3905ce2e221aac355146915e602f80070ba615ec5bd41b78af206da5bdc0070baa3dc453b8b7b1812122402f4c09948a0b8c6044b7b9ee2017c9f68a77a0d62dec02f80070baa29dc170834b183129de02f80070ba615ec8358b7b1ee2017c00385d5181a0b8c1a58a76981b0d2c606506b80be001c2e9857b20d62dec02f80070baa433c173848b1471433e2458b88a0d72dec7b8805f09162eea830c1bf03e92dee02f80070ba615ec5bd906b20c1433607b8224a0d73dc4831c2e305c229a2830cb7b1ee22eb41738a2a96f7017c00385d30af62dea78cc7010c7a196442b884f103e1fbc3d284f703f607e420893a1065d15ee285857b1e3202442428541240e0f9c07383d0a0bf3b1440d4b7b800e3dc45bd85d514862e0e1768c0496f73dc402f80070baa2dec3e487c110a615342428b829d6b18f475a50478122047a7b8c34700bd3d9e40d881910a6213432c86cd23b13d867b08a2a9e8702b4153405f9ece017c00385d51e3216e45e58c1b05c231c279ac33d1ee115e615d857880bf001c2bd805e97a72f4c4304579a0ca0ab4809405f80be) (ReplayFast.packedGroup 6 0x10ec14b805b00ba0d142bc816f0f2a2e3a2bcc153046a2b542e98f61279a1c245d6430ba38e3d1202dc30b0912016a185cad50af20c2c5f78bdd0d0a2ccc5dd8793050a4eaa342cbbb097e47f2185cbc515aa15e45d68685061608ec38085d300ba1e5431e865910ae207c7b084f68f2b2ddc1738a248f27173c0038aae8d0b0d0c02d45f98472109c27b4579868e016a040c4c90d09016e5628bc90102016c2bc8ad5000e173c9ac84cd0b8617e23adc2c916f915e602e85790d4f1a9c51545f983e6180c2f8c3e5023d15e602d8ad5000e173c1b98aae8657145c28e85e082d708a40b5839483b30b9c480405b8102016c2fc81d9164a1c0c1198d1908fa2cb20ecc08100b60cac56a8579045217e49ac84af098e17c45d6870303b117c65d88bd70e0606cc95e83948af308a42fc8bad0e060e543e087c50ea21d7c0c7819103fe49140e8432b80b60df214bcbb117020b9c51741d98466153c1ca81ff0f8a1d7c8df41d5829e08cc261885b02d71f043e287510ebe075202dc16b06de17e419e805b16422c8c0d7c16f0c7a0bfc53c8edf0659016e040816b0bf22b5402d9359095e1b043018567051a047c05c81d90eb6214c2bd405b81020cf40b585f902c2017456a85cf06de0a942e880d1035e3e5c5be8f2105923e44140828304f209ec7698fcf00b63e2c0828794835f470c96d416b8102093456a85d30b9e0e440b5805d02c217e4317837b035e0d3c07c87831f2e0bec3c9914323963eec8c78f21023e0a5c14082c91f2106be040837b0c5e17e40b08ad500ba001c19e81af14122cd45908231077d06be6c18d870b9e1b8c3748229065615e451d8b8b17be2e7c06d816f031e1d343a787a50e561fec6a381af03660bf41b58beb0c4a0a9c05a84ab086a12bc230457984521bdc0b6847d0af10cae2e885cf065617c41dfc6f702db05bc31e8d0e81032b145e48bc501022b540b6830b80ba001c36d85870126183c4d6416d95a62b541df808115a605b45608bad15aa001c43a85250a4608fc37186e923fa12bc2c380930eaa047c09180c925964d2c1f3830b091a11b431248758ba2173c38082350dde1b8c37686e9123a054c68c892523ea21d41308ee1124524961d683a91ae6249256ac16b178d05b65608bad010217e411a80f90f921f043e287510f3e214c3af818f032207fc0b68075023e02e40e88b2b280a1e542bd4ad382d6001c5e38acf8b9e2aba488c6fb12212b0e10e8122958302040b5805d000e2f1c36d8abf8126161c08f91c71e692abe2e192668be3241448191f4865724dc49c8526810305ac02e832b06aa10ec2f8832b00ba020421dc43b13d928e65bd8bba8be328dc51485d31ec217c22b4c7790fb9020602e835502d602042e98569084e17c45d644059bba10149ba4a3182de18f46c74929884e502a195c32b06e60db44948ac315a524a6195836d06e605ac02e85c712522fb45c28acf17e2174c1c3833d1ec524a649489ed15922b545608239097a1a0497649298e020cf451843bf8d7a499a195c33d02d60cac5f98a3915a62f745f78b33173a174c11c814d097e05bc5ea84271e710cae19e805d065628d45c28acf165e2e6411880db070e0534494816f0d961bdc0c78bf10e9a1cac0d8836f174d0cae380832b155e2cac59082350f310cae380832b15922afc82f91ee86571c040b58b930ba63d84731832b077d2e4e5ed8b9b02de2e22594c6f7165105ae02e8fab02d60d1c5624b29845e243a0b5c05d02d63eaa55ec1b1237d247e37786ed023603240f080c72299244611a8153097a04320b5c34912221b6c0b5824900ba247c28b85e30a3a17840758b29157a13f40f98120957b2ca40b5824906da0dcc02e891f0a2e178c28e85e10dde171c19e862f157a0c3c09d81b916dd2ca60b5824900ba247c28b85e30a3a17840758187000e048c2c981610bf20f947e04acd846a3a2248fc05d123e3eaa565c23502de1bfca05814d0bee211c0c7491f9792247c565836d0dfe2e440b7863d0cb2213c3d28d4705fe2e8a565c0070bc6164c0c386310bf205847e885f31f892b1e2cb85bc957b2af4561cbef17ba2fdc5d586811cb12af637f8a31170a2e9c5cc8bf1070e0bfc340816f0c7a39046484a31846a28c45ef8799173d28c626e8abd172a3ad45d2492997b22cbc24b8b98923f0cf4488491b8b4234f2488c05d1f5507560ea818e921f13047b3921e904b4d9c34087ff90c21a8a3cac03522e237722c9c5970b7d0bae2ed882482d701742f1816b0692017417585e302d60d1c95585930dfe0cf4487816f0c7a1e52175cb8105d628ba3ccc16f0c7a196a363c857109e1fbc3d284110fba0cba02ec5d500ba2f1a0a0c183028235ca14cc019004e034a02ec05d090e0a62342c4471a390a6602e886b053104ce07486ef0dda04cc0f68d8d22f1125e0b7863d0452196a14cc05d05321a142ef8347067a2b1c56989ed157e1bfc21480dd08fa2b2c56481730c7a177c56386e30b8e196442b884f100a1fbc3d28469081e4d2421a843707d209ac566812909590a6624b839105e64cd414c8a310d8e4da22a7c2330a9d1b1e31d817104661c1c32d44978532125c99a8bb30c7605c451482310dfe196c9b44497830e01742ea85df000e1b8c36d86e9067a093499593890dfe125c36385f709fa35842bc920f10ae))) (q (q (ReplayFast.packedGroup 6 0xd540ed44f5829e12e40b5435580b617541aa82ed04661c0c54b847d0b1a2a721aac5d518d9076e64182ed154504ce099805b01420204177886b18d504ce02d93fb010317540ed8afb06aa0dcc3178007010220542ea8ac703b6176402d84f5163a04cc2d686c689eb016c1aa837301020db40ed80a10bbe171c94884f48d8f40a415682b924de3dd227ac6ff160a2c5c57284e3067a16b434086c715bd02061aa81db0142001c3cc836d06e617542ef86e30b8e237c46e8b19160e2c4c58d8ae723aa138c37b8681067a2b8431e84f525d62c440408b0c8f330d541b6837303b6177c02d85c705e228144fc8a0713e60cf437f84e30b5a1a044f886c797a61a821aac3550d8e016c05081db06de21ac58a8ab716122b9419e815503622b7c53c82ff0f421e6c3af87a50f5e351c1ac81f9055e0742363c05b0142076c1aa8007102a1754563886b156e2c240aa86c686ab076c2ea805b06aa2ae4501822b017a0cf4570879906de2b9c58581b102aa29e4a0781d08f3317541aa81db00b6280c55c80bd000e2b1c55c805b1616058431781551e42471c363435583b6016c00382f1140a27ac19e86ff13e20d541b789f313f6055453c87a316810d562ea8ac7140e16b44f589fb02c218bc0aa8fd083b7076c3cc8354902b471c14391788f33076c0508799102a4a444414133848204ca441ca7701d209041b683730b8e27846778c5d067a1be43408c4725d63394049891e902b001c2ea8373158e0db402d82f1155a299c19e85ad14ba0bfc54c862f02a643149778fd08f3349dc02d82f103b6001c50f833d14ba1e641b78a67100f06c43a7c2ff029a05bc114818f19021d3c15c879d06351e6650f814d0baa2b1c55685ad02c218bc7e841db8142076c3cc8815252202840ed8799102a17542e3836d06e60cf440381531939201e23e88071106223c1188a6515562a7434086f725d5223e0c7816d0e9e1bdc3ce8a7918c1220e52d8c4b188608c437b8d18902b17542ef8cd109c6205419e8c44902b05bc66b47998f3221ac05085d503b632ca3ccc1db0baa177c02d8007067a1e641b78d3102c2164c0688c3902de21d440a8a1d16da08c444148158452220c40a487585760ae478f4815952e316466284e301f91e660ed85d509f7001c563805b1a62058431786c71fa2471c27d47258baa32ca363c1610c5e17067c582bb1fa115e60a68fc083b749dc2ea805b067a0bc405085df000e171c0ed837306da2b1c2bc82f10b8218f4178862f150e1bfc2d68eb90cb2213c9b38a608b831bfc52f8a4d0b5a1a04350886710a64cb452b457986e61bfc5478a59154e138c31e85ad1259076e19e80a10af20cf402d85c10c7a1bfc17885d90bbe1b8c2e386c703b60dbc50b8a0f02a6502453c41db942a138c0b7863d070a1bfc1bd8a210cb2213c42887a5104e213499e832d0cfe398413582fd143212bc094836b03b602d420046c7845215a637f85688b831bfc02d82f1141a08a40a68d1914ad15e637f805b05e2296450d82290ad305340b64509809e454a208d18f09590d562ea8cb885eb0aec1568f9481430bd4050834c840b2e240ff8204814349dc05042f581420d542ec86e9012603a4091811f041a0bd2102c14f23ed028627684dd0baa177c02d8579040a10447ee8a931552312458c816f014230b2208c2050af213b42ea85df00b6104461888750e0213b42ea85df058e171c17682390b82330477d881b0ad21c92208c2050baa2a0c10285790baa177c2088ae1160e18f438084efa74a17e2208c2390baa177c02d8411084e043c61f863d02de1db2208c5d5281614241b98c4b00ba3102102c57909da17542ef805b05e208145498a0514ba05bc11a8705279a054c54c42058e0a016c17882ef0af2177c16385c7040a27d4527889314d6225c11a816f102a109477d933f279a018440d881700661ea43bc87e900fa351c3ee84110e5e04ac06f42058e0a016c17885790bbe08144fc842513e218f41c285df13f2137437185c70d8e27f43bc87eb103620a427b84ef03f608bc257840f13d60fa4249837303b627fa363c9f10c7a177c4fc82c70b8e118c5a0868590ae207c27b81fb03f21b1a102c2350e0a0bc42ef8205084a2a243cc8a52840b08d417885df1df6502c40d8a5510a601742bd8a5f0bde0dcc10245798baa016c19e900d0dd20d5419e82710baa177c02d85790fbe175402d84ed0bbe1a1443aca750f2b2a349d54685846a1c0427685d50bbe016c2e386e905da1c942e083bd1df6206c4298141265a31f22bcc70105de0bc44fa8a6b046a109477d881b0f3e214c2bc932d14dd15e60c18a6d0676054c949435586aa024c0038a7723aa009c00c80e90246402408f443b8ace0a3a1aac5d50bbe016c00383550af24754342805b0baa177c21d468593d20bc445c443b8876255c45a88df125226ea21dc2f1111e228421d887c8af315e44f382f1116d15e62bc89b91162255449488dc8af30bc444f888d10f610ee212940a86ab1754374833d039a47541aa898105da22d21aac2ef05e222620e6c25f04ba0984986405d846a1bec25e921f1032213440d879f02a64ea415d831e80b70174245805a80bb001c02d8ad5039a10ec02e805b0692121c1aa443b800e016c56a843b039b174c2c280930c06047c96591c7039910ee02e805b0692) (ReplayFast.packedGroup 6 0xf423d0c61906251e66075841c8f2b018c432479380de0b0a3c2c23b045e08d455946bb8a161aea3c1c79d0f7d1de61068ac28edb2bb41148b528aaf155c2ae828e8e4b31b4635842518c51aee28685e08d3714c48f042c38dde1b8c37686db05851a162cf84008c1f029c052822489f71bbc37682d105a630ba277c6ef0dda1b1c7a1915c881f004400980f6877f1684153430b85fe4b7a102c3e7090a0f42040c0b10449017602e848900b6020402e8347040a29042ef830b05de1e540ed430b80b6020402e8347040a29041a185df058e0c2c178900714d6293c539863d070a1094271870105e21b8c2e383bf0ef21fac40d882917ce2cec0fd822f095e103c50883e90926495453843bf8c7a109438085c70d0a1962185c05b010201741a3820514820d0c6428c83186229d431e87010bbe13bc63a42c39f0a09e2102c05d0586081402d82ef05c2020460b4205840a0174161c0e9011e481a102c2c3040a0172161c05d0102016c172834718d903f631d88248103017404085d500b603f416182ed14850b0e2ea8205868e301207ec3470f41020602e85d5048a1b6c00383430615017602d805d010203f456c82e515f503f6040805d01fa411402d40fd8db6001c0408abf01f905ae10592c68267167c8c7405d8266081402e82c306e6016c0b582e118d90b0e102805b02d60b8409982c3077e32145aa8c7906aa320a1dfc2c300ba0814099805b067a1a6c1b78b731892201c62f42c38266081402d816b05c231b4040805d0db603f41b786c7000e0814099816100b6092c69883bf09fa470c511405d840a016c0b582e1026631b4102813300b613ec1618ceb19e2017466f44fb8db613ec39280fc89f7081409984fa88d700ac014830d23e910462e785c2840b081402d816b05c203f404080070db6161c1df8f3518dd0816208879301fa08141b980070126161c1df811f0c060a3c965825d22420f9c24683a90c1d1046208879301fa001c1df846b26b212340498587023e0a3c30192cb04ba44841f382990c1f11b435e8d1488d7001c07e83bf08221e4c235848d0126161c08f828f0c06445c12e91210d760f9c14c846d1a2911ae00380fd077e174c0498587023e445c6d3441181fa1db49ac87930d82499a14fc25f04c225ec97a895a82d704cc0408c17102a03f40b582490b9e020402d80070eda4d643c18d6108220dcc0b083bf08d60a7c59f446b9822016c0a78a22882303f40b5876d26b202042e785d10ba6016c00386e30b8609243c183bf00e207cc26b85c306f6505c1df836b00e211ac20843bf850e183a0b5c08118321e4c07e808102d60efc59e820518290efe602816b0b9e174c3718b3d182247f42588c1301261e1454d4205899a4d620b5cc05040a1c0c60a9359095e05ac0a78c10840b1c0c1028c1081fb03f402d83bf05c627da1dfc08115b203f607e80810f460efc02d8799010203f43d183bf102b020460c47a380b629042e78007155e290207ec08100b603f43d18b830f46020452147a380b603f483147a1a0c6016a2bcc52d23c103f609980810af23c1c3d08a490ba630742718373168a053419e8bfd02de03f41b78c028f4315e402d879985c62a122bcc3bf06e61db4040836f00b604cc2bc8ced24cd15e65a1833d045205346d487ab0f4e1d7c3d8857905c6299452d829303620bfc1ac45799802291c0d880bd03a10efe0038acf067a016c2bc82e3026602045558a5b0c7a0efc9ff8b43109e0db43d28da8877f053411483be8edb02043b686db04921e8c34d476d8d36174c161805b0f320b8c3b68a8f09c6038c1b9805b05c6286c114838706de298c14981b1067a29640b782ff04121edc1ac476d85860dcc02d879905c60cf450982e30eda294234dc2c306e6016c3cc813306de1a6c5b88c5b067a0a4c0d88c4505fe070c9a183588d370dbc1b9833d0d351db6380863d0f411a6e38082350d3618f40b7865b16da201c62c469b96960d5462042c38d3602043cc82c30eda1b6c12487a3800e0cf4185c0930b0e0c2c08f47a1829a08a432c8d0f10ae21440ff875f0f3a074415c831e8f0b463c08f476d80b60b8c540469b858604cc65942c38f421e640998081000e2b3c38084dd00b60e1c2e387a305860db419e8cbb0b8e30e438084dd0c7a3b14414868118a10b0e380823509ba0e1c5ba833d169618f40b78ec502da19643b68785103620a44278075243e1a6c3d2811f267a070c05c82c906320b0a3d1c05b05c60e1c2e38a1d15560db4532833d0d0236a49008a5a8f430d543808235121e32823ccc081182a15e41b98081167a02041aa8c108e9f3ddc1588f888af302040998793182d0d5638082048267016c0408c250266020402d82e506e60dbc1aa8b4518060cf40d8874f17f90d56099808100b6178c0038593067a1bfc1b7837305ca0d5459b8b390c7a05bc17f91891a8d0d561b9814d04521bfc172816117f205bc2bc818f0ace211a099c35500b60b9404081328e4b092c049922509f90d56040805b05ca306c003805b0bc62b1c17285ad0102016c003862f18220d541b686c720de0ab41579029238e3dd2363c5a105490d560b081531fa104ce1778c0481430bc41728a428103016c2ea80a101020d540998aef16260bb44358a0286ab0d54435813301421c921aac133010202842ea805b1fba)) (q (ReplayFast.packedGroup 6 0xfe44cd8af9196a1fcc30b87db0a4d1fce6b98a8d186e12bc0b68659029e21445af884d1ba61a8c65b47f1890618ba3b0c4c30ec2247a3f1c14f1a1d1f6e2a2853907ce01d420943cf8bb60f3c21047338da6137c0fe82070d96137423e848509062c3c32d8ce8882b085c20a84ac8d27106c20e86e90d1f087423d461589c213746524611838e49fa29dc68f0d26149a222c4e109ba138c2438cca885f03ac21040b38166100a216c4dd19350fce23e83d0878b14542df43c38fe61f8a145c13702c504e62708c9680d302ac0164003800604e40348eb2800704e475987f10e420f0c739800307a6397209cc28b1a42138c26e81390fb61fd45c2842e82730a2c69080031cba138c27081388517000c72e828b07c63aca145c28b0fe21c840018e5d07860f5c73943c389c613841e1428b80d20f94759406989ba138c1e240038006361c02080690e760ecc6dd852d05123aca034c4e309c213743e587cd0e421fcc21680691d660f641f2828a82730f5409c43c5885a01a62fb8e1e8007000c72e805509c613740348eb9077614ec75985ed085a1fc439084e107c20f4c69093751ce50a2e69081399ce6018c1e2406980064f9472e40058eea3772001ce1f000636ec29a84e309ba1cec00287cd0fe610bc1788300800b138c26e86148007138c26f84e109ba096c0298b891a9a0a2c759852d0e66348470f85f7085a1fc43f9872122921fdc3e683b30006001400483f31ce63a0c1d48069015600b409c81371d463904308844485170a2c3998d2097131ccc690803d09c6137470f8109085e1fcc14587cd25ae3aca399c03709c613745c2873300fa01846ef842f0fe61f346e3827f1d651cce27184dd0e661fd42174b85821e387a5c1c03100f92e0611d8d9696f71b1c6f7914a96eb131c96d4b73849249e25aac6270c520baa323c38d0c8e1bca5a9c6370dd20cbc13582dc95471754556474b8e2e48dc3a5916d225e46bc6948aa3257d2d2e05a8ea0968b001c8974b419dd60ae41568f46967b005469a4b39802e00940674b37a23209e259ac36926152cce2ea915716472c8c16c4b2f8c3a0c4230fc50f0ca5186e30f861b0de52cb638c927c964b3d947b78f5f1a4e3db2591c0ed0551185639d861508592c867d8831921650bde9ef82f68f9f1bdc34092a1225a1a8a219c4330c2b1fd43e746138c2a184c3794b1d845602f40eb4b1b8d1a0daa58bc23705da0e5a166c0e30599190e11d8b088c83190c3208526962b161c94d4b1185e6490a586c5d316171c5c3034b098c76307a583d22924852bb63828aec960b1c2c3614aed847210ac27b4ae78d8207d23a5c0e90e95157e2af86f295cb115c88442df84ba0b7a570c237072d2b7e25b8437220d2b5611b8980822308dc92c811095a7185c2264acfa0fa426c22e8f9e952f2a5c56782f305da2f6a54bca9714d92aa655482ed17e52a5e54b82ef145d2b3e5d8901118f12b0e5dd9007190929d653a90aa9583117483f41fb8d0207ea55fc50b1a752ade25b90d8955f4204851845b1f451eb637e93bb247908062cc85bc83f307e40fb87ac83f70b8414987070b962abc16581fb04024c72557c78b0f121ec43de835f03ee490a2beccab26aa1fbc3c845738ae615f48c94aad8b0a2aae3898606900312c44004a7180e229c2537c5a114dd295629a8a54943716ac50d4899846222620a0c65102812a9e2e69280954b16847534a9b8a6638a2324c68b153505f60be86489547011492b80d294e3449c533912905663d4a535ca6b14e23da41599012953b2ef45e28425178d2a664e789d5086e271a0c9c19324520e4a546c6e30dd211ec10a84a8949f293c7c54a759f5211748434a7194d64192278c70509e129be2ae91b094d729ac15a926294d73cac15b8fde94cf449c15a9128909711b40a245fba486212c2fd4a618a82164a52fcbdb17b210945e64a5d993a326c2128c8894af19ec1f34a558a6214b48124a538a5e14cc29a90da949f116c80e4a4d856a3e4a524cf9d1f463e6c6938fa0948f00546ac4a439de63b5c15a8ee69447427c15a9054877f0b441df473190aa00dc3984a2180c6018481648838c46220a50fc03f1d9928762c882b701364abc0614a1b8a6246aa50cc06300c240fa50ace4705763da415c8e4694233fb415f8f4c941f01c402d4a0da0a20ad47f349f19fd20ad4829476d93e21db23c2c4b519311db63c2876c93031c0c4c08396941304f42274a07802e00940694a05847608cc46c4a038a6a0c022fdc7070bf527f6382922a89e3392c27849f984761c2492349f3923a1232181c2b3060527c63c28233045a2ada4f4c7071fad24b65528cb8923b156c774479f8f3e29e23dcc92d10b51eb648e8d468dab0e0c31e82ff0daa1eb43dc89e19a8e07fc1ae49ad897a4bb24c0c83d0af524b641e93fe80ef18ec0b8807692533fec6b9426f80ca09ba492d1970bf1247e261924c923b4e7c3d3490f879611ea480c4c924a922e63e087c50ea21d7c41248a1866e0a3a2abc28f0aae1e4a44cc23304522842427c84f27fd225e3ee904e912708e477d488f812a0a3a225c44b09191e4e37786ed0f26482c13c48838286114a432cc69086e319a423c42b18d920a640f85f8904b08a40a693be902b12940e443958e0e0e52403c28106751fae3818394865305bc19447a38ab6) (q (ReplayFast.packedGroup 6 0x2e4e2cb859d247d2e3e51b91e717d92b0e970868515852e2e59a839d0de52b0e8a782d894ab185c2294a5394a62954800852b1ffd189e31386290a4d2aa65618aa9200e4cc25c4c03d07652e1666792a51d0d2dee0d1904c96ef1c4c0fe4aa18b3a2a825b3c04107652c8607580e508012c4601e8b0f8a5a154c8a04b098c0601742e18b038e1a181a576cd2901a52b9e36c86e90c0d2a866ab82a5015a0b72548cf31039e3e1a1dcc17107724d42546c5d30f45289607482dc93c31c34904491f8ca23b82465d07906323ea231cc6391b8d22ce59090028f031e046c248afa1623d5415b905a909f0bfc979934325bd126e2d1849b080520e613882dc906305bc6b581c28feb0a8c0778b7a8fe713a495647e382c229d22fdc2f3085217ea3edc06300fb155403e8d69261d1e7e1c2816f0ec51cce57c80e181c22bc208ac2e301b60452397c5c700ba0b2a040c2a3015a020238ac5d7085d1b464418d728d9725d44b9802c8d63232c464802c8d1f064411992c48c8b08cc58445bb8b0a180a2c5c5210a26170a1fbd2d301810e8e2969026862f147c28885ba85bf097c16f4305871e1c5c2ea86f285d30e341c782ff16ed09662998ead15350846108868f1c0a1914174838b071e0fdc152851d071a0a8c01183171c46096472b8dd51a6e0af48ed8e490746162c03382550dde1b7c72986010aa6362c2958b9b17520c1441c42118716381412c8e5707ee375469b868f0c8a0b9c1c782a50a3a0e341518023062e388c15e822104220a3408d8a2705fe2892322c3891c0a096472b83f71baa34dc15e838d171e0e2c5d0838f054a14741518023062e1912347ce0504b2395c1fb8dd51a6e0af41c78b7c87ef096472b8e051bd20fdc158838d071e2ddc1c58b7922ce191617f8e228b6b0e2c108821907124ec41bb8375270e2b9a12cc2591cb50fde03382c91bd10fb611982371401030e2c885b4817f2d6465084c11935000605f8d1700020a1c6d740bf800236bc06180bf00660fdc03a864500f60fd474586ed04461b7410984e709d6385430381230bee043c54888af116601f4550872f0e6e1c7c41b83ed1ade1ac473d40c380020a246d74001818601ec29780011d1617dc70a40c38d960f7c728400181861b2c7288d1b1cf61a3c1fa856b105e20dc390877504ca37740008d1707ae39a441884091d151b2e29a868f0601030e0618d170d9639449b78eaa8d97030c68b8d4300761a3c29a82650ee61f4c6ff8eab276a3a6422d83e500191ac69d78ea886074b5442a40c39a8600ec3478e15020a0c0c73d809d01860fdc66c430389ce13ac9f38df5060614cc9d68ea887ef13a4275806100c60fda347c68f0d6235f475546b19bea0ab470a404d809a38aa347cea905763852322c12d025638d49e88e988bbb1bf442d87c117721efa2edcfad08b642fa23fc2ff0c7a1a0423f884e89331c6430041f985fe07e223fc7a50f5e278223cc79f0f651126260822f25d9111657691851621104e25b886286ff12e424c420782a608d40c74203871e177437941fda3ea181a09cc2492599000e27180030272137c1bf84e108fa3322001c44506fe000c0fe92570c5d07f6224844506fe04e436984e303fa081c36582030e1e13f41238b5715e232243f18c9284070dfc09c86d109c6080c0fe86cb09c2104a222c37f027211fc222444986fe04e436884e3040607f436584e10992131c209c47d091233345b38cbf0ec22c0a034c04500d10fe635e85c286ff04e427184dd191d04e600181390cda11e431881390db6138426e8645194a0dfc236842101e6104c20d83fb07f21124001899f08f2142c399437f89ba191400181390db21b6c33684e1194a12141bf44158a72180a1bfc37f0919104e347865508f204e436d80030da6137c0fe82070d96138426e85db19c20f2c2428421161e03ac32c8413153e105442c810f0c561f1c1cb871118fd176e34781390e1e176a347c1390d1e137c27084dd19c21c54671468f88fa04e400184df09ba19b4674447982721b6c36c80030c2e11e434787150e360dfc36984df03fa1b2c2708c7b1a4a338a347c4dd08f2137c09c86d90db6000c30b84e106fe338223cc64502721b5c36d80030c2e11e425482170842138426e83cb1949191609c80030c2b1c54387862e88f304e400186b10cda18ba216d299072d0dfe1e5868f084104e609c837f085910662398420827311f409c837f86fe11e420c92570c2a106400186bf06fe11e427e824725b6081c36584e118ce153c57a461589c22d6a20cc4190bb71954317800288f30dfc30a441989c2106426e837f194910661bf84e1090e32a21bfc37f083211f426f84dd090633a220cc37f08fa121436984df03fa081c36584dd0cb62c3a20ac5450a720f9c242807508262c3a1e7c53f0a7217fa1bfc47d079e10642ed846f08320f3c2ed841508360fe41d5864d0c8a1b8411084db0006184c075821709ba12a41bf848508f2266c293447980061b4c0fe82070d9613742a285390bfe0f9c98c807508262be220ac6e108f210522edc221043a136c37983cb08f6127c20d44198dd20f3c10e841908f611240018617075a03cc077847d0bae176c00184dd0e67266c293802d0a8a14e404683e6879f000c36986d103fa081c36584dd079e1ccc23e848509060f2c20e84210756) (ReplayFast.packedGroup 6 0x18ac4d3802b074e00641d6842301fa135c24e8681132e263c27a8ab70ffe057c2408992893b0d7c4d540fd86be03f434089aa884726ac261898e81fb179c0e5802700320eac1d6842301fa1b8425684e101a63742211c3ab075a1b5c27c84a481fb179c1af8383134e0ea41d583ad093a4b8c25684af0dc6138421189ab13121bdc27187cf0d460a44426923f127a173407e882d1ae6270a270c1b106be269c0158021004e00644d5898f113a1bdc115876109121ac224ec3a9075a085423d821909ce1814257849d0de6171c07ec35f134e26ac4c986f709c203f2302c20b09fa179e1af89bb0cfa0d7c27ac99f131e08bc4d689aa86bf0d7c1d68dd311de0d7c5db84af062e269c4c7899f0e0208bc8f788190eb22af21bfc47d13250d7e4cb89e50e1e495c1af92db09fa075c12389a70e0600ac01080270032263c47784f50d610d7e4f28997036a1a0c38789a7095e0dfc4d182991312179c49e80e30d822454149835f0f6a1e3c39786048bcf495c47780cd0e961c0c44e89051229172e23b865286ff263c4f2925711de27944cb89a70bce033437f84af036a1a0c26f838300560084013801907520eac1d685cb127a22a43dd886306fe264c47b8d730d261ac44a48989045228c2454c6ff07520eb42e5882b101718ec31e88a91325179e4d386ff13ca265c0da86830bce08b4257802b0042009c00c889d05e62b8449087c5029e1eec35888f706fd179e1c885e3095e27944cb8683134e00ac01080270032092c2f380b914ce49243e2875f0f76202c1bf814f11ee1ac2533d1bb2235179e11685e70eb21efc3f549e5932e148c0158511074e00641d6899f13b227940eb898f06e61344318816521b127968fe89d98962263a4eac3a7075213324e1c63d129126ee1d583ad095a37f42524975875a43f24b8c3a91f6d25361d483ab075a3ee47de84091f6524d611a93cc88470ea41d5842291ab1c0446a487d926a21f249fc4e109be272249cc3a9075a25346b989b0926b1d7446748bd8c2225c2224c44925da08d445e45fb8b9217ea211c0eb0845248695e8ae0923300ac010802700321ac2484c67f0dfa1a8a482c2ed017a36d247fc21b0de51c9e02185350e4e39f247bc3170902447a475c61109ad239e29888548b97172c2e4893d176626222aad1d100fd09be2aa826e822f08e438488e709ee20742e288e704720ea41d3858707ce01d44078299022e2c0c0ec9161127d045e4df893901ba0bb408b48e7884e0a644c448818b56299a3aec3a907561e6214cc3a90756222a0ebc02b0042009c00c86ca819b075c066829912e91d2e2ea874a8eaf23ac47f847f11cd1cae47b89d911fd0a6614c921c899b024c1f34317898e2eda0ebc0cd12ea148c28880270a3e0dcc0eb888906da0d24154862d246e48fc592805d1385075e0748027268e0a040f99178819b25d406681d70eae2cb4477831706e60d2449c893508fe0db448443178a22006489c83171766009c28f84cd06e20aa42df80cf0eb9133618b889d095e268c4cf913113550c5e44e84cd122a0c5c4d1872b05e22ecc4c48429213d1d5e0eb89750eae03323aeca6b133e46744d147578eae0cf41b988e68eaf144400c9139067a239c4828511004e147c0f9836d0552170c53841d792ea03343ae891503ae1c64288851f0b0e489a0ebc89d017a072c0138019019612bc5d985110a3e16f419e81d705e23d4c395c5ad1355075e05e81cb07560eb44dd895703ae2754308837a83af0e1406e84e3045606cc0eb87570e5605bc1a388de8ebb25d406681cb004e0064065875d13ca1444013851f003244e41b782a90b7e29c23aec89d110227945d985230a22147c28c891912622484214833d06920d1c482892f281623022fec75d0bf92796388851f06de1b044f24b3387520eb40b7817112a635cc4e648a99ae62522440c89d17662cb448a89a3017a131c11584af05e2265c4c481b301ba10a492f40cd819a22720aec4bf0962220444488a8819b25d40ae80cc964b1444013851f00320db40f682a90b7a44e4538891482bb22241b9834902b9270e1d383ab075a29d484b90ab214e12444e149e5a4120a0c599415d8a46144431580270a3e0e9c00c83ab075a033c2e1898f132e26ac48a84b7221e2c9415e90aa819b25d40138019019a05724ecc9d913c92ee6213842b1375276625a89d8976f0eac1d6938293fb17244fe415d976e2ee45db833d071e148c0158511004e147c1d3851900320ea42df85c30baa1c641a39139062605741b782a9166647741118349238a0a0c14086ad0de6194c2318dc319162b6c45993750aa214b47264bb993461c648b64bb7867a148c01585110032245447782f1017a44e418983471e923c9c18c815d1e2123de47b84bb0982274a47bc8fb096623da5dacbb5098613044e24bb591e612f447d44c9899222225d9c5df07520eac07a84229117174c20d4889837e4b8a0ecc1d911120b8444541d985da07625d7d2bb0e7e32aa4a7c3a9075a05bc0b8894f1ae627023ffc67f1bda1bdc40487fe975708f466a4ba9847a418235ac6f3093e2e9a355c6b50d561bca5d3c61b08a52e963568d9497430c444254b9f898208bc92d4b9d8d5a05fa155c5a506d20aaa5cdc5970b321bca5ccc60f21992c0e2ea8b02972f4754293859d05b52ae669881551571)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c5b440198042122c48c815f093a00640668707275608cc59984d502a6271200cc02109160084243802b003203f406688ad05e20762015c019019a10ac1bf88a302ba043200cc0cd02be00ac212801911b500ae0af83a907561e644db837f021a26bc25784b106be26ca00cc0cd004200ac00c842502c627140a98299081219d44b840fd804200ac00c837f022e12bc243848b02c6103407e89cd138204340a9841281fb103401080fd090e0eb41d58611074e0ea40b8837912da27140a9867b07ce01d421b819103ae1d341a087a50616254a21bc9e90199104e01086751f890de6206802106fe045c24584af019a04341bc921316751036010848b0a46144428f851911810de61d383a9265e103495b40fd8042121c1bf80cd004200ac1d3801907520eb407e89cd13a6122c4e2816311b6054c21b8fbd0cf60f9c7e3834900ea17dc2fa868f03ad03f608b84af06fe008429185110a3e0e9c28c83a90916043420683e700ea03f446888d311ae10dc33a8974821b03341d483ab084a10ac43e8379021a228c3cc89ae86f326c43ae88a4821b0334382823502e2054c086411786fe045c1afc3ad07562edc444861100420d241bc41178042148c01585110a3e146400c8413090e122c0b1835f022e27344e088d3139212c40a98fbe86bf033426f899e822f006401580210916058c24383a70752045c4e288d101fa01d452b4117819a0d7c21b89d311ae1c1408b435f874e0eb486590fb08ba3ef214cc021075619d47dd411782e22c7a07ec0cd0e0a4a347488153129d0336066802109160dfc22480fd12ae273c46f817306be11a207ec0cd0042122c24381d908d203f40108589074e0ea47fe84af07ce01d408b829883b30064015816300420e9c1d689c50cea47aa066c021019a2a8c24e80cd01fa076224ec02108d30d240eb40cd8042122c24389c713ba237c20988b508d203344a082e3126111a645a844912ae0dfc4e78173223a1c245d98bb9163d0576257815c88930d14010435f8042121c4e389dd02a6309c1cc40fd81fa008214cc15d1145045e14c82370e12045c1af8ffd097a26ba209c0210b122752206c5890041102e21b8e1286ff120c010435f81ba109c8d285f8862f02f41498f3c82bf121c01040fd8b0a2752010c02101fa23ba010c021030e0c5c11a89a70e02057c1d483ad131e053c2468d7302da252218bc15f133d009e01b85548043057c4d3802b0042009c00c898f133e127435889d9090a264c205863b062e227411c84f31036200c07e846911de07fc1af4317862e03f607e895f06e20dfa18bc021003200ac01386b1012203e44d38485132618ec205815f133e12744ec8701075a0eac07e895f0c220e9c1d488ef09a2235487390d31dfe206c031886d10a614b432b415f88fa0dfc92b840b062e262424488ef131e00ac010802700321ac40af814f12990c5e1bf849d24ae23bc0d9840b13260c5c49f89a700560084013801907520eac5d98799083a24f444e80d7070e08ac24486b102e23992205c40b131d0dfe4d5837f131e12dc24e437f8986148c288862b06fe269c74984490826132420686f709c60ea41d686a310c2202c41344c987524392261c67f093b03f41d583ad12be18444cb4481886e11a40ff91b888270ea41d583ad08261a4c4c44413931e0dfc29185110c560eb487e840b8986447a1bfc98f08161204205849d0a461444315841309920eb41bf9106899303f41d583ad0e562ed445e437f893a102c1bf85230a2218ac2708409082603f44d383ab075a115c27a89630c22132227ac3a90756106c02e90aa8827148c288862b00560e9c00c83ad09ea115c20990d889eb00ac00c83ad220e11742098fc889c30ea41d684f4881712741bf85230a2218ac1d483ab075a102c270824309fa1b6c20d8989081213d6874845721d513864cf840b135622241bf85230a2218ac4d383a907560eb425e90eb220e102426482990f321a4c54c84df88562272264c4c9086e26ca205c4c3081513264df89b7127226c46438485119d102e1bf80030a46144431589a707520eac1d689ab099e265c37b867f099210dc4c98d730d2625244c483850c7a102c80b44c98006269c1d483ab075a43a474f840913120a6434984891346264c48c88a9100a4d1224ec0fd07560eb424e85230a2218ac1d383a907560eb486390d5132e10dc4c486931325120607e83ab075a23ac4af437f8a46144431583a70756432407e83ab075a127429185110c560eb41d590f50902265c21b837e8903148c288862b07560eb487a8457099e1202261c0fd07560eb424ec61112bd12061d590f688930eac87944138912057a1afd2f9134d03f64d3849d0dee1a04291851106be18ac1c183a9075a112407e84c9131e265c26f84b709c235cc4c9863b15be104c40688090f7613e44298861115220ac32b869f1346171c2b385ab0bfd03f607e88ee8893127434080fd06be0d3c4d3848111f623cc5da842303ae1d5c19f84488903267c2408889093a269c1d483ad131e265c40089931ae6130a240c49d06be269c1d483ab075a263c4cf84cf1bce1b8427a8d731386120227ac49d131e267c21181d709c20cfc24644e1934e1274261c47f129112060158021004e00641d483ad08f605e456686b088471a0411d89ac81fb072c291851106be) (ReplayFast.packedGroup 6 0x149401480250a42118c1f483270cfa19fc4b4840123c6379a1f4c63b0c7e25bc1a08942864f07342e686fb09ba0e1c49241c7930e1a0437d84dd039a0e1c130825d0b9a0c9c3c8882b19560a4c1f48923123e0d240e343e98a4a144c290851b0c7618fc497834112050c9e37d8828864b073444f88ab110a224437d8681052632ac3c8878b103e1ec494a81f709ed0b7e16089a102ca0b7c45589f911290b7e0e682df064a27e44f189b506e225ac49582930afa32ac1f4878b0c921ec493089d0864b07344bb898506e2256c48682930afa32ac1f4878b0c921ec4930897a85bf073416f899b09ba1bec1928977064e25142e68632864b0e6491a87c50f7a12cc3f78789130e07349aa8aa719560b349c787e70e5a09ba16fc1cd070e0b7c4be89b50dfa138c2e68e3915c21f143de87bf0e8a1fbc3c4884d101e4d5465580750c8225ac20980cd125619f44e882b7104e4c0c24a83248c83096c12e93670c7a277c2c2828e85bf27e44b942c1839a0b0417082df05ce2432319c1cd070e098412e891f068a25e44c1863b232e224a16fc2e111090b060b281cd06da0dcc1a38349067a071c17188ab10f622dca05888c838f24dc16f890282cb26840e3816504be096c012801701960b0453589128583009400b8717039a0984014801f04be16ac35686c109fa4b6c113820b06d6244c4c3889b11da1b2c4ae80e3017a0b020b2c1c70a4a144c319826104b6059471341c784b6097c59c891324ae071a315c53f1515189e0dd81f48c0b02d42d382a68bf71ebc925447988f24bca2fcc0f3005915c611c89ac8adf14bc01a8063021e477c738455f8576280a27fc57109fe15ba2adc55b0abd11862bd84610ff6214200cc01916ed17d600c8b968bcf006431345c780324b92034c01900d114ee00c853a83fb00640fe41bb803206ea2c5c0190c81160e00c8b548ae700642b942eb80320baa2aec0191a29155600c8d108a9b00649a5452780324a5a291c01923a9147e00c92028a3300648fa4511803246ca27dc01922ed13e600c919282ef00640bb4175803205d20c0c019030100b600c802c89eb006429344f39576302a157c2af055a3d02157cfdf055e3caa270c4e1224913be1688a0e89c30ae415d8f7487ef00f41fb83b4832708cc0c944df8dc6181a10cc21911fd0d4e11b835289ab115c393444584761112253c4fb094d0c2e0e0830a8993175441c43a38a6a0e8a1f6c23b07d90c162728304898702a459a400380063842078c019058e0734078429b845e0a6a253c5a109dd12762ae8792886f08b498a43ada3a644121d5ca231fd90e5e4918823123e1e7c481435781d6452a1a9c2e7072d0596014801702c9091e12384fc85c3073417082e311290d461a984c106a10d4e47a84b311f10d4625d89d0864f19f433f8681053d0c963de87890f8a0e1c06d823710ba0c9c10443238b0e0a3a179ca0512fa08d446342df926611fc48341cd92760bcc0e68a77086e0c8c213849d11610736179893b05be29dc9b186e9039a22341928347069221eca0588b6864b4eac44a42df92760bcc19282df26c61ba40e6825f04ba444c1a88955128a0d1c1a488c312b24d6c40b87e90fb20d4c29282610052096c289825d002e1f747ea863102c6336a1a9d35b1036214c2a6435192760bcc192826126c61b8c12f825d05ae085c1b586e9039a444c12d835112fe256c17f907320723fdc1788353118e0d34a058589217614bc2a9856d228a3a021a9c93b26c6097412f9113064a0bcc1a8897f04c21b8c16b821706d6256c38282ff20ba0e1406b85c7047213741a589830daa0d5c74d848512f10d4613093630dc6097c12e82d7042e0dac8898347069209841a989e706a225ba1a9c26128162374462835185fe0eb483942dfa6c61ba40e682df12ee252c1a38349119a502c4de4325a7560bca191c2df04ba097c88989b885e70eac49d82df136a12744ed85c909c6098412e825f14ee4d8c16b88ab086e1ba437180d7042e07341b5895112d60e14179897d068e0d2446c89df04621bfc36a82ff20ba0d5c41842f3870a098412e825f05e61c1c11b907320aa40bc1a8835306460c948bf449d84ba097c889446996360dd2224c6fd162d10de1d5893b05be112421b88aa88930eac49d82df085610a44da4437884a227a209c26104be3722206c2370bf50b7e07a85df05bd0eae49d82610052007c012825d04be005c53b936325c2444c16b86e90b8e1b8c06b8217039a0dac1d5840d12021224243898712ba226c4d08947132a1ac44d284e307061a0c0da82310dfe4ff2206c25d004a2b0a1d5c93b04ba0094561893b26c6097412f82d7041e1b6c1d584fc875b0bc402d43ab927629dc9b1825d25c2097c16b80d70dd2073410b86e3095e098412f836b130e23b44ae889b128e138c0d8822b075611f44c843ab84c2097c1b5895d07062634292802908c605cc8f18763095a2044431899487533e9c7f9831920ed0e9e29085130b7e096c12f8b3914e10dfe38480dd1d190de63ac87bf0725071e2c58a70819b071c066435f9912109464e430b860e0daa14cc5df0d0907664968cb483af198c33686f28323140441d415f8aa614bc2b6415d8a6a14b47f84117885628aa086c041241903f62c185d315550336130825f0d2e0daa015c4ad094e1a2c26c40218466)) (q (ReplayFast.packedGroup 6 0x136c06f87c10f8a1ea46f88209182a037454091f904d64d242648c3681bf13943f5834b1969015e257869909ca139c0068cad133a26642758c8f178a13a465284db02e2038c5af93d906e60dc46358c4f070208cc34181b500ae305414281510292141c0a982fd098a460440987b701be0822142c4e509ce32b40da868304660e042748ca502e21bb426d8b691b3217ec3a640e389d213940068ca502e2139c6568bc503662b5c11184e5042602e405e81211501003600681c680af0e0c0718765252900361a88373062e015c15786ed0dba139c00682e727564d7414242e798d212c4632400d855e12bc27384eb275a0e1c9ec86bd05ce47940f6858500190b9e27484e705cd0c5e9e98057830e0abc2f184af09ce071c19f80950b0e01ec1cb83f506960e9c18b852f0ad620d439a87d30e76343401a8cf300fe018402b4317895e071c9e2800d270e0c5c19343a78dca1b7427384eb275e0ff496086c2862f13a42738ad31b790b9e1708317226e0b9a18bc4e909ce0b8489b8316801b084c10d81f510e2051c00643978dda1b742ff83878426086c96593e503e90d4627284e7067e32b465b84b719350abe15781c6864f139c6d58d9b1a4e368a157c2af064e0d442758397177e32741af838718c90e5e27384eb096232bc6468bc318d20bbc21289f886a313946598c6b09ca2f1417784e7195a13a465293b30816326a193c4e5064e32cc2758c8f0b92139c65684e9194a0abc0a3837302fe049465b8cfb0df207b41b68d49189e00342b383510682213c61b435189ca139c656867f09d2329426d8cb50c7633e2193c4e709d60d441938c8d09660dcc64a435189ca139c1b991ce864f1c142128326867f0cfc25e84b119610cfe1cb8ca0864f0abc27383731946051c19f81a7064d0cfe0b88934864f4aa457b42af895e086c10982af03ea071a192c4e509ce0c9465b8cad09762d7a192c35116ca12cc5ae42f38fca3602157c4af0dca1b7427282af05e6360419286c327aa354c193872917890c9e17982af064a1b9436e84af0d864f546a98d8109ce1ca45e184b1177d0c9615782f31b02139427384eb239e049419285ad192a10946b842f3855e12bc27282f327a20cfc19381251c7a3aec18c93d51b6d0c9e25782af05e60cfc9da84e509ce473c1d38cb109d6325421285c906a22d9438293d109b6141c8e3853d00f63aec19385ef092627e4638836d067a0d2462a8c3d0daa32f21d3c4e7097a0e5e2598c98870f0bbc4fc4351896a1304658433f8dca1b749da86c2864f139c27591a109ca04948e783250b5a32542128e76864b2f0c2598bca85e70abc273832505e63a7475284e705e64f546d5832708ba4e347274327977e0aec7094325838e139c27591a109ca39e422c8c99177e326c64e84b319420dcc63282ef1c190abe27384eb234213a4157938705c244dc96582e7062f3a9474282f38922116464c42e789ce35b46ba8d271ac90b862838d88838f139c0e382df85be12fc3c242df96ba12c45ac42c18a3a143c2df42af8d7a05fa14fc5410b7d0a4e030806300ad09462978dbc838f13945af84e51cd6326a0dfc0eb07ba10820b4c4c726ad059643487bb10ce200c2404115884e10a466e40ff87121c6430d40cb8a924a9a012c12d08b6110200fc025003e03f4012825b04ba032c2c3888e819703fc00f802501960d3207fc01f004a174c130825b04ba247c07f83430b0e456c301828f0dea1b6438687170b5601d440382f302d2087421083bd022a260c7eb88e0822b04544bc83b9118d04567eb85dd11c503fe012801f01971c648ad4077923e0d32012c3a71225007e03b889b019612244c38521004a100429282610052007c12d85130a36005c243847d02c618c41e88adb0812098412d8fbb21720c6480740cd829a3c42065c987084e266a03bc0771226178c1d34077837e03fc03b81650196266c4768239039a033414982e3017a04542e2881d0f86375c1cc898512b61a3414f40cd839a12d40e3890d05ce48d2065c1bf01fe01dc0b281cd019624ac4b588f9017a03341b7822b022a27444f1874103660d443ac8b1c8197009403b8017019607340df80ff04b6097c11c825111ca23a417180cd06de23d447e88811cfd094611c81cd04a20a4c05e81150b8a20746eb895d019a0dbc4eb4293920e03344934251838e241c1b791a7126d071e11c81cd017a17f408a41bf81fe01dc0b2887f1156224406688a7096a22140df836f234e22ea0dfc2e1246a225207fc07702ca096c012825f002e032c0df80ff055e221207fc1cd070e098412e80db05c60b9c47289171256243411581b109c60d241a38933117e1c049ad80ff072d06fe0df807702ca073443f889f1156221411781b1052632ac3c8878b103e1ec494a86c509ed06fe03b8165039a06fc4da892b11f20a4c11580bd19561cfc08a41bf804a01dc00b80cb037e073412f88f1062e245a0dfc913039a0a4c5d780bd11d901de16f837313520b7c1b682c102ca00940e682c7003e03dc1c3826104a2097419281bf136a21e4495896b0b9a0a4c655878b0f620d6c17f8951123e0cfc1a089cb11b201dc4ef41bf86e60db4120838904c209740e3896107d2259c48f8943037e0c9c31e834912dd06fe274867f12d225940df87f9044a23140b4891087d30db41b981c712c2) (ReplayFast.packedGroup 6 0x4b742b5c367022911de23b81848a0f186c2a0856b0a0d186e30d834900ba18ac9db817e895312a417886339a622ae4579462ba77a48fa30dc28f04e609c413a861b0c39188e35686b70239186e168861a8c3b474c2e282050699186e6948271071e130c6ab82cf0c270d9c179860f869a18263348679023917f600382dc8bf74a1416c45af8b861a1c27a41a18b5e20ca0ccc199034204522fac56509f111d623a83e68ab70f9c236848c8a93147418944db8a920b9426d42ed8ab60bb41788c6c8b9b150c74745c587ce120c1d6458b8b160bbc3ef458b93ea0bc4577457d96fe2e1a2bcc007238d14462a185108ad72e4c14f455ba7ea2a0a2a4c4db05e24542292c5410b85146e2c581728a2f16f45a884f50e221fca288cb930b7d141e27b85931a5113de02880ce89d7309467a44e9852a13d2273c587012d13960498a408033142c28a851700322c22271c52d2281136e0308553006e14b4757856b05c6477a264c3312729131e03085531cd906a6022919a833b06740d48114898b071c13c44bb85c2033a25ac53f0b8512ce4658ff4895312a40a9815513d512a64fd814d142d128e27c86c2892b3fd489190b089272854508909e89230aec1588fe0890327c484644659fde415c15a90a8888316745ff443f8046171a1d5c1b7075510d611183128433128c10c440b8a7612aa129c22506f9046e129932481bf08fc07480df02351006389858524110ff69ad91850731084e11f821287f3435c1f08f0287eb15042fa43eb8a6a30a2037c06f00d604521f4c217233e079c2eb842087bb050c3118d768783008c0b14387808e0e1a1dccfcb1f92115c7d843b5862e0e9e058811481ff10041ff85a30951000600080fe874b00042ad41d78002075a1cbc001165d0e1e0009398870700045cc438180022e6a1bcc0010d690d460008ba6864f00045d5432580021aaa18bc00117150bce0008e3a8103000404042038002080a173c00114110b86000860e855f000430d42958002184a149c001166d0a16000864684a7000467b4251800235e2112c0011c11088e000861c8427000466a413d800204f20f7c00110e5071e0008f848367000433b4173800214420a8c0010cc105260008608823b0004379411580020892071c22d06f210da06fc0010192031c0ba823d071e03a41128bab037609cc6f240bb8b3a0a94302925080f71dbc032c7231c89003e69e850d238d003628b86308003054403280bb051201ec006852d00020fd42a19139002a038c7378287029209ec00780df023a05cc149885f038e1f543e68e030e6e1c8c187836d1a2500360328e6f055d00060068001023a07cc03280bb051239bc438807b04f6003c06f832102a20a4c6bf877b0e6a1f4c5c1885f02290546032828705c102ee032828902a23aec03d80df02a202ea06fc0651cde037a08ec00d27c2000206fc06501c605440b984e909ce390c89b91ec817738841fa806501c606cc0a88e6f1cbe35bc9678e2480cb0034000869d02a236f40a8800d000201949ed8e8508ca353c12880df0446084c27583e105c20a1408e8ca680cb05446c4803f01be04b41298251074a07bc0068001055e47b429a806507ca0b8403183b50f961c7c6d68e0f01f202ec9208d4e80cb0544157807b04a236240f791ed1c4a1f2c3ea87370f9a1c8c1738d2322761c8401f80df025a094c1d28dad05020a140078d9f00ca4e8421f82950e3d0b9e12883f502a2362401f84e509d2475c6798655078109460f7815109d213ac17982e723fe0f641ed800f00f61ce417083f504a200fc1e982af23da217c6968e2085e705446de42e782a239d2170c1511a450abe0a88e5e850b054474a421b857e280a0f7c435276a4ecc06f41c79a5a217a0dac023055105ce0b9814705fa003400081b5050e05cc00680011ac2071c03d8d2304f6378471081ef238e353c10d8e6f1cbd086e08280610af107be1fa85290a86152475d8e5f0bde15ac41a87d311cd071e144814705fa00340da800082e70bf4006800102e606cc0dacd6105c106ce144873882e7003434e800082a300343f0800082930524020803719fd05266b280331a1904c615a80c2822b041470340e3851207ba06fc4e709d20b8489b8ea4818b045466140578c761ee2006c4e509ce00346568bc5095e13a4275805702e644dc0d980c5270a4f5413480e300262d7c1ff814902a1031627384e902e644dc02b84e5001a32b45e284eb018a468409880df05760fac2488e0c8367015c25786e50dba06ca0b9c057095e1b9436e817303671b0c1a8417389ce13a456984af038e038c02b84e509ce00346568bc502e6031606281b327ce35546db82b71b2106ce09882bf01bd05ce25781c701c61394273800d195a13ac8d080df02e6124471881ed063235d20b9ce2d03da0c646b640c59a9234ac6a082b5092203120a8cd3f092235020a4c1cf05e5038e109821b270a4f540fa405780ae14fc0a480e302e6054428e83f882e71b9410d8371257e0daa0a8c6bd238a0d241bb414980ae186431540e380ae1af419240df9b4612446d5405786a2139400684e9194a037c0b98c3700ae0d0c57c40df89ca00342738cad01be06cc0da8b5f06e2313a06fc00d09ca015c57c82af0446084c1a38c6b01be08dc54080950245037e1c084e509d6323c2748ca50446))) (q (q (ReplayFast.packedGroup 6 0x1c6494d8253968a1042003c11f00f24c943158499000e01748e3834904a60dd224cc60109321c341be425380f201241478253067a0ce41a2837d00ba0892129c2790586158424c82528c574c9403c8049270e0a3c13580670c561c343568579098918ae147837d1b2a0cf413c44df8dae137a294c47f05c714a453282e3180114a617882e5147d0d6615683588143242c2944079809201e4437804900f20282133c26705e20b94525407980f2047a2b8d41505e20b944f74241848250540a68b428a53296c1718bfa84830bc41728a0a80f314a419e85290712012412080510c5601e46df828f073615c2315c2411b7e012402893930a5209241c485db851e15c62b882928483176c027862b0a520e2406880cf0482006c170834708ea0612320c14d167d18ae294862b0bb50fc660882e507e118ae02793930492096c1c4877907ce048c170854d01a60db40f691c70a16143c5d0918a8c3b008c07b45fd852a18c428586528bb701242e6c28f272a0f9a2bcc6ad0d6e15e22e5c6e106ca0cea2c5c1c70525088e36082228af309ac0338339068a017408e45718a160eea2a4c6af0b95149e3b4820f0a4d06560ca844c8a53012427545279e861454149451183520472284c36d01a101961f384830f45012602485d525360192158c2bb05623f92248c49108ba437c15d900289231244887406580ca01245818376861b11741dc4223841e085c9eb406580920c34889827523ba085c2ea82c7039a0e3c032870d16364824111851e80cb01243018049061a444c140850900920c348ee911300d603b416381cd06fa149c1a5827b04e209d42ea8b0b090a0eb4032861d0a82481400a8549161101963178dcb0b321a5c34885110a4a113429484cf00ca146e4598f8307720c642ed450980920c34889827523ba085c2ea82c7039a0e3c284851106d6182489045118b321a4427a450980920c34889827104ea477403585410c390c361868b030091136e3f9864d09e90c3602485d525360c32254c51d05510c3618680490baa0ddc1b080950502455c10e86070db21c4c403834c861b0124581830c887f08e42b886cd1d110c360248603061a150c95f430d8092175494d828f059e09c4024830d069a175421f870d0c56482221fc28f059e09c4024830d069a0e3c1bb836705e50c3613a85d5071e4d7c2ce82d106ee0da430442d18baa0b1c0e6838f0b72146a15ed2dd23fd017e11a89f48093012402f851100be012413d91cd05d909f6186836b01bf1a5427a404980be15e4254836d01be012413e843e81bf15e402f84a906da0b44737834906e6037c13d843f00260aa42d4858b09b60af4323911089b73d7c7b984db1d8d12a62bc834900ba017c13d8a25068e0a1c06f8641057a14247378161095217f42e68ed109b63eba323d04f21be136c78446418af20d1c02f827b0692017451280df1cde0a1c2848161095219022e2c5150b8919062fe8f1d1d7a136c78945fb9512109454a45cd9e3a0af47e6443f858e073489c850d000e10fc154457985da017c07485cd0af217ec1b8912b05a30b448e345fb80be03a42e685fb009e047a2fecf0d057a3e3a2fdc05f01d2173489c811f000e2bb22bcc05f01d215e42e6c04904fa17f489c457980be0df4074912b0af209ec512413d827a478a2e5c6b90239162e82782bd1e750b5e157865281bf037c02f85432272004c16b851184f60d2402e82d885af17341b78d5681bf017c06f85112762150c13d81291cde172c1a2834b0b1605fc35686c10d7a2a5c0a983b922f64a1416b836b041e4dea2e5c54305df01742fd41a98c9e192c27a40dfa70e017e02f80df05de0d241a385cb050206a430fc6410c3d06a602e81a905b118fe44b90ec8b970bbc1a4805f0b9618fc320c3730c5e138231fc05f0b960bbc1a380df0c3f12a40b0860e8b970a3c13a82ef068e0d2402e839d067a037c02f92b51a52187c0f0836d06e6172c31f40659b86322c56d8065116518fe1c7805d072e18bc31f406580c6217c70787cd05e2019231fc1b71f863c946e145cb87360e3c16783170ed6045428e85ca8c3f037c06842f585ea1d3a277c29509dd179e38582c7039a080e33282030bcd061659e80cf030a0b822d1c5a302390bbe06f82ec83b70a5431841ab83b60bbc0d540df8126037a2e2c51d0ca5037e8c880de89df18bc318836f05a314343b540df851e017c06f800709de445c14780df00ba0b4413a85c481bf037c08f46138d1a1822307c8751e160af47c440dfa47e130c147827101d20b1c0e6838f0c1e037c30983748c1f48fc261838f0c1d0fc666f83f116d9135688590df21f2431426a910e8b93194c08e451795420b62036c59d09e9017e02f806c8a0f008c0c2406d80ba01b414082d91542141c1b7817e8a0f01b404982ec876b1b041be41ab85e229ca036c06d0a0e05fc35e81ab16810426084810f1d8d06ae2a0928480db06ac1a48507051e09c413a806c84e72a3c52c8a63153e1724607406d80ba0e7416381cd071e0f9c13982cf00da11cc1c085170a7e2d02139c3e7071e0b6c13991ff083e4b7405a836f062e187c747427387ce0e6c23a8473076906ae147827304e209d40d5805f871e19a433c8381173a017c08e41ab83560d32315c38f05b60bcc30dc3670162355a0d5c38f040a18740d5819f01ea) (ReplayFast.packedGroup 6 0x99c84241b78002290a0a4c5590ca5046e6e081b6814316dc2dc84f90a21023e050808f0126047c9c385ba8143023c389858524d2024c147834504d6019c0b587792432137c08d84c4811f49a40e38149048a023c93480a1246e161c147834302d61de430184df04e61c341358067098a4fac2c54149a4d205240e3c587131505260499269014248dc2c3828f04ba09ac033816b0ef2180c26f811b04e61c3435e86c10b72085430381c702924d64120833106d615741ba80c70192112c016427384d6019c08d8d9504f209041988dcc84cf0004506424184920cf414942158e1a16e40fe41db95fe2b8c23f8adc836f00046f193211a650526135806704f22e9426241258a5a14ac8424113800222ba050d2671b82186c934931b01d247e4138809305e646441a6407180823de2000c11301420d6400080710a6e0a0c1a582ee822702841ac8113068e025a050c359000201c429b858900ba0854050828305b2145c1b78e8e814308541c480010b120174092835900e214dc089857109e606dc1ce833d01420524120836703b60dbc171839705fe070c3d3879d06360ab415c8f3e83b70d640898071000214dc0db8a7d168106de747929d06de025a0d5c59b229502c610e828305b901e6058877c80e300042c4807909120d640898071024a187c10a412585120002038c079022601c492092da80e301e402e80710226007c000828305ba0b6410e8581069a0a841ba925706ed01e60008359022601c414192e1051201e41468ebf142a043c151407980e20174000828305b201e41a181bf05ba4b8408980ed08860d641a381ab15520a241c785670b0215ec0db88590f8e1f2409241bf86c20c4428e876a836f076c31741258e4a389a03cc11300e20174000828305ba03b422180b905b22cd409492e105120e3c1ac85670aee085419e839d062e18dc27781bf0ed6476c1cb851d04ce194c23784ad024a0dcc36181b7095e141403c4125822601c4000828300ba0b7410a839d071e0cf40df80ed08860b6418b85770ed61474329846f08c613bc1ef83d925c20a24163835906f607cc31f82bb024a3e0c1af9014837f0854089850880f3044c03c82f10dfe09ca03cc079037d0a86150836105db06a419d42a39506467454042679526389a0dbc11307de0bc40db421586b2044c17641db8d66076a0a4c11304ce025a038c11306b2025c1a4811306b2025c1c4800105ea0a241a3839b073a01c41f8837306de02041518215043a004c0a482410c1d0fc6089805d012e0e2400084d309c10bd6089835909e6025c0008289068e0cf495a80a107e20bd4120826786e60db4294826687e3044c95a80971a7a4de4286851d06da0dbc31682410b810fbe4ff89eb07de28021b3c11301a10b9605882a8856345ec0244083810649b2089c1130be20002089c411068e34e408941bf99ce311423c8c5a836f2c4c68187011631044e9348411068e10441ce8359036e044c0df81f325b506fe0db835908220d2402e80010506289419e8289056206fc17a42b1873a0e2426180a9062e34f4128851d08fa194a0dfc63305ca06fc3208af2837f054c0aa8ab0836f0d6420881b7108a06dc2088249069201740008359051a06fc68485770a6e0a0c512833d073a0a2405c838907be05ac523817f140e16fc16084350d821af420583810ca611bc28d83f0836f10441a4805d00020a0c512833d073a0a34144838901f206dc1b981f306da134c9bc839705ea0f7c24883d9056222cc23b8535205106de1ac8411069201740008283144a0cf41ce828904920e241b382f50b0206fc1ec81b703b6135439945078a6a286c81444d5891a34c423182e50be618fa06fc36b0d22037a269c539052a18b21b3c39d017201741c48001098602a418b8d3d26f218141b0836704a2143428e836f0c5a194c1ef846f095a134c1f88f8305761352275c7790031139629e92a688ef2b6c459906d1b85104600085890002104402e8283144910461ac84ea881f34f41d543878eaa05ca1acc5870001094e2b58080839316942bc4079962605345b840498d2e4bd2000c1c90c06000403c80490692139203cc05d0392094c03c81f78e1a180203cc2530002025403c804909ca0dcc1b7833d03ed094e0e4860300020124272838900f213cc133808d012a0724143833d0736028423f82e306da09041298a7109c2183c2d48f43070d094e95a915305e907260e4834900f201242be41c980ba000404a81c90d6e01e4129837306de0cf430381f7800201d4024857109e60904050816f05c60bfc0e187ab0f4e1d4c3ce87b1031a0c6c0fb835884a701740e486b700f201243038a40830b07a40c241c982fe07243898252839301e4024817f00ba4a6c2be40798126000200cc2e101a50006000860300f1001e00d8506800301e400c8719000e007c20885b70b720d2402e838906de1ab408e81a900920dcc360915b068e0e6c315828f227200440098015081e11dc89a811503921294000851f0c9a478a315c5b70b721c641c4811d0352071c2c5851f04f2000400d801d226a2052208c079082200622bcc3690549126615791e2803301242be800780f2180c08f800703c20324024931b270e031c11f8079051e0974135806700de00b4135806704ba012426f801905260cf42bc830b06ed094e12986068823)) (q (ReplayFast.packedGroup 6 0xc94186477b88ae429a28bc0c521410da628b836905b1108e5138a351452108c51d455d8aba11b4546477797624eac5ec476f800212ca3b4caeb15650eb63a983ad07cd01ee03d826482130424713476787a610720eac48b0c5d02fe05f81d518d50eb61d685cc8ecb4a6c2ea84788ab32c2c23e8a8c89b7000426d44d580021352050c38d014109062798558838300a40e040f381e64b0a08dc11b04810b3e10b82ce85a71684169406d84be01b23b1c01f011e26822fec6d90bf9028638680a08543097c15042c580020b1210ac2150c05138e01b84e28bf715ac100871d0b91052e0008af317b62cac5ee8bd915962e52062c14b018a17ea3b0c57709e91d765808cc307fa331a3abcc7318f227f463b45658aee0f6c2b247538aee0f9c2b1828e88532e3c7728a3508522f42062c42b0189159614085648e9f0db46ab474d975a4a8c5e3474b908e29a23a0c0f505e50b4e1698f428a9f0ee4246444b8db2112a20fcc9d193e2bcc6328b59192e1bfc0b8854e827f04fc187441b871a0cd41c0406b84f60a0c1408343083e1be420d841d00d60b0a39fc3e1051d1ce619884b28d633f1487e845921fd10167778fed2112101484e43a38d620e8c80143b18a5a0ec209bc1a3008e36349b881370c491cd63538a03210d1b961a686e5125212321b2c33506ca0472210c0ef084111560a68b4908a91cbe1c5830e8e5b420c5018ff080d303bc034841c8e571c3c9ab44ad9b861f6c81e4141891a05041a642b1856212b2339c67314f918ce1a6863300ed05f60be830e88f30cf423c4729a3d645ec2594727955e11645604711806e01047644709851e0d149ca46fb86621d9a318c5a30c611be6147834327291bde19c834c8deb0a3c379d12109651bb6501907a81ef01bc19b80f68517069c14546e586860d1403b464da0fa4274777864d205d01de03b848c8dc33fb4501907c8dbb09c4147460d8c1a35fa36ac34504f11b4613580668d970a3c1a28292815f02bc89a45f98782058c0bb8137067503be07785f88d8b065c08a43c180260f0235ac17706751ac61d1852f21b91a9e81186a720051aae57290dc8d4f115c80e45b386220cac1cb444b8dc21ba4375844a8167166c059453b874a13d21fdc3fb0b6512b629d84ac8d4707c482546a1815a06621d3c0ad074d1a7e53583f084a73d0c129469d80921814308469580021a9a2b9c57322d10de623783788d231aa40eb468f81a20616067801b030900160028e44880702bc20143fb90820eca05bc3fb016d1a2e7b08bc48cef143c89c4191876606442714005800a20da157c2af0899146e2ea851a8cdb2bec4fb842915e1198e5ac80bd14f5178609f831284a3047412885e08cc336e48e4877a8c9f14c47f1464d8aa618e2325c0e91e85191e09f83148c830bac20d456b8a3a15aa0eac1d515f117fe2ff91730d0917d63aa85f485eb325c57982f518c918fe0aa8153156914a62ef87a284fb162c6328529193507060e0827c8c6b07a40f081148c671b4424644d789ae4b6a0c0c18107b611ea09fc13b027d0ee61ed8d72861b436418683b88c5b3e6c22b8fa08c430d8453845a386560a522cfc59f0b45171e5b68a1708562daa2d2c6210b4914f634285c6807b14f4020803d1e2118ae86e8a03204d18868ce8b8d1505187e7cf831920e50c9602d83248c1f47ac22884b287ef073c1fb45f18c5205ca2cac595145d17764fb8afb08562be22dec5bd0c0916c602185b08a230e3428845c79042047224dc685093604722e0c7f514e1149e02185268b7b4c8c8a745bb823a2894155431b807a0c6a2d8c03b007e3c4a2d2ca81191e10a46594117978e045c5e2459597b210ac5ed458b97922b145d683fd178916163028a708afb326c53d842b193915e65368ffd152915c608d86228ad7143c2de45598a460b7229ecf4b00723e6a293c03d1e4d10965b08b57084a2d7a178cc65193e2bcc1788c96878b142c1e244e19f4a3fc418c907485ef14bc17b43f589e60fd224ac4e1092911960008464890300042404165896e0592086c45b02190b462db82d0859f0b3c2934529800227e2098c5330261147e38193c08a374d8c2e34509800247ea282c0010c690bee00082fa85f3000417c44338c4210ca0b4c70f02d113e638091ee89e729dc00f4303806e0c0a17bc00105ed13be0008d6289db0adc3c04259857e096226dcf791f260acc788405b8002016a07bc0f7022913567f39085057e3d2a269c0011ef23e9c15f8f108973326c644842714f50ab67f48feb1fa63fb41568fd889233e6c7f3831920e10c3622c830d21a90bb613d82ec83b7076c57e413f827e04520e2c023038a16c20eaccb716be075464d4479a72a0a3a05fc4ed017e12f425f8b6488d3357c0fe444b89b60472221c23b0bb910ce1b283108863031c064802c84270df4109837688230a549be43f1978a27e45d643ef88d20df20c9d32b03250f0e37e86a1253248f21b5d0312136415c84982ad21150d9e63289f919350d7e965874886b30f9c10280e724a50b7e16f8cad193612e45af431b80823c2a18bd1e309590bd60b8819285e305c46d942ef9fea0acc82d42e38aa61ddc6bf42bb88662e2215cc00114450ab62ca80a3081238bc6cf41c78002071a151c4091b420f0c21842738a3a0522120c0011a66386c15f8d92838f) (q (ReplayFast.packedGroup 6 0x69c1a1834705120a0c122812301d6035415e8485091205ac0cf80b90e920b8404780ff05e34df431786b30b4503fe52380b90e9203fc7a1851d06261dba07fc0eb01fe13641f78451049a0c3a07fc0010ede114418780ff0c220b7c1b542ef94be1dda16bc11f048a0b5c73791c70a1649e41ac42d7848a03541478245033e047c135806705c20d0c2e691a3023d0af61ec86f88517005433b424d81d6039426886b90c222c842e2849a834314ac2f681a11bf5085628391aa8417326c8fe8c6483fb17f408e406d80da0c4a006c50b0019077e5ec89f917610616359863082f707cc31a82130dbe1b9c361413794de0472062c731036d01b6195806c816f077c5638abf0bf5027610e814501dd021e3c1839280d3129c538405f80d604dc2418439026e11f4241806507b602740358287011a021c140809500be01a403b828b02f501a619e8729078205849b8904d256a1d3c7aa82ef0e69017e14082870b56007c06286e500ee0d34319805f06c60d84183802d00d203bc05b40c5867a2bcc85080c50b2a4c8c0c283c1256a1b241778f54830b03149918595096645ec22086931fb6136c0a685c706e60db42b5831082f7458c53a409d80d604dc241843900ca02540358137090611f403a83db00020a1c140828d013a05ec2fb862a82f7019400090d1050e280c80a409d97da2fcc5688a3717b61c04959843f16622fd41b883730dc901ae09b806500d60a34143815d0bc6118c14083db0906341481b809d105e1c848ba908e82bb05747f3852f210501ae032828d00b60a0409b929b155a023404a834d0772247c7fd830700d5057e0008a38826f04dc0bd83490caa0194143808d05020a3404a807507b619d40c281fd210e1b0417a860f26e2057a0fec13702fd061633c8669041504de0bd834500ca0a1c140828d003e178c26f8ae715561bbc02d86750746061410a81370966421c04e917b106a0c943e983eb1fe906160bd8065051a19d4555805b0dde178c1a48345050e0234140809506fa0e8c0c290870a4e0ecc3e687230139057e0af86a682f701941ed817b087205ec0328095091a01d40fe92570e1e1b0496d84fd041e4bc408487e305e907f60bf817b82f61af40bd8065012a0a34246801f042a2c2c02e84df15ce01d409b86c125b629d4178417b80ca0254146848d1616173c25a8065012a0a342468b0b0ba6017437784df15ce0c142f18287011a021c140801f1abe093419085f902f647ac0fe424d869a4b6c1268b7b09660c4c30e85e082f711448f1817b100d082e02d809706d210320fec3a3210e40dc04e882f106a44ec3e9826f07d63fa204ed037277242ba035c51b0d29019604e806b00ca052e2c4848307ce0d141478709272e0af403985290c250196035809d0b120f9c33c866900ca007c2a186ad0b6a0b0429d409d80ca10e404e8065003e122451e92f100d6495c38786ad0d820dd427e820b041e052c1f381fd02c2042437a41fd871a0e942a1814082fb09ec379414b8aee16040a0d2850b7e106c06f410980b620e404b40af84e24b8204ec06b00ca007c08486b70d5a1b040a08343090a069c04e83d90aee16040a58a75015e145a0a5c05b152e025c206830d071e0b5a04ec141090a0d0c1f3814b0ea60a3c1d693970c3602720a5c06b00ca0d0c1f64141821201ac00f834d071a1234328862302960f6414181410aa9052e032806b0d6e1ab4084834d091a1944206838d0702188c2d583e708da0f2c48e805f0dba4ec48f5410980d6019419e834706e60dbc0fe91ad07a20f9c1448109096605f418841098d820e2402d810902950f461b9838908e611b41e5832515e603140a584551f3d07f6035806506de0cf41c482bd07a207f414742bd84f60a0c1f382bd0b99057e39d87cd0e46108c355845702be4dcc8204423a21a057c9b99042881b016c04b838f02390fde0a0848d069a0cdc23d43ed8a8616d40ef43d18b02077a0fec54303bf0f1416085930ca6188a084c30d08de188a057c2c1230e1902035c06502fd017e062806b07da017c63b406b98421d5c9d5875d081a2a5202fc23900bd0196035871322b6161c05785b907ce2c0c55580651b4a1c22057c06b09061c4c8ad8587003e357c05791ff24d607f2057c58707cd01ae035870d22b616e42c385e302121b8c02e83e7015e077c14793b1238e44e401e8011002615643d1913508da129452483d10e4e12e21e8d02f20fa2c3c84e41df8b0e04241f3806b0b72007c35e85d5099201cc2ae410980d602ce386927a815f1b04035406d8e5e10d2035c7651abe36542c3877d0dae1b6c36f871707ce4c44036828f015e01ac242834d22421b7434a84b307821b246e6406b851e01cc24683d1013a1be403592dd016612849a640af8dae1b6c1f386df00da0a3c6af93111b2a133c6fe84d9013a121423a83cb08da0d348908df30dba1a7468480af03be12cc00082970212108a04ec28f00e612341e887410df101b66af93111b2a150c13d93b1238e170c03691390b360b6400a87810d2a3bd484390a11f5242bc84b8f55215629d4296809d020e0fda3c0c4cf1bfa37cc23683168efb1d946af8587003e0f9c0fe860709be2d142a1853f0baa0a3c37c84c909660f041df8dcc852f000414b4765803e357c38c858707ce07f42a187648a770e0429d4325a3d6) (ReplayFast.packedGroup 6 0xbda178c00108ce333a025c04b1ff241e417a90c30a5e0004178830121650bc61789079217a043c18442f1a0f200040258ff9060a0bc4184c3e11ded0bc60258ff920f20bd48618001080e0bc2182ca0321650bd683c83e51dee0bd40258ff9000214d41ec90bd216e043c3ca40058a5e001217ac3df2165084e29883fa80cb041c109404b9cde0bd40258e3f05ce019217ac2f51cde42ca17ad0c50512430c1438ef7006e0bbc83c42f187a642da177c5ef0a560004271850107f5012e049805f00960f8c1eb90c3217a42dc2a8907905020a1c81d8ff9170a0bbc7ae882f1fb61c846cf90b885df333c85e42e7850e00ba158c11d03ae4b0427d42a181de493a13ec2e7047a123213bc28300ed09ce3a58c6a84bf41f484f8f9f21220104899401d803e005400e8b3d0c4d094e04b84b2801b00342a384e884a32df41e38bc6849b145428692c1094501e63b5807903e907160e281148497421c3bd90aa848b19d498b40c3a6da20fc061423b8e32482210fc02f0da20a3a10ad17b269a4bf2103cb35160907f602d935f012d0726135806704ba17c20e0c81b0ea205bc10341638c5e1aa40fe402987120d24317802e802f005c0148162836b29c431081b5061d06ee1878311004612a20bec59f04a105d67878f1f056a3c2a0a5c5b1063504de09b8c6b04662be209bc23b17c5042e207849281ff1aec31840df823a0cd41cb40d384be05d4069402d82b6056412f802d03761a82069c2a9054e03c419340839cde017a037c339026d00be017811e80db047419c84c4805f00ac0488d388057047c0158289005e092419e839d16e601b41b98a470ef20064028806f011e0dbc18782f480df0dbc187824901f213f45ba83d908fa1b042278215096622cc6e18adb08ee00043ca8a4e80db00bc5b9839d067a00ac1418289011e01bc8c883050b660db4523806c80df2dcc12485770b02162443584fd02d61de48c1847d03e60b84139806f06f6281c15884d6805f00ac2bb85810b120a0c1448091011e020c01780d3047e0dc40f9927905ea3fec1ef830d0216297413e40d38ef205ac0178091069a023c503837501a60c2427a83df01fe0dd41b083d90e2a0854048808f01f2037c54e8a4520923bf421e8f8081bf00040db81c714421a6c85840d386ea281c04780df06760a84374860506ae0bd2017c091069a0c8404780f904961c3c92b877902d21cac523837500320f7c1ec847d089e0ed4017821501a60d9402d91eb083d034e23b84ad15b5020e015858901220d341418289011e0ddc1be823f24f2052c3bc80830b96373c06982f482970df411f8f3306ee1de49ab80830b961b646e7833b01a70ddc1be8307086101be126918e8057047c0a5806f047e00ac047828f02d61de48d48b6f24ae0dc437d82f480df052c11f91a900560a3c047817f019201bc1a280d307761732037c14b235200ac0be806f067a1732037c02b011e052c0bf817d0a960324147825d047e048c2a6816b0ef22dbc03791a901220d341bb9121067209dc0e081c90e3a0fcc1f3417d829607cc064802b051e08fc0b591a90ef2023c0bf817d067a034c1dd417d96de023c0489121043e0bc40be421f89fa0eec36b850d04a637320a5c21f05de00ac122828f148e35dc287911702950bbe10f824506920dd4346816b163602a4015828f077e182210fc02b051e05ac122808f043e0cf4198827106720dd41f7868d01520efc302811d06ae1c3c17a421f8056024410f834c848b091419e837c848b00ac1be821f849246443bc801900a217320e4c1c9094e0472109c5ed098d082e5df8bc3096e2f2a069c50b0a964994149402b8ef205ac069802b023e471c2878dbf009e096c048820b04920d2419e92db0246153400c836d0622156c0a2420b8ef2471c2868dbf009e09ec12d837d04260ddc8d4854d1e862c84928809104164d5c36b867906160d32105c20514ea319464d833f23f9042e047810a81a700ac08f804f03e63ccc12484ea805700ac08f8dbf009e09ec3bc80d304920dcc00c40d38ef205ac395808f040a29d406981e916de29741b340d386ea034c34680ab09560b7c10541c588e204f2015c77902d61abc35c811f238e013c13d81f32462143c04780d3148e006476a80a90492092c1ba83ef09a207141b2802b062e1aec2368798840b023c02d8a25034b00045d68ed9178d06165d68b81178905ee01880391d950506361904b0be9042e000805b17622f6c512810a81ff1adc1e2814081ab167c59040c5a816326a05bd1df0ad9024604881a501fe024405b81ed2331024604880b701fe031405c80c9030a02dc10f8221071203fc06a817a830b09a489e874881ab02e49c3835e818b466405bc1a7040a09142c0828906860d1c93c82050122091406a8485091612248238dd9011e02dc062818503a9031607f81f30122061c04780f9042a0c148bd830d05de06fc06281c6860b023c17ac4b305e3000454e8e2685af077436242058122081215ec361027d08161a180ff048a047c06a816b010649e406482051cde176a102c2051c161732139c0e5054e0b4c28a851d0ca616ea126c2730a7903fe048848b023e0b5c6ec80b9048a023c0d38343068e0a243a4812301aa03ac244848501fe0bbc52382f101d6023c54e8e2708a20c3c1be824d061903fe16b811f1bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f245e28001040a2e4431e8225011e28ac1008bad046e440a112c135016609d42c38001011e2c0c30182d31abe0bc407a83f500bd02ce09a8b2d00b602cc09a8001011e0aa45e28a2b175a08dc02d82d9179608945e484010b3a149402f4225800208141288b90840b04d419e8271040a08442c3805b026a09c416e821d05560cec17e82d905220cf4102821100020d0c5628bad046608945e5885b0f7a1ebc1ad83611745089616c870d044a2a8490442ab867a00041a28bc9175a1c0c1a18ac5046619445e0858d177d08b60338608845708ac1168ae9012229a212ec7a70f3a29e2128c7ed177d08860488347042300043a641b7811e28aa09ac135036e080638c805b24f506de0db800104a106de0488135000206dc5628bc7177e0d245e486ff067a125c5c841b7826a000459383730053024c01441a5839605840ae862f000905760e5814d0c7e2bca09ac1a5011e1a5208dc0670401039e30185a481cb019c25d40c38c2e0f2205bc1a726e102b609a92a5153501f630a84fc807729c484f8f4d1fda415401d8533018501be3318bbe80330064027c04f04d2019c173404d8642023c07c806f0e4a26040ec401980ce013400c864b01d2046405692c1005d01be7778a19211240bc01a807c80c714cc29790ac809b006408c828f00ce192c28a80e901ca0aac075820f042e023c167802f0d9601bc35985a8803304640db80f9003201340e38001016e018c1ec8480809b0f7c00cc06701ca0134073811901d603a410e821701f20a3c017825d00320324218811b23fe1324425411b836e1204031913d000205748f081c68033019c08c80e9043a083c10b8019023601441f3411b851e11e426483ee816f1a6c8f085351fe501ee95883e680cf046c03d806704d602dc39f410f821e22643b4411b9cde01ea05bc3df00f702dc1438211023601ec17d421181720c2205bc07b00ce08842a982110a5a0e341c48d0700c218e467e802680f71bbc36f82210ace01ec05c86f10e924e1c300828700ce0844373838d0dd60e2420693d501f202441a68655016e347a03dc6e70dbe1bac1c482c900f61032164c2210ace359a110c2e9059208841c7838906061d2405c807b09cd0c0e144822085d30b246ae822105d23adc70e42e99c020a2418c8d9285930ba4378811b04420b2417dcd9314060842174c4e504410b262c386f100f61b9c36f86eb07121032110c2111c2e00041108eb1270a280c6d84221844236c46bd8eb11d6e0c6471b4221859202e470b86e707161bbc11086df0dd60e2414385b506ea44ac300840c8593385c000806707160e3c2478d451c6e37546fb82c905d22de217cc52d25a102de03080370a5a154c05b42ef85de428417c8b0f206d0be62f68fc3215d0bd619887a085e32a74047868a81ab088406a42a98baa4ae20a5c3af029503de1c680f6832314ac0c84017802e17e213fc379093109662b88a7081630a9415480b1074d084e29b859b0b0e16fa0afc5810ec1043e114822b045a27d2082cf6f000a11647b640bba0463e2c22c901c80f7024c8cc40738e1e11f42e4406b8a82352a004c61f1fd90016002800907b23f3a004c06b1fa200247d8800507b601cc76940059f6e01ac7e880091f623f1400283e5050e3f3c7c585ed00f5001605d806b1fa23f140028ed31f5217cc79240bb9f6e03e405d8009099902ee0358fd100123ec429883e5266e3b4a050c061006e14c46e385530f962c3c8f080270c7244ec2f5823102da35fa039c2ef1f5101ae0358f8b1f5200040048a031f6101ae0358543000a09fc19c8f911f52016c000829106b101ae7e782871da63ea400080091f624e1c79081050a5a01ca004c3df00120f8476940099f5200240878fc480133f3c0048f2100a200041e98fb7080e1f5c7c540099f9e02e4082800100ea00147e2811f0bee28da002c0050c0600147e88fa9000201ac79080091da604141ef8fb10a6201ce8f0800b060501ae7d4800100123b4c047806b1f763f1408780731f6e222c2048a2c80e701cc1ea80051fa201ac7dd858f1f5200040048ed30bc63ec401b821280d701ac7c5804f011e3f6a035c06b1f620f7c039c0050c0501ae7d480050abe3f42002c5871f9e3ea400080091da6023c2f180731f1600147db83d300d501ce03993871e4101ce0048ed30b0e01cc7c58fa9020a09ec7d485431f9e002476985e31f2201842a984ef058e0b247cb83a10d9101ce0048ed30b0e3f3c19f8263006216ac047801f0bc63ea4000805b020a3a1c00287711f6e1e5c2b1807305ea0be417d82c70df21c240af8279099227b40508a3b078621dc1bb867d0cfe12bc6e580bb146501ee7d480430a5e000403d41358a5e17b409a825880133ea41b1882f0e420f947e7832b1f620f5c7db85511f8a024c1438f8b170a0bc4790800908120d7a1b1c3e51f9e0cac7d883d71f6e15447e282871f16333c7d4432b86560a1c5018f8a86bf0d5c7dd435985b21d6a1abc0451fb50cfe01a8fc51f22154c1788fa886734a147cb432b80023ea2193c2890c050c960838fe286372a4480f42ef806e0bba18bc34d04f617e2185d2cb00bd0b4e38b92188367188408b40ad815a0b4c15581b286131bc43a4429f8b360a7a182c48915690c0631b8c1e85ef16642d742018a7e080456381d714f90bd61c88479058e) (ReplayFast.packedGroup 6 0x2ec8ed80b1016614746fc833b043a452c2d290a0821704040f8904b00da007c1b9810b00a6069c18b410ba4ae0dcc036810103da0dc40f8875503ee07940d3828f069a0f3419b8081017729c408b80ba82034f94036805e80d31b0c08e81f300d103ce08b80a281d31c9c3168aae81a705dc11940a381660fc2036d269019201b489e80f3023200ba036c0f300da1e1c06380b303da028c84883ff226a132c00c8acf177d028e03680f30192023c069854d042e04041b880b3023200bc0f6905504ae3bbc83e80e9043a028c085814320e604841348fec82430c647cf410b9f3e00dc1cf81272132051422d82691fda0fac3e5871f0df60184817410181e603a41b8937881e708fc96640d38a42144c12d84f30b7e042c489406d847e49e492b823f24d2024c17881230002006492b823f24d2024404783710d7a1b0403682c11a724b2c2598a75046a03ac52e406d847e4e1c111812080d71af485092570b4a01ac2a182230b2606ac2df406b86e2495c2d292dd05821ab435b801f00be0a7c2a08a6101e61904036931e80ab1b6c02a806a817702cc2c5406b811e01ac02f4055811e16e402a85d30d0a004c1dd805e80ab084c30340038166000a016c30f02020c4200ec45f089900261ef801d012a00b47378489047a02ec02a81f5090a085c0de848b07a609f41f4841d01a64f8c03d86bd0d66077c02d80090912024407340d38d620bc40008072817702ec00ec23d0122056400e40bb805a44f41dd85410eaa07dc287845307a61224048801f084216940d386b0805b0f7c24484cf047a00b49f281f5037a0d1c1bb402d817606640ac815b24421434069801b0059066605d8b4b0912133c11e809103ea121410b81bd05ca122c13e87670b52039c35840bb8912133c11e80bb033207d41e983e8833302ec910850d0806079c0cc40bb8912133c11e80bb034e07d205dc1dd042e12242678e6f090a122c13e87670c5e1ac405d82f085cf4b6c38c927b24ce173c02f854127350b8600c812285af0b4452442d38cea00ba168c15d16b10b3e04780c4859300042d684f080e701cc002418d82ea0adc15f8f76828309d40c64105803e0a3c1eb8140817702ec08282b3057e3e54834845920cd01ce8558459214d019e03380728163019c058400d80ce00320b1c06702c50ac603382b084fb019c13e417d80ce05f2015c067005500be033802e81bf019c06f40ff80ce03fa036c06700d900b6033802c857b019c16b42af80ce0af2155c067070d0a56033868e84ff019c13f429380ce1b2a135c0670d21097603382ae84a3019c208424180ce126211ac0670c8d04f6033813c8467019c31a422580ce188a110c0670a9106660338198833b019c0ce41d780ce075a10fc067072d084603383828417019c1c0420580ce0d42100c06705e50206033808083f3019c17041df80ce0a520e8c067052507160338b6e82e7019c0b9415180ce054208ec067023904560338114835f019c0e2418d964609020b6c59503bd04fe2a0805e826b0cf41a3834917222f2406b8bcb08fe2e8c1b681a5164d035e2c380c4819b02cc39c40c5867a0d1c1b9836f018a2b7457182ff156a02cc0b0815d1f324e2c7d440c5818a09241b7837306920d1c19e80cd02da035c0d7813504522d340fc868302d22d7209ac33d068e0d2412480d70dfe18f40b78373026a196c5ac4135867a0d1c1a4824901ae1bfc31e816f06de196c09a8c4c81af019c0b7838506de0dcc0598b6318a608a40a681b105fe097419686d30d9a0d740b087b71f32082406b813e82db05bc1c28249069207240b68b6318a632d40a681b105fe137412e832d0d9a0d743d987b70ea21d7c104818d03a2035c03a9216839308d41148b5e835f2d8409a8c5082db2dcc0d782290ad232cc0a6870102d906be5af8425281504d60a681ae819b0dcc1a4833d18762d1c0668c3706aa30ca066c373168e08a461c86ff1866163423e8c34818b0d241a3833d026a03145288c3b18722b740e48c3724ae03440668b46839310ac9ad881b10321d443ac8373168e02f441240c586e60d1c06289f706920cf409a8ab501a2033605e8347016605840ae8f10818b0cf41a38349026a02cc0628a8506e62d8c06880bd0199031619e8347069204d40628a8303920dcc5b041c9817a32040d8836f18a103160628235046208a454092571425031637f863d02de0cf41a38349026a196c062925701a20d1c0598b590cc603360b080cc818b1bfc31e816f0cb615f40624135978e2e445628bc9145605bc31e86ff04620722059c001040a2e440598bc704162b14100816f026a0d241b98bc9164e18f437f82290393196c5df4135800208145c8820b158a05bc10080b3178e016c09a8bad042208cc1ca80e9144a1f04135827505060a0413d87a9180e087c5a981c91791082e0598220840300041008bc9179608145c8847f069a2e8c105836d164d082e0d2820180ce00045e580b3040a2e4402d813506920d2c5d68211158a2894119885b04d60a0c140827b0f82087c3d486650cde075c194867d05fe1eb45d1917d041502ce0338001040a2e4402d8135011e28ac059826b04ea08045d68237044a0d2c389840105a22b142d58bcb02de1bf442d87c10f7e1ea4426832f065218dc36682ff023a1a945d186970415089609a82a90002)) (q (ReplayFast.packedGroup 6 0x5c036837324ae00342e985df0bae011401d938507820a9c53880f280770114006803b002e01b400f861705d6151c2ef83710d8e29c42e9837324ae03ca01dc017008a01b400f800d0bae160c2ef85d300b600241b9925706e21b1c01d85450a8e29c435f80e902d901160068009008a143c023800903d201b400f80170b060dcc0348233027a060c1a64069802e01b420b8649167a2952023c06d003e005c2c186e906e6495c1a6848d0306243a022c06d003e005c2ef85d70b06174c1b9925700770bac016c6170dd227cc1fb400d80a60dc4006801700da0dcc92b80e7005a028c2498269002600ec34286488077016c00a8a5500764e140238a71154a0a3a01dc0e906cd00b692b806d01ce003400b8373227a39bc009808d051e0efc53880a2801b1b8c3748009002e01b400f837324ae0dc49ea800d0bb2179c1a683cd04e2011476a86b51ff6153a006c1e903c2005c9ea806d005a0a3c006849c805b180c48d806d03da005c9ea805b24ae1a6402283570b4a44f41d5825e801b0a3c45081f901ed002601d800d0dd20dc400b8343271600240f081ed0d521acc9ea823d00da007c016806b00d206b4147819f03dd01ae1a185df093a0a3c044809d033900b601d800d068600240f0801727aa08f4036806b0bbe1274016828e80d7005c30b803b001a00240f093d5047a01b403481af035a0b5414740698686127414780850336084201dc34b002e4dfc006858700da00240f6805b00a60dcc92b83df01d215f41b3400d802e1aa4359803b0012005c9ea8485047a005c35981df0d52047403481f906860d2c03686530ac20034147406986960d0c0cd81790292194c2b0828e80ab01540388fe680ab010c01f8f9a801b0224067400980a6005c0368373001239bc35983430696030c9c2801f2582003402d80e91866327c53d8c650c7a08dc60f400980a608f400b81a706960dc4960800900f229c2004c053034e06b400b86a90d662ea4036801f06e6495c02a80590a8a0ac402d9267001205b202ac01706961acc1a18055090a058a02ac06d00a6069c11e8017175207d40dc8a5506e6495c02d926702da44f407440538d7e005a01dc15104a100b6044819b01c90076386927c802f01b492b8017005a0dc4029806925ba007435c86af0b4a428402d80df1c4d0076034837125ba0154029803b005a007400b806d06e6495c3aa806b03ea085c09482db04e20abc2d28e2680d7083c11e877f05b901a6036805306e6025c02a8371007600b492b90a1022e17042d2405580a60dc4016801700da0dcc92b80550d5a1adc37480df09660004058809680ab014c356806d06e61adc206806a80a70dc401d802d003a005c03683730e1a014c36086ad0b7216dc2c38055044a016c2ea805f07760044046828f0e720b0a02ac01f0dd206a422580df069a08f45d481f500f2097410b91dd09660a5c004830c80a7014c2c3935280a70dc401d802d00da007c1b9925700a61d542e985d5095e1b1c53882f10309014e110857303ed00ee00b806d06e6495c01d837103e6014c02a8ffb00d2000404b80f508521ac454b406986e201540f9803b002e01b492b8ffb00e615f48504055805a005c2598053007600b400b806d06e6495c000809701ea10a47134053807600b400e801700da0dcc119819f069a0ccc08484b2807700ec036830a807701b400f803b03e615ca01dc70d27e21802016ce6f016600b4144827b050e005c00290b11dea421c857803305dd00b60368082803b1c2c01d8669041601b400e813f0b7d007601d8669068a01b400f85b906e21ab411280550a32192402f8483005a0074312403b8cf601b4334803b1cde01a405d80b700a600ec1b883451cde00b404040b78e16007c05b810481770d141b8850f062201a44f0803b1cde005c0369257096639bc00080b19c4e4b742144069807639bc1a280690eaa07ac0f183e10aad01a61b9803b1cde005c9af806d0e160dc41a2821f04a500ee334837100da007c1b9803b269e01a40fe805b045a05cc3438689028101a601d8345002e01a44f080b1096502de13a82aa81631c2c1b8806d06e6495c10f8ffb0eaa17640f991eb036a05b2034c03b0cd21c2c1b883450696005c036801f06e602c4187821f08661bec7fd8015004604ec3aa81eb051e47ac034807503022b240c98bb0816300ec040c017096500ee32a801700da0dcc13d803b010207f453a9087215e0ec42a9903681031d5416c82dd01da081a01dc6690076014e02d82208077132c143803b0906014a01dc4af002e01b41b9925703e600ec77a4053889e0a2c226403ba3d615e47aa810706cd005e03681010076014c140804703461a8c1b980170699014e143828d07c2152c351801f03e21d542b282aa807701b400f8101007602040f6837324ae0dc40f281f103ba1d54582935f0d1202c404b82a500a6142c9538a71022e0fc2058c3710caa01b41b9925725ba02c42d280cb0926028a058d2dd0166169432683f104f6124a029c3450caa025c14981d100a639bc05b824b0afa1932040c57f0aea199c0f882aa80770404036801f03e2042c2b9810b09ca07941b8810103da01b400f837324ae1a640e580b102b2056c0cb82bd01e203bc04b80810b4a00ea058c10b0506139408081f10eaa412c0f2837103da01b41b99257069a) (ReplayFast.packedGroup 6 0x2a1c03385c31502165c02c8aad08862a1200ec5e300fa39bc0478541003a002404693e514f6445c029815509b502362a086c900260eea045c37700120dd2044c5450489021e7fa90b1210e086c7aa40858e161aa410140838c2e065201cc5b11e5200e47bd402182e20082040c00900a501f60db8bc6808b1bf42168908807b02cc012c0451cde011401e8024808b42847f680451f3e19d418c862f007641ca03cc5450cbd01160d3807921410096012804480f7069c03c403d807a0a1c1f0807b214219d483e8fed1f3e0c648398619007647142d48dad0926356c15c407b87c200f45678d61214100f6049803c80f305840048c56807b0a1c1f0805f007a1b82022c2892139009683e8eef00f2217c3e587f700f63e7c83e90a10186426429683c90c1600942318d610186426403e8187021a4f54022407d8cea4b042a3824504b6123496d807d069a0834176407980f23e7c03dd385214101e683e845b2142030c84c40778c1a217a022c147008a358484d4065806214ac03240718e06197441e835280db010c388405b808200fc4434045808a3d32028c18d02ea3e241598f948047001c1f0811e800f0f84028913d005e001a00dc0c701a5001e6df8051019e006c02880a7014a080414a83df0036029c0528201000e0834036833d0045006e1ef806d09ee029c05282010036228419e81f9004708cc127401b815602a4011801b08c60f7c147801f00a20f4c88b92cb0542142c07382790756101402d8d28800f07e4450800680db03441ef8e6f051e014489e81ed091211f4066829480d7041c06040678e2e023c00f84690c0501762438afc80b3023c58a8a6880a701645ad8053016601745a780670c862d7a033c05d169e0c14029805916b602cc322405d80a60d1c55a8029142608c402c8b5b00ce2d8437f805c80cf019c034c02905cd019e0298347156a00a4509823100b22d6c5af870100bb16345ac4029811e0314014405980a602cc02e8a1308fa2d7c02c8b4f090a2ad41fe84451ffa109c5b08b570796222c0348067168d01a61e585d30ca235cc16f80bf093e1c3408e406788fa2d7c02c8b4f00a602cc1cc87c110a6147a02cc05308fa2d7c02e8a1300ce1c641a38ab522b62d5c213805880cf019c2428ab480cf2d84029847d16be0174509842b00b1017602e8053011e2d8437f8091156a024c32a80b308fa2d7c21283cb16e62d3c7fe83990f823b145a38d7316b20b7c0b08153088e00149be807a80bb024455a8053016611f45af83fd169e0166a05833d168d014e0298a1301260b4c5b1405396b2014c02c8b610856019c5a3805d156a1c140e08e3280cf019c1a08b6280cf01745a78b63156a01645b0848316b22d6c0b880b302a6008202ec48b16c5016602c834916c501665b1805901fa2d5a02cc08f1426014c21393ab169d014e5af848716c5013600090b1056a416a01ac035143d011e13f8241040a102c2378218807b4fcc249403b80a600ec19a800c80771acc35f803b26ae1aa4029806d007a4f549c68091011e024c023850d0a7218a41f3848d0dba2472023c0930c3209841758523066219d414780930dd24d5c048808f0c3209842b383d902be05f419e805d0b421db402682ac807b00ec01e936f023d00f6059803b012201b40b080f90c324bec35f86bd0d320164023816701d22d2c168803d1f4e3e4c7888f9b0a622872023c059007601b404880530c324bec35986bd02863fec8f184712786194406a8115044e0f2402340598c324bec35f922f1106186497d86bf245e00ec048806d02c203a416b404785fa1884033403b8c320f24004803b06ea0cf4029403b8d7a011c01d800905fa0d841b7806b00d2022c8d6805880d71af435f803b0012014c30c92fb0d660dbc1b080b300d6091c34f830704c20804077862105e101ae1b7836105fa01a60878a7100cf02cc5938ac5175a0534043831c80a71af430c8313002a09a4029938b06de02449c040538c3200ec35f805327160dbc1b082150d661aa4004826100d20ac40eb850b079e01ac53580670b4901a630c831327160d84034841508d501a630c803b0d7e014c9c5836f06c20854359800904c201a4291862900d629ac2d28247069901ae0598b27175a2f0c0718bbe80d319d407f405380a64e2c1b786bf0d66098427e8247041e01a42c1834c80d31acc354800d03ae10640b14053a7160dbc1b0803b0d661aa413080b30d3e06cc2e983cf0561011e30c804700a60c52023c04700a7005489e40479cde0d841a7803b00121a64023805b14e2014c24593c9148a3e9c7888f791f26164414e913f0261014e30c92b0808f186418985450d7e1acc3548261050a09342884045839e3e7a01dc00901a100b65018ff2802f085c35f81f48013005c35e80088007000c104400d8d661aa408e4009801a002400b837324ae011401d804706e21acc128811d005a037c1408076808f1aa400b403b8076005a022c00d002e01b400f85470d661aa4158403b801a09aa016c28f03ae1bda006c045005a0034036837324ae00ec2c385a50512124a022c01700a600b400680450a72445a022c1ed0172016c00b806d06e6495c59e81330c92295407484b91912319464d837f14f500ee17880a2805b177c00b806d003e003429c82eb0bae160c2e9800906e6495c016400d8012))) (q (q (ReplayFast.packedGroup 6 0x486c7c48c570d7e408422c867500f2406a00bcc5707a6486c92b801700e6376c17840359eb23c6c18c8f2e804301b401a80208103002400d40758166001c00d81f303da020433a80748103001c00d800903e607b4317807480c7018c982402d805a421200cc0191e4501ce00c811680b300647ed404580324902017c019150100ae00c8a8280530064515401f803229fa00dc0d1003300bc24392690052007c017925700be02440f993570dae00ac00d8019010100ae0e6876312e6244c4d4841303f6257200dc01f03da0324049809100364e04015402f803e08fc042401f80be00f40498091011e01cc934802f00b2011404681c90166014c659938d00ae13340a78675091a32d41e5801f0e4a26042f681611f4d0236048800c808b024c02c802f24d202e4039803d0122023c9c684cd0cea12341e584250e66076452e822909f212fc022408580be00f40498084803f024c124805f003e2dcc03982f1007901ce039872b0126358401740738122121c03940858ef205ac00f81c505e1020623e802280fb01040ab866b0fa238941db90ac809f013c068804f27aa4fcc73780b303e601d653a8056809f024c027811e80e33fc47e98ff31fce17b4587406f8bda0a8a034c05f24cd016e6af8d5080b300740174049801a05340294047949a3de2010c05b1ef500760238091001a161c05986710ace007423e8057009218bc395925702d212bc0298059029e00844c0886508c10126167862e803b011c034803d07ca00741248b73003e0bc200ec0470122161c01e83d90ce214e4024872512e610bc00e86e90c2e0fda024c047012204dc2c3803d01660f6433885390ace26040ec89a5003a186402440478b0e00f405986710ace01bc0388047263215ec42c87c704e62b541cc8a80808f02cc23e848924ae011c02b8053021e053c010898118da39546334021816632e4654802118dd01c6338862e80df19c406b862e80cf154c17c405780e2019c64e858700ae180a033c071007a178c2be806701a201bc059848902c20b44788406780e200f42f1857d0166121c92b806702fe4c1a038cbbf011e02440388c9d001a01d402992690172006409c8c6511721ff203ac07101262efc11f801e80e7069402940698b0e01a2022c14f0089017e008805f00e3024c01786bd011e046a034c6bd0ce5019e2818bbe808700dc0218ed6802f083c00b405d806e2c3a01cc14b007100d6021803480b308a411540498cf609da022c81b10321d443ac818f03fe074a006c0b3001a016457c804915d201149948ffc808b01640228067047e0174059804915d201644fc8af880cf27dc57d804915d2111457c4049958a016457c800d15fe011457d806713ee48ec024805280cf003457f804515f62b1402c8af904920d2402e806700a60db419e81da80cf08bc26085ad05921b3c5cf405d80b22be4022927901c101662438047808e014c00681a48093003419e834906da076a023c04715d21c6c579800d15fe121c96d847d19a62bf42578af515ee18ec33f816523b1011e0068aff158a011c4fb84490f82214c23e848715ea2bf431d93fe808f0034562804502fe090c049801f85c2047a006cac5008a2bec02c8ae900ba495c02987fd0f8a1d7c006816915ee10dc579400d958a0164574804515f6017492b80530ffa1f04429804715fa003438389f701a211f457a863b0092007c32b4049817a3daa006c05915d2011457d80b300ba495c02992490f8a1d7c11588c915e64c5457b86bf00760dd492880490c0a02d42d38299010a00341808afc80bb011c059805915d22be41cc87c5103e2bf457984f90101016602280c4808f00240238ae306de2ba42438af900a62b142848af2808f121c0048af900a608bc0d8804515f61c140598af3097e057455e829b0eb2177439987bf012603ac1cc918315d10116022804706e6014c04789f7158a02f4068836f016601642c38f550d7a29c40fb823b0d8d0166022804706e6014c04789f7158a02f406880b31eaa023c022804706e6034402989f7158a02f40598e6f1e961afc9c28f4f1e2211745794047808a011c0348af8808f2bfc022805906da2b8c0238681011e27dc11c92ec80b32bfc0298ac5011e27dc0228719016602f43a1915b15e1015e008805e808b011457c8ae901662bcc02b921115fd015e0228af315f22ba4059800923f6014a023c4bd15e501162c38045161a2bc2022c0450022499a022c08f13ee0374574848715fa1c0c2c385e301662b141548ad9008a014c05e8ae102221f043de807510061e241f382cd08fa0ef457a863b24ea017c038832714a60b8a022c08f13ee08dc0598d2f24ae4a7c57b8aff095e011200fc0f90bc6177402e8ac515d21c1c0238053046e17b405e82c504c61ff43de87890f8a1d142f485e30ace02cc00f80db10ba4a2c282404781f2178c2ee847d15ea2ba411b848724ae2bf402b8afe803f03e43368ad9015e4dda00ec2eb085d00460088d05003a02cc01283e1000e02cc7aa81071de9004600e80f90022007c2a083c50b260bdc11640118a822ab42e885d507c20eec73780110daa0c8a011c0b317922f045d686451589007600e854102fe0f142c992850b7e00242908023145603442a080b327ca0eec53d8e6f002a096436c86c10d7a011c039401d8b0e023c2a085ab003a) (ReplayFast.packedGroup 5 0x1041cf805f050e000c77a804d206e09540308b67161e019c7f180270f9617942f5815322761c7c03b8db901b23b143c682ca809b09ec019c03100be000c7fa8033210d00fe018908705123fd402f80030067086c03a8f5480630f7c737805f000600147fa803f096642bc1e983e1211e00940568e971eaa0a3c0268739037d006602f8deb0006098c00c807b010e0f7c85780ad0049006603d8f548007000c03d90b0801f37ac001c003215a00748584003a162014c0928019210a3e9c5b387d50e6e1f2c89d8051073e3bcc0198e1900d63fcc036903504aa0184033805d1afe36e4018807f0dfe0c8431e82c701b63d4c0c4818b00c61964007871f10ae416404f800280db01ac13d8ff280d7014c8428fa70ace098c50183a90c3201ac03683dd1a160cc417a90a500c6291c22d81cb06da30ac03e406d8032098c21d406b80a2014c00c8ef31ea618840188d0b2069014602980191de601b47f990b10752186403a80511bba01ac3108d0a80db09ec035c053024a00648428ef31fc640d2029ce6f00a5018e096812b214a45ec83b405387520224858401987ca0f841ed8287004a4234858867500a6025414090351fe63e9c3e587d50e4244ec3ba8d9f04de4e84031909506420b1c1d48585069a186419e839b22be0c440fc801880a742147d38041216200748568125076501463b987d31b8e4212018c55301f6040c083803100c2095470c8125210a0e7c17c8855161e009c37f87cb227635fc136816f2602210c42487a90006070c0978098806b0a1c396402f9cde420a014c36103760cf4045401f80d201ca00bc03100d5004e62b8e6f0a8a4dac1ef800724360ebc35f8013005e007c15f801700a602b401483f9039e3b3a014c2bf020e00a200fce6f0026315c01d921b07a60f7c008801f006a430200fcc570d7e15149b5801124363c147688057003e11647804035806a42d418c8fb4806b15bc1d4402f9cde004c62b803b2436001c008802f1e3e0c647ad402f802239bc00383df0026315c35f803b0d3215149b583d324360144017803480a3445478a8f1d03423a5c2c780510b7a3c5a017c0571cde001c0098c570076116400f83191ead007e33a80788027315c35f80072436004c7978f0b0cea015c22c80791e59004e0368c570d7e15149b5921b0cea015c00981071dba3b2422c80791db5004e62b86b30d7e44f400983d307be004400f901f200a17b4151802b0bfe402a00fc0570cea315c35986a90d7e44f400983d307be001c008921b003e17fc01585ed1f0e116403c9018803f007c02981cf06363dfc0378f7c803f495c92a802f0962007a036c0570022)) (q (ReplayFast.packedGroup 4 0x19d40008003092a39bc24580570b1216ac24a8001215e421c0068001050e3bd40a9827b0025001600280090091001600b802100020012010c00100be000c00b8699003a3e940408f1109a60adc15f82871cde0c7c765817b1f3609ec3cd81911f1a1e2432791bd0cc1005e00481608027028481b400b8022002c0098e6f1dd9004e009800b0022005c6df93d5210d005e02f8003004a09ec737902b00ca3d2a009c00b005e0042005c01100be000c01285310016013c13d80128017017c001827b009e00942f685310042371c01b805d0faa1f340c88f370e7a1c8c08384ff23c20aec0058b29002d00867718b111d81004e7788f51064a40ca008c0250022004c7f380431fe23f9c014807b1fe9004e009802100be000c01285ed0055008602f8003004a004c008801900420a3c014849109aa099c19881be8053017c00185ed03221a6462b80048027006427090af0076315a008c02500263bd402f80071eaa009408380311fe200440144031804a000c05690ae805701a45e3402980d200aa013c6ed1fd1004600885ed00050016013905b000a017c00185910062421c01f90af0a5a010403a8f55022600a404d8dc5069e367434c81cb06f500a684380411eaa1d1c0aa84ec804f0014014804b02560a440198031210e00fc857852d000a) (q (ReplayFast.packedGroup 3 0x647f3400794a600041328070800b00f4000801e800700f402f83db07c20f9414080b3050e00046f5800f004e01540388e970069000602f800d000e003402280050012003402b8d390002000c009801708ca11740e340058012003402b8d39000203a453a84c3000a020c680801500b1001602b80010012003469c8a75000a1fc2006c00d00260024002862f09290026004801300be1254009801d00020042004c057000e069c000801b008a00240ea8a74802f004c0008046802306b400840138002004c00b8289215d005e0008567050e002a009c013000a016c009800527aa00343174013812a0a24000800a801b) (ReplayFast.packedGroup 1 0x50002121c23e8489000602cc01181350015000e1ed83e107ca000c01e805f05020a1c00080b3004e00b401a8dfb106e1dd400380390a4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31605 : (runProg 6 (evenMask 217) (s31605,get4 s31605 0) p31605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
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
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h58 h84 h86 h88 h90 h92 h94 h100 h102 h104 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,Z7255,(R u1 Z3 1)⟩,⟨(R u15 Z732 15),Z4747,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),Z5451,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2907 u88 88),(R Z6350 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3980,(R Z7527 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4872 u38 38) u102 102),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u108 Z2275 108),Z5744,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3128 63),(R Z6626 u58 58),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z360,(R Z4256 u86 86),(R Z7830 u104 104),Z360⟩,⟨(R u26 Z1239 26),(R Z5029 u106 106),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u49 Z2514 49),Z5966,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z6872,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4544,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5320 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6164,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3524,(R Z7046 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z7288,(R u65 Z27 65)⟩,⟨(R u79 Z754 79),Z4767,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2028 u104 104),(R Z5491 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z6400 u58 58) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4020,(R (R (R Z7551 u58 58) u88 88) u104 104),(R u1 Z212 1)⟩,⟨Z1064,Z4895,Z1064,Z1064⟩,⟨Z2339,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2339,Z2339⟩,⟨(R (R Z3199 u30 30) u58 58),(R Z6670 u58 58),(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4288 u86 86) u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1341,(R Z5075 u86 86),Z1341,Z1341⟩,⟨(R u113 Z2536 113),(R Z6027 u58 58),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z6900 u58 58),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4610 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5352 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6202,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3569,(R Z7089 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z7364,(R u1 Z44 1)⟩,⟨(R u79 Z787 79),Z4802,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2107,(R Z5635 u106 106),Z2107,Z2107⟩,⟨(R u127 Z3045 127),(R Z6447 u58 58),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4060 u86 86),Z7630,(R Z269 u38 38)⟩,⟨(R Z1100 u30 30),(R Z4940 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2364,(R Z5818 u106 106),Z2364,Z2364⟩,⟨(R u94 Z3223 94),(R Z6717 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1427 92),Z5098,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2573 113),Z6080,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R Z6939 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z656 79),(R Z4652 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1783,Z1783⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6238 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3616,(R Z7155 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R Z7422 u58 58),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4840 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5706,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3099,Z6572,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z318 15),Z4114,(R Z7779 u104 104),(R u15 Z318 15)⟩,⟨Z1184,Z4988,Z1184,Z1184⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5853,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6763 u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4482,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u94 Z1478 94),(R (R Z5162 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2635 113),Z6118,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z7007,Z3458,Z3458⟩⟩,⟨⟨(R u94 Z705 94),Z4716,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5404 u86 86),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2855,(R Z6292 u58 58),Z2855,Z2855⟩,⟨Z3661,Z7198,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z7264 u58 58),(R u1 Z7 1)⟩,⟨(R u15 Z741 15),(R Z4752 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1978,Z5460,Z1978,Z1978⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6368 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u84 Z181 84),(R Z3988 u86 86),(R (R Z7532 u88 88) u104 104),(R u84 Z181 84)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z4876 u106 106),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3152 127),(R Z6632 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z369,(R Z4268 u86 86),(R Z7841 u58 58),Z369⟩,⟨Z1274,(R Z5038 u106 106),Z1274,Z1274⟩,⟨(R u49 Z2524 49),Z5978,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R Z6883 u58 58),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z567,(R (R Z4592 u38 38) u102 102),Z567,Z567⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5325 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6168 u58 58),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3536,Z7051,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R Z7292 u58 58),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R Z4788 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2040,Z5507,Z2040,Z2040⟩,⟨Z3002,Z6416,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z226 65),Z4032,(R Z7562 u88 88),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),Z4901,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2344,(R (R Z5805 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u94 Z3210 94),Z6696,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4297 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1362 u28 28),(R Z5080 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2541,Z6034,Z2541,Z2541⟩,⟨Z3325,Z6907,Z3325,Z3325⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4618 u38 38) u102 102),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5360 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6210,Z2750,Z2750⟩,⟨Z3575,(R (R Z7094 u58 58) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R (R Z7382 u58 58) u104 104),(R u65 Z64 65)⟩,⟨(R u79 Z792 79),Z4811,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2122,Z5650,Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6538,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z284,(R (R Z4086 u38 38) u102 102),(R Z7747 u58 58),Z284⟩,⟨Z1130,(R (R Z4945 u86 86) u106 106),Z1130,Z1130⟩,⟨Z2378,Z5823,Z2378,Z2378⟩,⟨(R u63 Z3234 63),Z6731,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4436 u38 38) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5120 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u113 Z2577 113),Z6096,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3418,(R Z6946 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z669,Z4676,Z669,Z669⟩,⟨(R Z1789 u36 36),(R (R (R Z5388 u38 38) u86 86) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),Z6256,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3620,(R Z7162 u58 58),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,Z7484,(R u65 Z118 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4850 u38 38) u102 102),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2212 u44 44),(R (R Z5720 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6588,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u79 Z334 79),Z4142,(R Z7786 u58 58),(R u79 Z334 79)⟩,⟨Z1191,(R (R Z5003 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5864,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z6790,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨(R u94 Z1482 94),(R Z5173 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2652,Z6136,Z2652,Z2652⟩,⟨Z3465,(R Z7020 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z711 94),Z4724,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1871,(R Z5410 u86 86),Z1871,Z1871⟩,⟨Z2865,Z6310,Z2865,Z2865⟩,⟨Z3680,(R Z7206 u88 88),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R Z7275 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),Z4757,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2002,(R (R (R Z5474 u38 38) u102 102) u106 106),Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z185 100),Z4002,(R (R Z7539 u88 88) u104 104),(R u100 Z185 100)⟩,⟨Z1023,Z4880,Z1023,Z1023⟩,⟨Z2300,(R (R Z5793 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z6648 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z374,(R Z4272 u86 86),(R Z7852 u58 58),Z374⟩,⟨(R Z1283 u90 90),Z5048,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2528 113),Z5996,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R Z6887 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4598 u38 38) u102 102),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1606,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2707 49),Z6176,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,(R Z7067 u58 58),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R Z7316 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z4793 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5605,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6428,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4038,(R (R Z7566 u58 58) u88 88),(R u65 Z237 65)⟩,⟨Z1080,Z4906,Z1080,Z1080⟩,⟨Z2349,(R (R Z5810 u38 38) u102 102),Z2349,Z2349⟩,⟨Z3215,(R Z6706 u58 58),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z426 1),(R Z4304 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 Z1369 92),(R Z5085 u86 86),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2547 49),Z6044,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z6914,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),Z4628,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5366 u86 86) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2775,Z6222,Z2775,Z2775⟩,⟨Z3591,(R Z7136 u58 58),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R Z7401 u88 88),(R u65 Z68 65)⟩,⟨Z811,(R (R Z4829 u38 38) u102 102),Z811,Z811⟩,⟨(R Z2133 u106 106),(R (R Z5677 u38 38) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z6556,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4096 u106 106),(R (R Z7753 u58 58) u104 104),(R (R Z297 u86 86) u102 102)⟩,⟨Z1168,(R Z4949 u86 86),Z1168,Z1168⟩,⟨(R (R Z2396 u102 102) u106 106),Z5832,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),Z6746,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u26 Z473 26),Z4454,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1464,(R Z5141 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2597 49),Z6102,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z6956 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z692 u30 30),Z4694,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1817,(R Z5393 u86 86),Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z6272,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3637,(R Z7172 u58 58),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R Z7491 u88 88),(R u65 Z129 65)⟩,⟨(R u84 Z948 84),Z4854,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z2219 108),(R (R Z5724 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3111 108),(R Z6598 u58 58),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4158,(R Z7801 u104 104),(R u79 Z343 79)⟩,⟨Z1198,(R (R Z5021 u38 38) u102 102),Z1198,Z1198⟩,⟨(R Z2476 u44 44),Z5872,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3262 127),(R Z6803 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4512,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1536 94),Z5187,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6144 u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3491,Z7034,Z3491,Z3491⟩⟩,⟨⟨(R u94 Z716 94),Z4738,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1891,(R Z5414 u86 86),Z1891,Z1891⟩,⟨Z2874,Z6328,Z2874,Z2874⟩,⟨Z3689,(R Z7212 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7280,(R u65 Z23 65)⟩,⟨(R u79 Z749 79),Z4763,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2022,(R (R Z5479 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u113 Z2947 113),(R Z6393 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4008,(R (R Z7546 u88 88) u104 104),(R u1 Z199 1)⟩,⟨Z1045,(R Z4887 u106 106),Z1045,Z1045⟩,⟨Z2318,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2318,Z2318⟩,⟨Z3177,Z6660,Z3177,Z3177⟩⟩,⟨⟨Z380,(R Z4284 u86 86),Z380,Z380⟩,⟨(R u26 Z1296 26),Z5054,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2532 113),Z6018,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R Z6894 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4605 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1631 u28 28),(R Z5348 u86 86),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2731 113),Z6194,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3550,(R Z7082 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7325 u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R Z4797 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2086,(R (R Z5622 u38 38) u102 102),Z2086,Z2086⟩,⟨(R u63 Z3019 63),Z6440,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z247,Z4044,(R Z7611 u58 58),Z247⟩,⟨Z1088,Z4918,Z1088,Z1088⟩,⟨Z2355,(R (R Z5814 u38 38) u102 102),Z2355,Z2355⟩,⟨(R u94 Z3219 94),(R Z6711 u58 58),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4312 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 Z1376 92),Z5090,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2569 113),Z6064,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,Z6930,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),Z4638,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1754 100),(R Z5370 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2790,(R Z6230 u58 58),Z2790,Z2790⟩,⟨Z3596,Z7146,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z87,Z3864,(R Z7409 u88 88),Z87⟩,⟨(R u49 (R u1 Z831 1) 49),Z4834,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2143,(R Z5690 u106 106),Z2143,Z2143⟩,⟨(R (R (R Z3094 u28 28) u44 44) u58 58),Z6564,(R (R (R Z3094 u28 28) u44 44) u58 58),(R (R (R Z3094 u28 28) u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z302 15),Z4106,(R Z7765 u58 58),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R (R Z4957 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5843 u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),Z6754,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z486,Z4462,Z486,Z486⟩,⟨(R Z1468 u30 30),(R (R (R Z5158 u38 38) u102 102) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2622 113),Z6110,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z6967,Z3452,Z3452⟩⟩,⟨⟨(R Z696 u30 30),Z4708,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5399 u86 86) u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2847 127),Z6286,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3644,(R Z7188 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z152,Z3959,(R (R Z7500 u58 58) u88 88),Z152⟩,⟨Z969,(R (R Z4868 u38 38) u102 102),Z969,Z969⟩,⟨Z2229,(R Z5735 u106 106),Z2229,Z2229⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6608,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z353,Z4174,(R Z7817 u58 58),Z353⟩,⟨(R Z1205 u20 20),(R (R Z5025 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2492 108),Z5942,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3266 63),(R Z6866 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4530,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5315 u86 86),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2684,Z6156,Z2684,Z2684⟩,⟨Z3501,(R Z7039 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z727 15),Z4743,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,(R (R Z5434 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2880,Z6340,Z2880,Z2880⟩,⟨Z3703,(R Z7226 u58 58),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7256 u58 58),(R u1 Z4 1)⟩,⟨(R u15 Z734 15),Z4748,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1922 u102 102),Z5452,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6352 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z174 100),(R Z3985 u86 86),(R Z7528 u88 88),(R u100 Z174 100)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z4873 u38 38) u102 102),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5747,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3140 63),(R Z6627 u58 58),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z364,(R Z4262 u86 86),(R (R Z7831 u58 58) u104 104),Z364⟩,⟨(R u26 Z1242 26),Z5030,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u49 Z2515 49),Z5968,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z6878,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4546,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5321 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2690 100),(R Z6165 u58 58),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3527,Z7047,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7289 u58 58),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R Z4784 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,Z5496,Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z6410,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4024 u106 106),(R Z7553 u88 88),(R u1 Z213 1)⟩,⟨(R Z1070 u86 86),Z4898,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2340,(R (R Z5802 u38 38) u102 102),Z2340,Z2340⟩,⟨(R (R Z3200 u30 30) u58 58),(R Z6671 u58 58),(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4290 u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1355,(R Z5076 u86 86),Z1355,Z1355⟩,⟨(R u113 Z2537 113),(R Z6028 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z6901,Z3320,Z3320⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4612 u38 38) u102 102),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),Z6204,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3570,(R Z7091 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,Z7366,(R u1 Z45 1)⟩,⟨(R u79 Z788 79),(R (R Z4804 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2108,Z5640,Z2108,Z2108⟩,⟨(R u127 Z3049 127),(R Z6448 u58 58),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4070,(R Z7631 u58 58),(R Z270 u38 38)⟩,⟨(R Z1101 u30 30),(R Z4941 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2367,(R Z5819 u106 106),Z2367,Z2367⟩,⟨Z3224,Z6728,Z3224,Z3224⟩⟩,⟨⟨(R u65 Z452 65),Z4422,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5099,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u113 Z2574 113),Z6088,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3395,Z6943,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),(R Z4656 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5385 u38 38) u86 86) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6240 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3617,(R Z7156 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7471 u104 104),(R u1 Z92 1)⟩,⟨Z864,Z4845,Z864,Z864⟩,⟨Z2189,(R (R Z5717 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u108 Z3100 108),(R Z6574 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4118,(R Z7780 u104 104),(R u15 Z320 15)⟩,⟨Z1185,(R (R Z4993 u38 38) u102 102),Z1185,Z1185⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5855,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6765 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4484,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1479 94),(R (R Z5163 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2636 113),Z6130,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7013,Z3460,Z3460⟩⟩,⟨⟨(R u94 Z707 94),Z4718,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1860 100),(R Z5405 u86 86),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2859,(R Z6294 u88 88),Z2859,Z2859⟩,⟨Z3663,Z7200,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,Z7268,(R u1 Z8 1)⟩,⟨(R u79 Z742 79),Z4753,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1980,Z5461,Z1980,Z1980⟩,⟨Z2912,(R Z6370 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u100 Z182 100),Z3992,(R Z7535 u88 88),(R u100 Z182 100)⟩,⟨(R u84 Z1012 84),Z4877,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5790 u38 38) u102 102),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3153 127),(R Z6640 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z370,(R Z4269 u86 86),(R Z7842 u58 58),Z370⟩,⟨Z1277,(R Z5039 u106 106),Z1277,Z1277⟩,⟨(R u113 Z2525 113),Z5990,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z6884,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z576,(R (R (R Z4593 u38 38) u102 102) u106 106),Z576,Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5326 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z6170,Z2700,Z2700⟩,⟨Z3538,(R Z7052 u58 58),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R Z7310 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2050,(R (R Z5589 u38 38) u102 102),Z2050,Z2050⟩,⟨(R Z3012 u106 106),Z6418,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4034,(R (R Z7563 u58 58) u88 88),(R u65 Z227 65)⟩,⟨Z1075,Z4902,Z1075,Z1075⟩,⟨Z2345,(R (R Z5806 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3211,(R Z6700 u58 58),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z414 1),(R Z4298 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1363 u28 28),(R (R Z5081 u86 86) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2542 49),Z6036,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z6910 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),(R (R Z4620 u38 38) u102 102),(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5361 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6212,Z2753,Z2753⟩,⟨Z3578,Z7104,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R Z7387 u58 58),(R u65 Z65 65)⟩,⟨(R u79 Z793 79),Z4812,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2125,Z5651,Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z6540,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4088 u38 38) u102 102),(R Z7748 u104 104),(R Z294 u86 86)⟩,⟨Z1153,(R Z4946 u86 86),Z1153,Z1153⟩,⟨Z2384,Z5824,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z6734 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u26 Z469 26),Z4438,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5124,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2593,(R Z6098 u58 58),Z2593,Z2593⟩,⟨Z3420,(R Z6949 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z671,Z4678,Z671,Z671⟩,⟨(R u100 Z1796 100),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2815 63),Z6260,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,(R Z7169 u58 58),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,Z7486,(R u65 Z126 65)⟩,⟨Z917,Z4851,Z917,Z917⟩,⟨(R Z2214 u44 44),(R (R Z5721 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3108,Z6592,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z335 79),Z4144,(R Z7793 u58 58),(R u79 Z335 79)⟩,⟨Z1192,(R Z5005 u106 106),Z1192,Z1192⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5869,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z6791,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4498,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,(R Z5174 u106 106),Z1499,Z1499⟩,⟨(R (R Z2670 u20 20) u36 36),Z6138,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3467,(R (R Z7021 u58 58) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z713 94),Z4733,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1885,(R Z5411 u86 86),Z1885,Z1885⟩,⟨Z2870,Z6312,Z2870,Z2870⟩,⟨Z3683,(R Z7207 u88 88),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,(R Z7276 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R (R Z4759 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2015,(R (R Z5476 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z6380 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4005,(R Z7542 u88 88),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1025,Z4881,Z1025,Z1025⟩,⟨Z2303,(R (R Z5794 u38 38) u102 102),Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R (R Z6649 u58 58) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z375,(R (R (R Z4278 u38 38) u86 86) u102 102),Z375,Z375⟩,⟨(R Z1285 u90 90),Z5051,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2529 113),(R Z6002 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z6891,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4600 u38 38) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5344 u86 86),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u49 Z2717 49),(R Z6178 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3545,(R Z7068 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R Z7317 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R Z4794 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5618 u38 38) u102 102) u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6434,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4039,(R Z7596 u58 58),(R u65 Z238 65)⟩,⟨Z1082,Z4910,Z1082,Z1082⟩,⟨Z2351,(R (R Z5811 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u94 Z3216 94),(R Z6707 u58 58),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4306 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1370 92),(R Z5086 u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2548 49),(R Z6046 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,Z6915,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z622 15),Z4632,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5367 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2776 u38 38),Z6224,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3593,Z7139,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R Z7402 u88 88),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4830,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2134 u106 106),(R (R Z5678 u38 38) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6558,Z3068,Z3068⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4098,Z7755,(R (R Z298 u86 86) u102 102)⟩,⟨Z1171,(R Z4950 u86 86),Z1171,Z1171⟩,⟨(R Z2397 u106 106),Z5833,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3242 63),(R Z6747 u58 58),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4456,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1465,Z5144,Z1465,Z1465⟩,⟨(R u49 Z2598 49),Z6104,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,(R Z6957 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z693,Z4696,Z693,Z693⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5394 u86 86),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2840 127),Z6280,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3639,(R Z7174 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R (R Z7494 u88 88) u104 104),(R u65 Z130 65)⟩,⟨(R u84 Z949 84),Z4855,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 Z2223 108),(R Z5725 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u92 Z3112 92),(R Z6599 u58 58),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4164 u106 106),(R (R Z7802 u58 58) u104 104),(R u79 Z344 79)⟩,⟨Z1202,(R (R (R Z5022 u38 38) u102 102) u106 106),Z1202,Z1202⟩,⟨(R Z2477 u44 44),Z5887,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),(R Z6804 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4518 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1542 94),Z5190,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u84 Z2680 84),Z6146,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3495,(R Z7035 u58 58),Z3495,Z3495⟩⟩,⟨⟨(R u94 Z717 94),Z4739,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1893 u38 38),(R Z5415 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2875,Z6334,Z2875,Z2875⟩,⟨Z3690,(R Z7213 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z7281,(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4764,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2024 u104 104),(R (R Z5480 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6394 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4014 u38 38) u102 102),(R (R Z7548 u88 88) u104 104),(R u1 Z200 1)⟩,⟨Z1046,(R Z4888 u106 106),Z1046,Z1046⟩,⟨Z2329,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2329,Z2329⟩,⟨Z3185,Z6664,Z3185,Z3185⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4285 u86 86) u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z5055,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u113 Z2533 113),Z6020,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),Z6897,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4606 u38 38) u102 102),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u94 (R u92 Z1644 92) 94),(R Z5349 u86 86),(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u113 Z2732 113),Z6196,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3563,(R Z7085 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R Z7331 u58 58),(R u1 Z41 1)⟩,⟨(R u15 Z768 15),(R Z4798 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2095,(R (R Z5623 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z6442,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z250,Z4046,(R Z7615 u104 104),Z250⟩,⟨Z1089,Z4919,Z1089,Z1089⟩,⟨Z2358,(R (R Z5815 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3220,(R Z6712 u58 58),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4334 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z5091,Z1393,Z1393⟩,⟨(R u113 Z2570 113),Z6066,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R Z6931 u58 58),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),Z4640,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5371 u86 86),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2800 u102 102),(R Z6231 u58 58),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3613,(R Z7151 u58 58),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R (R Z7410 u58 58) u88 88),Z88⟩,⟨(R u113 (R u65 Z847 65) 113),Z4835,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2145,Z5702,Z2145,Z2145⟩,⟨(R (R (R Z3095 u28 28) u44 44) u58 58),(R Z6566 u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z308 15),Z4108,Z7766,(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),Z4963,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2401,(R Z5844 u106 106),Z2401,Z2401⟩,⟨(R u127 Z3250 127),Z6758,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z496,Z4470,Z496,Z496⟩,⟨(R Z1469 u30 30),(R (R Z5159 u38 38) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2632 113),Z6112,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3454,Z6969,Z3454,Z3454⟩⟩,⟨⟨(R Z697 u30 30),Z4710,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5400 u86 86) u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2849 127),Z6288,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3645,Z7193,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3974,(R Z7522 u88 88),(R Z163 u36 36)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2241,Z5738,Z2241,Z2241⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6616,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z354,Z4176,(R Z7819 u104 104),Z354⟩,⟨(R Z1208 u20 20),(R (R Z5026 u38 38) u102 102),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2493 108),Z5946,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3267 63),(R Z6867 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4534,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5316 u86 86),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u100 Z2685 100),Z6158,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3505,Z7043,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z728 15),(R Z4744 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,Z5440,Z1912,Z1912⟩,⟨Z2883,Z6344,Z2883,Z2883⟩,⟨Z3708,Z7251,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7261,(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4749,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R (R Z5455 u38 38) u102 102),Z1923,Z1923⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6362 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u84 Z175 84),(R Z3986 u86 86),(R Z7529 u88 88),(R u84 Z175 84)⟩,⟨(R u84 Z1006 84),(R (R Z4874 u38 38) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5750,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3149,(R Z6628 u58 58),Z3149,Z3149⟩⟩,⟨⟨Z365,(R Z4264 u86 86),(R (R Z7832 u58 58) u104 104),Z365⟩,⟨Z1248,Z5032,Z1248,Z1248⟩,⟨(R u49 Z2517 49),Z5970,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3272 63),Z6879,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z562,Z4550,Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5323 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2691 84),(R Z6166 u58 58),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3530,Z7049,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3765,Z7290,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R Z4786 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2038,Z5503,Z2038,Z2038⟩,⟨Z2961,Z6412,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),Z4028,(R Z7555 u88 88),(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),Z4899,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2342,(R (R Z5803 u38 38) u102 102),Z2342,Z2342⟩,⟨(R Z3201 u30 30),(R Z6672 u58 58),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4292 u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1356,(R Z5077 u86 86),Z1356,Z1356⟩,⟨(R u113 Z2538 113),Z6030,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z6902,Z3321,Z3321⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4614 u38 38) u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5356 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6206 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R Z7092 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7380 u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z789 79),Z4809,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2109,Z5647,Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6534,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4074,(R Z7632 u58 58),(R Z272 u38 38)⟩,⟨(R Z1102 u30 30),(R (R (R Z4943 u38 38) u86 86) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2374 u38 38),(R Z5820 u106 106),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3232 63),Z6729,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,Z4426,Z455,Z455⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5100,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u113 Z2575 113),Z6090,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,Z6944,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),(R Z4660 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5386 u38 38) u86 86) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6242,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3618,(R (R Z7157 u58 58) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R Z7472 u104 104),(R u1 Z104 1)⟩,⟨(R Z887 u20 20),Z4846,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2203,(R (R (R Z5718 u38 38) u102 102) u106 106),Z2203,Z2203⟩,⟨(R u92 Z3101 92),Z6578,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4126 u86 86),(R (R Z7781 u58 58) u104 104),(R u79 Z328 79)⟩,⟨Z1186,Z4998,Z1186,Z1186⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5858,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),Z6777,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4486 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1480 94),(R (R Z5164 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2645,Z6132,Z2645,Z2645⟩,⟨Z3462,(R Z7015 u58 58),Z3462,Z3462⟩⟩,⟨⟨(R u94 Z709 94),Z4720,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5406 u86 86),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2860,(R Z6296 u88 88),Z2860,Z2860⟩,⟨Z3665,(R Z7201 u58 58),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,Z7270,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z4755,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,Z5462,Z1989,Z1989⟩,⟨(R u49 Z2927 49),(R Z6372 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3998,(R Z7537 u88 88),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4878,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5791 u38 38) u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3154 127),(R Z6642 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z371,(R Z4270 u86 86),(R Z7850 u58 58),Z371⟩,⟨Z1280,Z5044,Z1280,Z1280⟩,⟨(R u113 Z2526 113),Z5992,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),Z6885,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z586 u28 28),(R (R (R Z4594 u38 38) u102 102) u106 106),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5340 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2705 49),Z6172,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3539,(R Z7054 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R Z7311 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R Z4791 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5595,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z3013 u90 90),Z6420,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z232 65),Z4036,(R Z7564 u88 88),(R u65 Z232 65)⟩,⟨Z1077,Z4903,Z1077,Z1077⟩,⟨Z2347,(R (R Z5807 u38 38) u102 102),Z2347,Z2347⟩,⟨(R u94 Z3212 94),Z6702,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4299 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1364 u28 28),(R Z5082 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2544 49),Z6038,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,Z6911,Z3328,Z3328⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R Z4621 u106 106),(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,Z6218,Z2768,Z2768⟩,⟨Z3579,(R Z7106 u58 58),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7396 u58 58),(R u65 Z66 65)⟩,⟨(R u79 Z794 79),Z4826,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2130 u106 106),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6542 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4090,(R Z7751 u104 104),(R Z295 u102 102)⟩,⟨Z1154,(R Z4947 u86 86),Z1154,Z1154⟩,⟨Z2390,Z5827,Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z6738,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4440,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u92 (R Z1443 u90 90) 92),(R (R Z5129 u38 38) u102 102),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨Z2594,(R Z6099 u58 58),Z2594,Z2594⟩,⟨Z3432,(R (R Z6952 u88 88) u104 104),Z3432,Z3432⟩⟩,⟨⟨Z686,Z4680,Z686,Z686⟩,⟨(R u100 Z1798 100),(R (R Z5390 u86 86) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2826 63),Z6264,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3633,Z7170,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R Z7487 u58 58),(R u65 Z127 65)⟩,⟨(R Z940 u20 20),(R Z4852 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2217 108),(R (R Z5722 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3109 108),Z6594,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4154 u38 38) u102 102),(R Z7796 u58 58),(R u79 Z340 79)⟩,⟨Z1196,Z5008,Z1196,Z1196⟩,⟨Z2454,Z5870,Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R Z6796 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4500,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1529 94),(R Z5175 u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6140,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3488,(R Z7026 u58 58),Z3488,Z3488⟩⟩,⟨⟨(R u94 Z714 94),(R Z4735 u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1886,(R Z5412 u86 86),Z1886,Z1886⟩,⟨Z2871,Z6316,Z2871,Z2871⟩,⟨Z3684,(R (R Z7208 u88 88) u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R (R Z7277 u58 58) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4760,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2016,(R (R Z5477 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R Z6388 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z4006,(R Z7544 u88 88),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1026,(R Z4885 u106 106),Z1026,Z1026⟩,⟨Z2304,(R (R Z5795 u38 38) u102 102),Z2304,Z2304⟩,⟨(R u127 Z3165 127),(R (R Z6652 u58 58) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z377,(R (R (R Z4280 u38 38) u86 86) u102 102),Z377,Z377⟩,⟨(R Z1286 u90 90),Z5052,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2530 113),Z6008,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),Z6892,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4602 u38 38) u102 102),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z5345 u86 86) u106 106),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2719 49),Z6182,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3546,Z7080,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R Z7318 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),(R Z4795 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,(R (R Z5619 u38 38) u102 102),Z2083,Z2083⟩,⟨(R (R Z3017 u90 90) u106 106),Z6436,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4040,Z7603,(R u65 Z239 65)⟩,⟨Z1083,(R (R Z4912 u38 38) u102 102),Z1083,Z1083⟩,⟨Z2352,(R (R Z5812 u38 38) u102 102),Z2352,Z2352⟩,⟨Z3217,(R Z6708 u58 58),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z437 65),(R Z4308 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1371 92),(R Z5087 u86 86),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2551 49),Z6050,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z6916 u58 58),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z634 15),Z4634,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1736 u36 36),(R Z5368 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2778 u38 38),Z6226,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3594,Z7143,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R (R Z7404 u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4831 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,(R (R Z5679 u38 38) u102 102),Z2135,Z2135⟩,⟨Z3071,Z6560,Z3071,Z3071⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4100,(R Z7758 u58 58),(R (R Z299 u86 86) u102 102)⟩,⟨Z1174,(R Z4951 u86 86),Z1174,Z1174⟩,⟨(R Z2398 u102 102),Z5835,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3247 63),Z6749,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u26 Z478 26),Z4458,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1466,Z5145,Z1466,Z1466⟩,⟨(R u49 Z2610 49),Z6106,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3445,(R (R Z6958 u58 58) u88 88),Z3445,Z3445⟩⟩,⟨⟨(R Z694 u30 30),Z4700,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1847 100),(R Z5395 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2841 127),Z6282,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3641,(R Z7181 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R Z7498 u88 88),Z141⟩,⟨(R u84 Z950 84),Z4856,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z2224 108),Z5729,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z6600 u58 58),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u79 Z346 79),Z4170,(R Z7807 u58 58),(R u79 Z346 79)⟩,⟨(R Z1203 u20 20),(R (R Z5023 u38 38) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2478,Z5890,Z2478,Z2478⟩,⟨Z3264,(R (R Z6805 u58 58) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4520 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5191,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u84 Z2682 84),Z6148,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3496,(R Z7036 u58 58),Z3496,Z3496⟩⟩,⟨⟨Z719,Z4740,Z719,Z719⟩,⟨(R Z1894 u38 38),(R Z5416 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2876,Z6336,Z2876,Z2876⟩,⟨Z3691,(R (R Z7214 u58 58) u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R Z7282 u58 58),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4765,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2025 u104 104),Z5486,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z6398 u58 58) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4016 u38 38) u102 102),(R (R Z7549 u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1048,Z4891,Z1048,Z1048⟩,⟨Z2331,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2331,Z2331⟩,⟨Z3191,Z6668,Z3191,Z3191⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4286 u86 86) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5056,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u113 Z2534 113),Z6022,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,Z6898,Z3316,Z3316⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4607 u38 38) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 (R u92 Z1645 92) 94),(R Z5350 u86 86),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u113 Z2733 113),Z6198,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3564,(R Z7087 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R Z7361 u58 58),(R u1 Z42 1)⟩,⟨(R u79 Z785 79),Z4800,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2096,(R (R Z5624 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u63 Z3025 63),Z6444,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z261,Z4052,(R (R Z7617 u58 58) u104 104),Z261⟩,⟨Z1092,(R Z4937 u86 86),Z1092,Z1092⟩,⟨Z2360,(R (R Z5816 u38 38) u102 102),Z2360,Z2360⟩,⟨(R u94 Z3221 94),Z6713,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4336 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5093 u38 38) u102 102),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u113 Z2571 113),Z6068,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3380,(R Z6932 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),Z4642,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1765,Z1765⟩,⟨(R Z2801 u86 86),(R Z6232 u58 58),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3614,(R Z7152 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R Z7416 u104 104),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4836,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2154,Z5703,Z2154,Z2154⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6567 u58 58),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4110,(R Z7767 u58 58),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R Z4982 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5847 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),Z6760,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4478 u38 38) u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5160 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2633 113),(R Z6114 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R Z6970 u58 58),Z3455,Z3455⟩⟩,⟨⟨(R u94 Z703 94),Z4712,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u100 Z1854 100),(R (R Z5401 u86 86) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2850 127),(R Z6290 u58 58),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3649,Z7194,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3976,(R (R Z7524 u88 88) u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R (R Z4870 u38 38) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5740,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3124,Z6620,Z3124,Z3124⟩⟩,⟨⟨Z356,Z4186,(R (R Z7822 u58 58) u104 104),Z356⟩,⟨Z1235,(R (R Z5027 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2504 u104 104),Z5954,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),(R (R Z6868 u58 58) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4538,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R (R Z5318 u38 38) u86 86) u102 102),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u84 Z2686 84),Z6160,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3506,Z7044,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z730 15),Z4745,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1918 u102 102),Z5441,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2884,(R Z6346 u58 58),Z2884,Z2884⟩,⟨Z3713,Z7253,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,Z7263,(R u1 Z6 1)⟩,⟨(R u15 Z737 15),Z4750,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1977,Z5458,Z1977,Z1977⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6364 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R Z3987 u86 86),(R (R Z7530 u58 58) u88 88),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z4875 u38 38) u102 102),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5751,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3151 127),(R Z6630 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z366,(R Z4266 u86 86),(R Z7839 u58 58),Z366⟩,⟨Z1273,Z5033,Z1273,Z1273⟩,⟨(R u49 Z2518 49),(R Z5974 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z6881,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z565,(R (R Z4590 u38 38) u102 102),Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5324 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R Z6167 u58 58),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3531,Z7050,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R Z7291 u58 58),(R u65 Z30 65)⟩,⟨Z758,(R Z4787 u86 86),Z758,Z758⟩,⟨Z2039,Z5506,Z2039,Z2039⟩,⟨Z2992,Z6414,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z225 65),Z4030,(R (R Z7556 u58 58) u88 88),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),Z4900,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2343,(R (R Z5804 u38 38) u102 102),Z2343,Z2343⟩,⟨(R (R Z3203 u30 30) u58 58),Z6692,(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨Z406,(R Z4294 u86 86),Z406,Z406⟩,⟨Z1361,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1361,Z1361⟩,⟨(R u113 Z2540 113),Z6032,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z6903 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),(R (R Z4616 u38 38) u102 102),(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5359 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6208 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3574,(R Z7093 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7381 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),Z4810,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2121,Z5648,Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z6536,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z275,Z4078,(R Z7740 u58 58),Z275⟩,⟨Z1129,(R Z4944 u86 86),Z1129,Z1129⟩,⟨Z2377,(R Z5821 u106 106),Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R Z6730 u58 58),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z459,(R (R Z4434 u38 38) u102 102),Z459,Z459⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5118 u38 38) u102 102),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u113 Z2576 113),Z6092,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3417,(R Z6945 u58 58),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R Z4664 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,Z6244,Z2806,Z2806⟩,⟨Z3619,Z7160,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,Z7477,(R u65 Z117 65)⟩,⟨(R u84 Z906 84),Z4847,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2204,(R (R Z5719 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u92 Z3106 92),Z6580,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z331 79),Z4140,Z7783,(R u79 Z331 79)⟩,⟨Z1190,Z4999,Z1190,Z1190⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5863,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6779 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4490,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 Z1481 94),Z5166,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2647,Z6134,Z2647,Z2647⟩,⟨Z3463,(R Z7019 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z710,Z4722,Z710,Z710⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5409 u86 86),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2862,Z6298,Z2862,Z2862⟩,⟨Z3670,(R Z7205 u88 88),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7271 u58 58),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4756,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2001,(R (R Z5473 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u49 Z2930 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4000,(R (R Z7538 u58 58) u88 88),(R u84 Z184 84)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4879,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2295,(R (R Z5792 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z6644 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z372,(R Z4271 u86 86),(R Z7851 u58 58),Z372⟩,⟨(R Z1282 u90 90),Z5047,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2527 113),Z5994,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z6886,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R Z4596 u38 38) u102 102) u106 106),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5341 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),Z6174,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,Z7066,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3793,(R (R Z7313 u88 88) u104 104),Z35⟩,⟨(R u15 Z762 15),(R (R Z4792 u86 86) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5601 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6422 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4037,(R (R Z7565 u58 58) u88 88),(R u65 Z233 65)⟩,⟨Z1079,(R Z4905 u86 86),Z1079,Z1079⟩,⟨Z2348,(R (R Z5808 u38 38) u102 102),Z2348,Z2348⟩,⟨(R u94 Z3213 94),Z6704,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4300 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1366 u28 28),(R Z5084 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2545 49),Z6040,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,Z6913,Z3351,Z3351⟩⟩,⟨⟨Z618,(R Z4624 u106 106),Z618,Z618⟩,⟨Z1712,(R Z5365 u86 86),Z1712,Z1712⟩,⟨(R Z2774 u38 38),Z6220,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,Z7135,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z7397 u58 58),(R u65 Z67 65)⟩,⟨Z810,Z4827,Z810,Z810⟩,⟨(R Z2131 u106 106),(R (R Z5676 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z6548,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4092,(R Z7752 u104 104),(R (R Z296 u86 86) u102 102)⟩,⟨Z1167,(R Z4948 u86 86),Z1167,Z1167⟩,⟨(R (R Z2395 u102 102) u106 106),Z5828,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3238 63),Z6745,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z472,(R Z4444 u106 106),Z472,Z472⟩,⟨Z1447,(R (R Z5139 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2596 49),(R Z6100 u58 58),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3433,(R Z6955 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z689,Z4684,Z689,Z689⟩,⟨Z1808,(R Z5391 u86 86),Z1808,Z1808⟩,⟨(R u127 Z2834 127),(R Z6268 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3635,(R Z7171 u58 58),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R Z7488 u58 58),(R u65 Z128 65)⟩,⟨(R Z941 u20 20),Z4853,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z2218 108),(R (R Z5723 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u92 Z3110 92),Z6596,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4156 u38 38) u102 102),(R Z7800 u104 104),(R u79 Z341 79)⟩,⟨Z1197,Z5009,Z1197,Z1197⟩,⟨(R Z2475 u44 44),Z5871,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3261 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4506,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1530 94),(R Z5176 u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6142 u104 104),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3489,(R Z7033 u58 58),Z3489,Z3489⟩⟩,⟨⟨Z715,Z4736,Z715,Z715⟩,⟨Z1887,(R Z5413 u86 86),Z1887,Z1887⟩,⟨Z2872,(R Z6322 u104 104),Z2872,Z2872⟩,⟨Z3686,(R Z7211 u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7279,(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R Z4761 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2019,(R (R Z5478 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u113 Z2946 113),(R Z6390 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,Z4007,(R (R Z7545 u58 58) u88 88),Z194⟩,⟨Z1044,(R Z4886 u106 106),Z1044,Z1044⟩,⟨Z2315,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2315,Z2315⟩,⟨(R u127 Z3166 127),Z6658,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z378,(R Z4282 u86 86),Z378,Z378⟩,⟨Z1287,Z5053,Z1287,Z1287⟩,⟨(R u113 Z2531 113),Z6016,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z6893,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4604 u38 38) u102 102),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1630 u30 30),(R Z5346 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2727 113),Z6184,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3547,(R Z7081 u58 58),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R (R Z7319 u58 58) u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),(R Z4796 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2084,(R (R Z5621 u38 38) u102 102),Z2084,Z2084⟩,⟨Z3018,Z6438,Z3018,Z3018⟩⟩,⟨⟨Z244,Z4042,(R Z7604 u58 58),Z244⟩,⟨Z1086,Z4917,Z1086,Z1086⟩,⟨Z2354,(R (R Z5813 u38 38) u102 102),Z2354,Z2354⟩,⟨(R u94 Z3218 94),(R Z6710 u58 58),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4310 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1375 92),Z5089,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2568 113),Z6062,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,(R Z6918 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z643,Z4636,Z643,Z643⟩,⟨(R Z1737 u38 38),(R Z5369 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,Z6228,Z2781,Z2781⟩,⟨Z3595,(R Z7144 u58 58),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R Z7407 u88 88),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4832,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2141,(R Z5688 u106 106),Z2141,Z2141⟩,⟨(R (R Z3092 u44 44) u58 58),Z6562,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z300,Z4104,Z7763,Z300⟩,⟨(R Z1176 u88 88),Z4955,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5836,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z6750 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z481,Z4460,Z481,Z481⟩,⟨Z1467,(R (R Z5157 u38 38) u102 102),Z1467,Z1467⟩,⟨(R u113 Z2621 113),Z6108,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,Z6965,Z3451,Z3451⟩⟩,⟨⟨(R Z695 u30 30),Z4706,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1848 100),(R (R Z5398 u86 86) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2846 127),Z6284,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,Z7186,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z146,Z3886,(R Z7499 u88 88),Z146⟩,⟨(R u84 Z952 84),Z4857,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z2225 108),(R Z5734 u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u92 Z3115 92),(R Z6604 u104 104),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z349,Z4172,(R Z7814 u58 58),Z349⟩,⟨(R Z1204 u20 20),(R (R Z5024 u38 38) u102 102),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2479 u44 44),Z5918,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),(R Z6817 u58 58),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4522,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5314 u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6154,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3498,Z7038,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4742 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1896 u38 38),(R Z5417 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2878,Z6338,Z2878,Z2878⟩,⟨Z3697,(R Z7220 u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z7287,(R u65 Z26 65)⟩,⟨(R u79 Z752 79),Z4766,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2027 u104 104),(R Z5489 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z6399 u58 58) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4018,(R (R Z7550 u88 88) u104 104),(R u1 Z211 1)⟩,⟨Z1063,Z4894,Z1063,Z1063⟩,⟨Z2338,(R (R (R Z5800 u38 38) u102 102) u106 106),Z2338,Z2338⟩,⟨(R Z3198 u58 58),(R Z6669 u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4287 u86 86) u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5073 u86 86),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u113 Z2535 113),(R Z6026 u58 58),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z6899,Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R (R Z4608 u38 38) u102 102),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5351 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),Z6200,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,(R (R Z7088 u88 88) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R Z7363 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z4801,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2104,Z5629,Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R Z6446 u58 58),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z268,(R Z4058 u86 86),(R Z7622 u58 58),Z268⟩,⟨Z1095,(R Z4939 u86 86),Z1095,Z1095⟩,⟨Z2361,(R Z5817 u106 106),Z2361,Z2361⟩,⟨(R u94 Z3222 94),Z6714,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4340,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1426 92),(R Z5095 u106 106),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u113 Z2572 113),Z6072,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,Z6933,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),Z4648,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),Z1782,Z1782⟩,⟨(R (R Z2802 u86 86) u102 102),Z6236,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3615,(R Z7154 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3869,Z7421,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4837,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2157 u44 44) u58 58),Z5705,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u58 58),(R Z6568 u58 58),(R (R (R Z3097 u28 28) u44 44) u58 58),(R (R (R Z3097 u28 28) u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z315 15),Z4112,(R Z7768 u58 58),(R u15 Z315 15)⟩,⟨Z1181,Z4987,Z1181,Z1181⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5850 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z6762,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4480 u38 38) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1471 u30 30),(R (R Z5161 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2634 113),(R Z6116 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R Z7000 u58 58),Z3456,Z3456⟩⟩,⟨⟨Z704,Z4714,Z704,Z704⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5402 u86 86) u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2852 127),(R Z6291 u58 58),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3651,(R Z7195 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3978,(R Z7525 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1000 84),(R (R Z4871 u38 38) u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 Z2274 108),Z5743,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),Z6624,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z359,Z4188,(R (R Z7829 u58 58) u104 104),Z359⟩,⟨(R u26 Z1236 26),(R (R Z5028 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2509 49),Z5960,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z6870,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4542,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R Z5319 u86 86),Z1553,Z1553⟩,⟨(R u84 Z2688 84),Z6162,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3517,Z7045,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z731 15),Z4746,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R (R Z5445 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2906 u104 104),(R Z6348 u58 58),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3716,Z7254,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31605 ok31605)
