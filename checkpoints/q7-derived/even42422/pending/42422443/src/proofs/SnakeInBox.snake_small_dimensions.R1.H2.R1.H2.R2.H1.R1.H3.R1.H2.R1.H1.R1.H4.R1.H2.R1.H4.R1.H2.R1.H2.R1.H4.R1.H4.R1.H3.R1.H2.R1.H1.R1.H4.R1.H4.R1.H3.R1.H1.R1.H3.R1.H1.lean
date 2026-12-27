import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s36892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 8560027915313891016712) (lf 57349)) (node (lf 1269911) (lf 131954482479148) (lf 1062970469747884074) (lf 1269911)) (node (lf 14430101703) (lf 1134992876326207516) (lf 14430101703) (lf 14430101703)) (node (lf 8121032805) (lf 1004418174752014344) (lf 8121032805) (lf 8121032805))) (node (node (lf 10268778631) (lf 3178821) (lf 990885385905455116) (lf 10268778631)) (node (lf 3825524745) (lf 1135014321366990912) (lf 1044956072177893432) (lf 3825524745)) (node (lf 62128917192783) (lf 954876376337989676) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 1062972117538930708) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 720655664502898824) (lf 3178869) (lf 945837291111579668) (lf 720655664502898824)) (node (lf 62126769446929) (lf 954842291477250064) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798001593970114710) (lf 1135030259721961518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 107758515421232) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345582600) (lf 107212584615960) (lf 990899681167441956) (lf 10330428900450345582600)) (node (lf 136901614297241) (lf 819738698689396760) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585337444088922144) (lf 9298167932724164952142) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050861) (lf 1062972120894373958) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1335435) (lf 3440925) (lf 74772159791112) (lf 1335435)) (node (lf 4362346521) (lf 117660831105070) (lf 909834881834975280) (lf 4362346521)) (node (lf 1663051) (lf 8265069172313467502620) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 122604942131212) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476787339) (lf 3359055) (lf 8560117989505461846028) (lf 11476787339)) (node (lf 32438613270539) (lf 1080980471888609364) (lf 1098986069003206724) (lf 32438613270539)) (node (lf 120410953392339) (lf 1117012562409111596) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986913395) (lf 891802892548751396) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 3416479) (lf 7748542319452104507412) (lf 14161191059)) (node (lf 1466517) (lf 1134986279256440848) (lf 1466517) (lf 1466517)) (node (lf 1843353) (lf 8265105215404137693238) (lf 1843353) (lf 1843353)) (node (lf 113643749955258445950943288) (lf 129749620613168) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107127827) (lf 1080971123154092056) (lf 9003056033251550101540) (lf 6107127827)) (node (lf 1581243) (lf 7822257240352062128152) (lf 1581243) (lf 1581243)) (node (lf 1990887) (lf 9298140915524447191126) (lf 1990887) (lf 1990887)) (node (lf 974911) (lf 14967078992) (lf 974911) (lf 974911)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 909801896888844296) (lf 9463472261)) (node (lf 303139) (lf 954870335600754742) (lf 14764605488) (lf 303139)) (node (lf 5436432397) (lf 113254932529196) (lf 5436432397) (lf 5436432397)) (node (lf 8389533805) (lf 1062926485121916940) (lf 8389533805) (lf 8389533805))) (node (node (lf 702640716170477700) (lf 3424597) (lf 945832893065330700) (lf 702640716170477700)) (node (lf 59926672416805) (lf 1117015863829921888) (lf 1044946171204337738) (lf 59926672416805)) (node (lf 1531270608053633044) (lf 954865381221548078) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9224480056519836713138) (lf 1062972118612672548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 105564055560256) (lf 747687703466000420) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 8265096187314162008080) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 7822347334334842257472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360888) (lf 1004410481391730744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1279038238836817932) (lf 954848888546943004) (lf 9002839861568947552294) (lf 1279038238836817932)) (node (lf 1581247) (lf 8043744270026546003992) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 105014367084580) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 129757136912479) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 6789140486433576091660) (lf 10134560903)) (node (lf 6912598055) (lf 1008908582051905594) (lf 1098999267303784498) (lf 6912598055)) (node (lf 61028197523471) (lf 1135007169977434156) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584210991) (lf 909832138022010900) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3490145) (lf 7748371182666264117268) (lf 9731956875)) (node (lf 62125695688749) (lf 9150269686876188377104) (lf 1099008059235991632) (lf 62125695688749)) (node (lf 134705007206597) (lf 1117005965339246638) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 1044940128051331110) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282175639) (lf 878304191582781456) (lf 120957285302308) (lf 12282175639)) (node (lf 1515577) (lf 7084252369413516525592) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 9150593972437638709312) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846119099) (lf 1004418178778546244) (lf 16846119099) (lf 16846119099))) (node (node (lf 778273) (lf 107214866432044) (lf 828755793683021866) (lf 778273)) (node (lf 1630403) (lf 963856087935975452) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 738665112055087112) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 6051198663690790535176) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 286739) (lf 3522833) (lf 6789149491433807593480) (lf 286739)) (node (lf 1237135) (lf 138551552344108) (lf 97861903990832) (lf 1237135)) (node (lf 127008023109831) (lf 9150404801462079504412) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145191) (lf 1062924286098661384) (lf 16175145191) (lf 16175145191))) (node (node (lf 684626317392527492) (lf 3342661) (lf 828739301008605196) (lf 684626317392527492)) (node (lf 3288637449) (lf 1008919577168183374) (lf 7453376426261984362564) (lf 3288637449)) (node (lf 7583965201) (lf 1135020364117164076) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991998988336) (lf 860278799299035172) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87970662170760) (lf 3252619) (lf 1098959680723877908) (lf 87970662170760)) (node (lf 11289920813158002606098) (lf 1116971880478507024) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430150809) (lf 7822257256844736544822) (lf 14430150809) (lf 14430150809)) (node (lf 16712130743) (lf 111057050353712) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393367) (lf 878301993096364056) (lf 909817290051633188) (lf 12416393367)) (node (lf 136902151184537) (lf 954846689523777560) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304993) (lf 8855401042256591503444) (lf 15101304993) (lf 15101304993)) (node (lf 16980549853) (lf 120959836610634) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 1098953083654111240) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 123158389325870) (lf 1044942872669356080) (lf 6510092321)) (node (lf 7181262859) (lf 8855392004271011168284) (lf 7181262859) (lf 7181262859)) (node (lf 15906726091) (lf 1004410478438940684) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3490127) (lf 882782498147827724) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 1008923975214694486) (lf 1044956072983199812) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 1117024657037197356) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896979) (lf 1004413778584485924) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161240211) (lf 3359103) (lf 1062930883168305172) (lf 14161240211)) (node (lf 1515685) (lf 7600923328666862616592) (lf 1515685) (lf 1515685)) (node (lf 12765696389844703002698) (lf 8855446061760190873654) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 13872528070710125199416) (lf 1004410480989077554) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537361547) (lf 107212853051420) (lf 801731996492890150) (lf 10537361547)) (node (lf 2072763) (lf 8855301930079440338968) (lf 2072763) (lf 2072763)) (node (lf 1925315) (lf 9150666042126304673878) (lf 1925315) (lf 1925315)) (node (lf 2105591) (lf 129749620613200) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074117765) (lf 3408175) (lf 1044909887320621064) (lf 11074117765)) (node (lf 1351843) (lf 1008906383028650038) (lf 120960372588592) (lf 1351843)) (node (lf 7315529797) (lf 123151745138732) (lf 7315529797) (lf 7315529797)) (node (lf 139104396091627) (lf 860277698713649172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85771370446980) (lf 3490135) (lf 1098955282677628940) (lf 85771370446980)) (node (lf 11068532859376786292748) (lf 1117024662070427760) (lf 9002956974950468698186) (lf 11068532859376786292748)) (node (lf 16443416787) (lf 1135009369000722478) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867109) (lf 860280998456541222) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268876933) (lf 123156241842243) (lf 765702099828031524) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 8265105194513416765456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890978005) (lf 7896161332227578953792) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255332443) (lf 120959098355768) (lf 8255332443) (lf 8255332443))) (node (node (lf 14832345243) (lf 981891931620196380) (lf 8560172046994641551398) (lf 14832345243)) (node (lf 11806208975238511067168) (lf 9298122867041077215256) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906709733) (lf 107764958093380) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 1062977070374420584) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 990882087370522636) (lf 13355835527)) (node (lf 100066766635142) (lf 1135014320964337722) (lf 7748515317645549535288) (lf 100066766635142)) (node (lf 131405532717255) (lf 1008908577555300396) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 81370236452884) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3195235) (lf 9002749779680795328532) (lf 13892706439)) (node (lf 35737416622097) (lf 7822122127965194256400) (lf 1099008066215379052) (lf 35737416622097)) (node (lf 9003002017000365523092) (lf 1008922871206674478) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 105014769352746) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159239) (lf 954870333050617872) (lf 8707664933691781955620) (lf 12282159239)) (node (lf 3825655833) (lf 9150287705672744402968) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 9298276011418640646208) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619436) (lf 1044942872669577284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 778267) (lf 113262784528428) (lf 1044928579018031146) (lf 778267)) (node (lf 6778691653) (lf 1116978477548273692) (lf 6778691653) (lf 6778691653)) (node (lf 6912794663) (lf 105012487651336) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 7231790284410349322248) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 8560036922513145774088) (lf 1204357)) (node (lf 1826959) (lf 107214866432046) (lf 882806686598234160) (lf 1826959)) (node (lf 1908935) (lf 7600923335263932383260) (lf 1908935) (lf 1908935)) (node (lf 16712016101) (lf 666609717040283660) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885804043) (lf 3260743) (lf 120955674689548) (lf 2885804043)) (node (lf 7046733833) (lf 1135020368882270286) (lf 990902981849858116) (lf 7046733833)) (node (lf 50033618231379) (lf 1080980466318344236) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 122606552743972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1812111379) (lf 3449251) (lf 990893083023835156) (lf 1812111379)) (node (lf 16308953267) (lf 864770297587679248) (lf 16308953267) (lf 16308953267)) (node (lf 2040023) (lf 8855301946572114755638) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 6375997488) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 864774695835664408) (lf 1044925280483409956) (lf 12416393365)) (node (lf 67623924949035) (lf 1116976278525034520) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 9150566961834990714964) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 1044957722653294666) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 990893082218528776) (lf 2483101701)) (node (lf 15100813469) (lf 136352529055790) (lf 1044943972181000240) (lf 15100813469)) (node (lf 120410416439435) (lf 8855401011470265925660) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 76972189941772) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946263563) (lf 3342673) (lf 9002893890470824935436) (lf 1946263563)) (node (lf 1053944578863022218) (lf 1135024766928781398) (lf 9003056050843736145988) (lf 1053944578863022218)) (node (lf 8929188018558074372242) (lf 864791188308672558) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846332147) (lf 945846088077295652) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496403) (lf 3473791) (lf 8707908119275567382548) (lf 15944596496403)) (node (lf 16443187365) (lf 8855301925681393827856) (lf 16443187365) (lf 16443187365)) (node (lf 104576584825607806998102042) (lf 8265006138411358617658) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130745) (lf 945860937054306354) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627467) (lf 878301993364799516) (lf 91264834207782) (lf 12550627467)) (node (lf 16980123805) (lf 7896134288639582126104) (lf 16980123805) (lf 16980123805)) (node (lf 8929278100447367282850) (lf 9150593986731289870426) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056439) (lf 1044950569250971730) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221798021) (lf 3522863) (lf 8707908112678497615880) (lf 13221798021)) (node (lf 1351717) (lf 1135007172595253302) (lf 129757136912432) (lf 1351717)) (node (lf 1495254455284219972) (lf 837769590141796396) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 131957302051044) (lf 860280997248581652) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1140973575) (lf 3440987) (lf 1062970467734618124) (lf 1140973575)) (node (lf 91276186993368266130636814) (lf 684626311150501904) (lf 9003074068540780544074) (lf 91276186993368266130636814)) (node (lf 121510330785941) (lf 981890277923356718) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681444) (lf 882810541465698342) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 878287698908119056) (lf 8560054952304818077732) (lf 1237015)) (node (lf 135802102669479) (lf 8265123208911926280208) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733455517) (lf 9298113881832055013440) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599027) (lf 891820484734795844) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312397) (lf 1116999920441557020) (lf 8560199068592405823526) (lf 10537312397)) (node (lf 12953526433) (lf 9150666008041444212760) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 14765514847) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 1099008066416705644) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3350935) (lf 747674507178983436) (lf 1122313)) (node (lf 1035927981061849222) (lf 963875884313002048) (lf 8707755016679445807160) (lf 1035927981061849222)) (node (lf 1071978770998051014) (lf 927847081589604396) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 1004418175557320724) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398541) (lf 3178857) (lf 7748380189865518874644) (lf 44533509398541)) (node (lf 3288702993) (lf 8855139796094808195088) (lf 3288702993) (lf 3288702993)) (node (lf 12618104422856248672278) (lf 981902372551442478) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549861) (lf 93464864358442) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1008895936393117712) (lf 828752496758816804) (lf 1253401)) (node (lf 8120705081) (lf 864774695634173976) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 9150539936938691559502) (lf 778319) (lf 778319)) (node (lf 1711438235534524524) (lf 1098986069003329604) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 516111) (lf 117660831105068) (lf 990893084500230186) (lf 516111)) (node (lf 14295801989) (lf 864776894657445916) (lf 14295801989) (lf 14295801989)) (node (lf 15638257831) (lf 882810539452432392) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 8707628889501600137224) (lf 1204359)) (node (lf 2214830097) (lf 113262784528430) (lf 120958627545136) (lf 2214830097)) (node (lf 1613961) (lf 8855301932278463594524) (lf 1613961) (lf 1613961)) (node (lf 7449976939) (lf 1004392886252634124) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3195211) (lf 7231952416195958210572) (lf 9597722763)) (node (lf 7046897673) (lf 1008922875703066708) (lf 945863679390908484) (lf 7046897673)) (node (lf 102157552558725185994768402) (lf 1080981565829988396) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663541484) (lf 1004403882979688484) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570453523) (lf 3187075) (lf 7453367392674450538516) (lf 5570453523)) (node (lf 1515699) (lf 981863889644142608) (lf 1515699) (lf 1515699)) (node (lf 2040021) (lf 8265096208204882935862) (lf 2040021) (lf 2040021)) (node (lf 66528440393833) (lf 14967078960) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6789122479188201341064) (lf 963877532842246168) (lf 9002956954059747770404) (lf 6789122479188201341064)) (node (lf 12550824107) (lf 8264961083723387158552) (lf 12550824107) (lf 12550824107)) (node (lf 1990885) (lf 9298239993616737894484) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 115461539381328) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 882780299124572168) (lf 4630618117)) (node (lf 12953329809) (lf 878304194132918326) (lf 1044946171204288560) (lf 12953329809)) (node (lf 1053962173196812426) (lf 8855446047466539712540) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 120955675074572) (lf 1941613) (lf 1941613))) (node (node (lf 3020038157) (lf 3277139) (lf 990902978091761676) (lf 3020038157)) (node (lf 24741897609229) (lf 1117012567442522202) (lf 1062970471626932294) (lf 24741897609229)) (node (lf 64327135158341) (lf 1116992771199516718) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 122610311790628) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182728842672787832836) (lf 107212852977692) (lf 747687701318516772) (lf 10182728842672787832836)) (node (lf 2007189) (lf 8265069165716397735952) (lf 2007189) (lf 2007189)) (node (lf 121510733373595) (lf 8855392020763685584954) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018089) (lf 1062947375842844722) (lf 17249018089) (lf 17249018089))) (node (node (lf 10477894764999764770828) (lf 864780749122306076) (lf 1098969576328527910) (lf 10477894764999764770828)) (node (lf 532543) (lf 8265096191712208519192) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 9298276037806919712880) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 127558114336872) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 7231790286609372577804) (lf 2617319431)) (node (lf 15369281669) (lf 927848738104918074) (lf 1099008059235991600) (lf 15369281669)) (node (lf 44535523139655) (lf 963870381587218476) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 860285395295158292) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 3375457) (lf 6272631656766815633428) (lf 5301723147)) (node (lf 91277957943849737030778894) (lf 7600743184681767469072) (lf 1098993765584617552) (lf 91277957943849737030778894)) (node (lf 16443482325) (lf 1135012667535654958) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028083) (lf 105014501179430) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838659603) (lf 107212047761424) (lf 828752495148138532) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 9150666003643397701648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 9298122889031309770816) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315739) (lf 1004413780731969604) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117288054694580748428) (lf 13086605356) (lf 9002956955159259398182) (lf 8117288054694580748428)) (node (lf 581699) (lf 837755296490553372) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 1004379691844468744) (lf 16443547813) (lf 16443547813)) (node (lf 17249050873) (lf 630578717843881992) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1677795333) (lf 3473729) (lf 8707610877302113878028) (lf 1677795333)) (node (lf 7046750245) (lf 1008913531800387648) (lf 1044936275599687736) (lf 7046750245)) (node (lf 8781650092016033906830) (lf 1008911876090232876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 1044940126843371540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429036952849072136) (lf 3457393) (lf 9002776801278559600660) (lf 82209907429036952849072136)) (node (lf 62125695672337) (lf 819734300642869264) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134423) (lf 1008926169741606958) (lf 14430134423) (lf 14430134423)) (node (lf 8121147507) (lf 105015306240048) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330320810210796666888) (lf 1134996725959720976) (lf 9002839860469435924516) (lf 10330320810210796666888)) (node (lf 12416639129) (lf 1008889885857513496) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 9298122896727891165262) (lf 1827023) (lf 1827023)) (node (lf 16980599005) (lf 122608834707526) (lf 16980599005) (lf 16980599005))) (node (node (lf 1319063) (lf 123158389325868) (lf 8707773023381373927466) (lf 1319063)) (node (lf 12027736550504854511682) (lf 981870486713909276) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 1004413776705437704) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 7231862342004387381256) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3440913) (lf 8707601867903835865096) (lf 155653)) (node (lf 1269903) (lf 136350381572140) (lf 1098999266766913578) (lf 1269903)) (node (lf 15503843527) (lf 7084369465202851627036) (lf 15503843527) (lf 15503843527)) (node (lf 8121098345) (lf 120959097962504) (lf 8121098345) (lf 8121098345))) (node (node (lf 9731907717) (lf 3195205) (lf 8560054939110678544396) (lf 9731907717)) (node (lf 7046897703) (lf 954876383787122766) (lf 1062970470687408184) (lf 7046897703)) (node (lf 53331750412305) (lf 1008919572671741996) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991999184976) (lf 1098983322371915796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 720655664502898824) (lf 3277173) (lf 120956211560468) (lf 720655664502898824)) (node (lf 1466419) (lf 963849490866208784) (lf 1466419) (lf 1466419)) (node (lf 15101255893) (lf 1117024657037197358) (lf 15101255893) (lf 15101255893)) (node (lf 16712130803) (lf 122608700391472) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893333) (lf 89620398587928) (lf 8560172045895129923620) (lf 10268893333)) (node (lf 12953526425) (lf 837753097467314200) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450596896) (lf 9150666037728258162766) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050845) (lf 1098987168514957382) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1597579) (lf 3473693) (lf 120955406254088) (lf 1597579)) (node (lf 6509830169) (lf 119859854393390) (lf 107757508788272) (lf 6509830169)) (node (lf 6107553867) (lf 8855364982673246896156) (lf 6107553867) (lf 6107553867)) (node (lf 7181262891) (lf 1004400582834143244) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3408207) (lf 8707691942095406694412) (lf 13624270987)) (node (lf 58827831877675) (lf 1117009268907638868) (lf 990907379896434756) (lf 58827831877675)) (node (lf 133605092925651) (lf 1080987063388209196) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255348851) (lf 1004411579561197604) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 3441021) (lf 990902978628632596) (lf 12013723795)) (node (lf 2007219) (lf 7822239221555506102288) (lf 2007219) (lf 2007219)) (node (lf 2039961) (lf 8855401025763917086774) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515448) (lf 134153237332016) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3959644171) (lf 1116999920173121560) (lf 9003074047650059616292) (lf 3959644171)) (node (lf 12953542813) (lf 7822284261949826400280) (lf 12953542813) (lf 12953542813)) (node (lf 1892547) (lf 8855446079352376918102) (lf 1892547) (lf 1892547)) (node (lf 909407) (lf 127556167467088) (lf 909407) (lf 909407)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 8560199052099731406856) (lf 11074084997)) (node (lf 319523) (lf 963877534855512118) (lf 127550328799280) (lf 319523)) (node (lf 7315480645) (lf 116553870065708) (lf 7315480645) (lf 7315480645)) (node (lf 68727060930605) (lf 1062972117002059788) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 702640716170477700) (lf 3359063) (lf 120955674951692) (lf 702640716170477700)) (node (lf 59926672416781) (lf 1117015865977405536) (lf 1062960569982255178) (lf 59926672416781)) (node (lf 1531287650685304852) (lf 1008908577555300398) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007157) (lf 1098983323445657636) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046451145187332) (lf 117660831105059) (lf 8560036937906308562980) (lf 10182981046451145187332)) (node (lf 65424633258023) (lf 8855391997673941401616) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 7896134310629814681664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 909832140437930040) (lf 2056315) (lf 2056315))) (node (node (lf 1279039888305586188) (lf 954848888547205148) (lf 7453367402570055188518) (lf 1279039888305586188)) (node (lf 1564859) (lf 8265105198911463276568) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 105014501302310) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 129757339156588) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 7231862344203410636812) (lf 11208302727)) (node (lf 3691307015) (lf 1008913531397734458) (lf 8707908135768241799218) (lf 3691307015)) (node (lf 100949364644900102929465414) (lf 864793387331960876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960527) (lf 909808494965243924) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956871) (lf 3514795) (lf 990882087907393556) (lf 9731956871)) (node (lf 4362477615) (lf 702640709660016656) (lf 1062970472432238674) (lf 4362477615)) (node (lf 121510330671253) (lf 1135020364117164078) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 1062954526560845862) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429659287) (lf 864780748316999696) (lf 1044925280483147812) (lf 14429659287)) (node (lf 4362543159) (lf 7822122132363240767512) (lf 4362543159) (lf 4362543159)) (node (lf 1135030266232520860) (lf 9298167925027583557696) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 120959433171012) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 105564055535660) (lf 882798990016774186) (lf 221207)) (node (lf 1663171) (lf 981870486713892892) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1004392885984198664) (lf 7047274535) (lf 7047274535)) (node (lf 17249018081) (lf 6124985639985762959368) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 7231871349203642138632) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 100066497314862) (lf 120958224842800) (lf 1564823)) (node (lf 8486466157489704943750) (lf 7822257242551085383708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 1062972116733624328) (lf 16712016103) (lf 16712016103))) (node (node (lf 1138699) (lf 3162439) (lf 882782497342357516) (lf 1138699)) (node (lf 7046832165) (lf 1008919579315667022) (lf 9002902928456405270596) (lf 7046832165)) (node (lf 62128917192721) (lf 963886874261880876) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991730552880) (lf 1004396186398179364) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 87970662154376) (lf 3375481) (lf 7231952420594004721684) (lf 87970662154376)) (node (lf 11289920815357025861650) (lf 1134986279256424464) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843415) (lf 7822284278442500816950) (lf 1843415) (lf 1843415)) (node (lf 16577880279) (lf 122609103093808) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805780629) (lf 837759151089598488) (lf 990902979702374436) (lf 10805780629)) (node (lf 1116998273120780440) (lf 963853888912736280) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1153045214564941984) (lf 9150548947436481200212) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980484317) (lf 120959835824202) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1089541) (lf 3408159) (lf 7231952413996934955016) (lf 1089541)) (node (lf 10805813401) (lf 131952334995502) (lf 1062957271447273520) (lf 10805813401)) (node (lf 50033081278475) (lf 9150539909450900865052) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 891789698409218060) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3178833) (lf 7748515293456293724172) (lf 1155085)) (node (lf 102266058326154) (lf 1008923977362178134) (lf 1062970471492714564) (lf 102266058326154)) (node (lf 120410953375891) (lf 1135039055815114796) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332435) (lf 90166329475108) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 3383707) (lf 1098959680724140052) (lf 14161436819)) (node (lf 1515669) (lf 7822284257551779889168) (lf 1515669) (lf 1515669)) (node (lf 12765570287405265141786) (lf 9150593966940080570422) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16712130805) (lf 105015306485810) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698127515) (lf 89620667023388) (lf 828753594659766310) (lf 14698127515)) (node (lf 16980074653) (lf 9150449835259330035736) (lf 16980074653) (lf 16980074653)) (node (lf 1925283) (lf 9298239994716249522262) (lf 1925283) (lf 1925283)) (node (lf 2105583) (lf 134148203995216) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3440943) (lf 1062924286098538504) (lf 13221601413)) (node (lf 1368227) (lf 1008913531129298998) (lf 1062964968028782640) (lf 1368227)) (node (lf 5436383245) (lf 131948911902764) (lf 5436383245) (lf 5436383245)) (node (lf 139104396091621) (lf 738671709124853780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85771571798148) (lf 3539287) (lf 990907376138338316) (lf 85771571798148)) (node (lf 11068532859376786243596) (lf 1135039060579942512) (lf 1044956073385853002) (lf 11068532859376786243596)) (node (lf 14295916693) (lf 927847081589604398) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867093) (lf 105014500917286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295441557) (lf 138549404860483) (lf 6789167521225479897124) (lf 14295441557)) (node (lf 101717107957927) (lf 8855401004873196158992) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 8265096213702441074752) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255332411) (lf 1062954527768805432) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805813389) (lf 1008895937198424092) (lf 8707745999584586399782) (lf 10805813389)) (node (lf 11806492703664705568800) (lf 8265123213309972791320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 111063492976714) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 1099005860212703327) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 8560027917512914272268) (lf 11208417415)) (node (lf 126456052375714) (lf 927848738507571264) (lf 990899682509619256) (lf 126456052375714)) (node (lf 113813078204559) (lf 1080966172666970156) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 122605479264276) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3260771) (lf 747678905225494548) (lf 1187857)) (node (lf 62126769446959) (lf 7895909104260166680592) (lf 9003074085033454960744) (lf 62126769446959)) (node (lf 1761367) (lf 1080980466318344238) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 860285396771553322) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 963877532305375248) (lf 7231952429390097743908) (lf 14429642887)) (node (lf 8120639543) (lf 83565971079192) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 7896161339924160348238) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 1044957722250641476) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 188431) (lf 116559171977260) (lf 1062942977795948586) (lf 188431)) (node (lf 5704818693) (lf 1134992876326191132) (lf 5704818693) (lf 5704818693)) (node (lf 16040927463) (lf 74773166424072) (lf 16040927463) (lf 16040927463)) (node (lf 17248821441) (lf 7748299118475156291592) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335429) (lf 3375385) (lf 8707610875103090622472) (lf 1335429)) (node (lf 8191210140627507527822) (lf 105564055535662) (lf 909828284765110320) (lf 8191210140627507527822)) (node (lf 1630345) (lf 7822284264148849655836) (lf 1630345) (lf 1630345)) (node (lf 16712081641) (lf 1004384090159480844) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033287691) (lf 3293511) (lf 1044912086343614476) (lf 5033287691)) (node (lf 3825606665) (lf 963886879429279828) (lf 8560199085085080240196) (lf 3825606665)) (node (lf 47834460741651) (lf 1117009263874179116) (lf 47834460741651) (lf 47834460741651)) (node (lf 1153054011731837160) (lf 860285396368900132) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422724115) (lf 3473785) (lf 8560117993903508357140) (lf 3422724115)) (node (lf 16308986035) (lf 927820693310390288) (lf 16308986035) (lf 16308986035)) (node (lf 1761433) (lf 9150449851752004452406) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 122609640030256) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349897) (lf 878307490654584856) (lf 1062939679261327396) (lf 101715631349897)) (node (lf 67623924883483) (lf 1134990677302951960) (lf 67623924883483) (lf 67623924883483)) (node (lf 106994141370981130044981282) (lf 8855446078252865290324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 1062960569982378058) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 8560117987306438590472) (lf 4630585349)) (node (lf 10805780625) (lf 138549404860462) (lf 1062958370958917680) (lf 10805780625)) (node (lf 1053962173398212802) (lf 9150548916650155622428) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 945832893937762316) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957189) (lf 3162451) (lf 990900779068473356) (lf 1140957189)) (node (lf 26941055131685) (lf 1008926174237950042) (lf 9003074065242245660740) (lf 26941055131685)) (node (lf 8929206032956583854226) (lf 954863182198259758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662547) (lf 1004418176631062564) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509587) (lf 3506559) (lf 9003056024455457079316) (lf 46731190509587)) (node (lf 16443187349) (lf 9150449830861283524624) (lf 16443187349) (lf 16443187349)) (node (lf 121510733439179) (lf 8855301948771138011194) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018101) (lf 1004418177570586674) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111115) (lf 837759151358033948) (lf 120957419520038) (lf 14698111115)) (node (lf 2072733) (lf 8265069170114444247064) (lf 2072733) (lf 2072733)) (node (lf 1876069) (lf 9298167939321234718810) (lf 1876069) (lf 1876069)) (node (lf 2056431) (lf 1062964968028889170) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7231862348606289805445) (lf 3162419) (lf 6272559594774731063308) (lf 7231862348606289805445)) (node (lf 3020201989) (lf 1135014320695902262) (lf 134155183489072) (lf 3020201989)) (node (lf 1495239061718728716) (lf 864791188308672556) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 138554573168874) (lf 105013292957716) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 3154255887) (lf 3473755) (lf 1098999264753647628) (lf 3154255887)) (node (lf 91277957943850287122169894) (lf 684626311284719632) (lf 120960372588624) (lf 91277957943850287122169894)) (node (lf 134704470319301) (lf 1008911876090232878) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724918087124272316500) (lf 882796792805621798) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1677910035) (lf 89619861700624) (lf 8707628904894762926116) (lf 1677910035)) (node (lf 135802102669463) (lf 8855446040869469945872) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 8043744292016778559552) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 1004411581708681284) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 1135014318951071772) (lf 8707773021182350671910) (lf 121506572181645)) (node (lf 1153027620231119008) (lf 9298239960631389061144) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 127556167467103) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 6051162634893771505672) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1140924423) (lf 3375425) (lf 6789149493632830849036) (lf 1140924423)) (node (lf 3288653861) (lf 963877535526600768) (lf 909828285167910968) (lf 3288653861)) (node (lf 999912930287337614) (lf 954868679756480556) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1080995317913796814) (lf 120959098060820) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398537) (lf 3211631) (lf 9002758786880050085908) (lf 44533509398537)) (node (lf 7583703085) (lf 9150287701274697891856) (lf 7583703085) (lf 7583703085)) (node (lf 12618104422856248573974) (lf 1008923970718318638) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549845) (lf 1062954526829281322) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143619751945) (lf 1008913528579162128) (lf 990893084097576996) (lf 18143619751945)) (node (lf 66524816023577) (lf 927825091356885016) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 8043744299713359953998) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 1099000917779185732) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778255) (lf 119857706909740) (lf 8707691958588081111082) (lf 778255)) (node (lf 1026937276495052932) (lf 927827290380156956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 882780300131205128) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 6272631650169745866760) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 801715503818473480) (lf 1335431)) (node (lf 4362346525) (lf 116559171977262) (lf 1044936275599491120) (lf 4362346525)) (node (lf 15637979273) (lf 9150449837458353291292) (lf 15637979273) (lf 15637979273)) (node (lf 7315742795) (lf 860278797688422412) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3244363) (lf 7453313345080875483148) (lf 10403029131)) (node (lf 1400875) (lf 1008922877850550356) (lf 120959433048132) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 1117010363385823276) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541480) (lf 882810541331480612) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10134659219) (lf 3219847) (lf 990899680093700116) (lf 10134659219)) (node (lf 12416606373) (lf 1008885487811018768) (lf 12416606373) (lf 12416606373)) (node (lf 1745049) (lf 8855392018564662329398) (lf 1745049) (lf 1745049)) (node (lf 66528440393785) (lf 127556167467056) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269787) (lf 981891931351760920) (lf 1044956070835716132) (lf 1269787)) (node (lf 16845856947) (lf 8855256894083166552088) (lf 16845856947) (lf 16845856947)) (node (lf 1876163) (lf 8265123247394833252438) (lf 1876163) (lf 1876163)) (node (lf 1007711) (lf 115455096930384) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 7748515291257270468616) (lf 2483200005)) (node (lf 15100813457) (lf 864791194952532022) (lf 1062960569982206000) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 100059182383148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194667) (lf 122610311593996) (lf 7584194667) (lf 7584194667))) (node (node (lf 3020136461) (lf 3293523) (lf 8560199054298754662412) (lf 3020136461)) (node (lf 59926403964965) (lf 1135026965952036954) (lf 1098999268645961798) (lf 59926403964965)) (node (lf 46734814781461) (lf 1135007169977434158) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1044925280483532836) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980732527781374738436) (lf 89620667195420) (lf 6789149506826970382372) (lf 83418980732527781374738436)) (node (lf 1098979476094877844) (lf 8855364976076177129488) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 138003407855819) (lf 8265105217603160948794) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 1062972119552196658) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10477894764999764770828) (lf 864776894858919964) (lf 828753596270444582) (lf 10477894764999764770828)) (node (lf 516155) (lf 8855392002071987912728) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 105012756471820) (lf 7047258149) (lf 7047258149)) (node (lf 2023615) (lf 127558113624159) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 6125057699778824273932) (lf 4764803079)) (node (lf 125355399856260) (lf 954870335869190202) (lf 8707691962986127622194) (lf 125355399856260)) (node (lf 44535523106831) (lf 1008906378532012076) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211051) (lf 1004403881905946644) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154239495) (lf 3408225) (lf 738671705970737172) (lf 3154239495)) (node (lf 3288719405) (lf 7822104113566684741648) (lf 127558113624144) (lf 3288719405)) (node (lf 14832803989) (lf 954876376337989678) (lf 14832803989) (lf 14832803989)) (node (lf 136905641320661) (lf 91265841102886) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838921751) (lf 819744752043212816) (lf 882795691481890852) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 702645107706527768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 8265123235300205346880) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846315707) (lf 107758515519556) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 100066497314860) (lf 1098999266498478118) (lf 270363)) (node (lf 614467) (lf 864776894657429532) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 666607518017028104) (lf 15369543845) (lf 15369543845)) (node (lf 17249050865) (lf 6789032397843495747592) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1677860873) (lf 3506497) (lf 765688905688498188) (lf 1677860873)) (node (lf 3825606695) (lf 1080971125838446656) (lf 1062950674377605176) (lf 3825606695)) (node (lf 6510223439) (lf 1080969471201902636) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695729) (lf 1044916484390510612) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82209907429036952849055752) (lf 3482023) (lf 828743699055116308) (lf 82209907429036952849055752)) (node (lf 4362477585) (lf 837748699420786704) (lf 4362477585) (lf 4362477585)) (node (lf 16577650887) (lf 1117012562409111598) (lf 16577650887) (lf 16577650887)) (node (lf 8121147495) (lf 105015708942384) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428900450345598996) (lf 1135014318145765392) (lf 7453367401470543560740) (lf 10330428900450345598996)) (node (lf 16711622839) (lf 1080947480969183256) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 8265123242996786741326) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 120959567388742) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319055) (lf 131948911886371) (lf 1044928579018293290) (lf 1319055)) (node (lf 12027664488512300269574) (lf 1008892084880785436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 74773166686216) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 7453223270889304653832) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3457297) (lf 9002749773083725561864) (lf 286725)) (node (lf 1564827) (lf 136352529055788) (lf 8707908131370195288106) (lf 1564827)) (node (lf 13893165191) (lf 7822239228152575868956) (lf 13893165191) (lf 13893165191)) (node (lf 13282196226605860044900) (lf 122610311561224) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268778629) (lf 3260741) (lf 8707628891700623392780) (lf 10268778629)) (node (lf 7046750217) (lf 963883583041880142) (lf 8707908139066776682552) (lf 7046750217)) (node (lf 7584096337) (lf 1080977167783411756) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991999184944) (lf 1098959680724262932) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 79724123619464) (lf 3309941) (lf 1044916484390125588) (lf 79724123619464)) (node (lf 32439284424723) (lf 1008885487811002384) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761493) (lf 1135039055815114798) (lf 1761493) (lf 1761493)) (node (lf 16712130791) (lf 122608834625584) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462601) (lf 107212584632344) (lf 8707745998485074772004) (lf 101715094462601)) (node (lf 16711688377) (lf 864774695634190360) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450596896) (lf 8043744303011894837332) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139104664527069) (lf 111057050402890) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3490077) (lf 1044909887320358920) (lf 1335443)) (node (lf 4362346513) (lf 123156241842222) (lf 945863679390810160) (lf 4362346513)) (node (lf 7181295691) (lf 7896161312436369653788) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 1004403881369075724) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3440975) (lf 7305793435686459179020) (lf 11476885643)) (node (lf 58827831894059) (lf 1135023667417153620) (lf 8707809066472044118084) (lf 58827831894059)) (node (lf 133605361361107) (lf 1117015860944044076) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 909832139095752740) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 3506557) (lf 9002920916466635718676) (lf 14161207443)) (node (lf 16443138213) (lf 8264961079325340647440) (lf 16443138213) (lf 16443138213)) (node (lf 1117015867253227672) (lf 9298122883533751631926) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872496543863466164280) (lf 134155384815664) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107389979) (lf 1135014318682636312) (lf 765703199339659302) (lf 6107389979)) (node (lf 16980123835) (lf 7896071238244798824472) (lf 16980123835) (lf 16980123835)) (node (lf 1892515) (lf 9150593984532266614870) (lf 1892515) (lf 1892515)) (node (lf 115457138689183988937637950) (lf 127550328922192) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 8707773004689676255240) (lf 13221568645)) (node (lf 352291) (lf 981884785264377910) (lf 129749620490288) (lf 352291)) (node (lf 5033730061) (lf 117653515911212) (lf 5033730061) (lf 5033730061)) (node (lf 7584194605) (lf 1098955282677751820) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174300680324) (lf 3408215) (lf 1044912086343876620) (lf 79174300680324)) (node (lf 59926403915789) (lf 1135030262339436640) (lf 1098989367538090058) (lf 59926403915789)) (node (lf 14832804051) (lf 1080966172666970158) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867123) (lf 1098968476817285156) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268876947) (lf 119859854393379) (lf 8707610890496253411364) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 9150539902853831098384) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 8265069192104676802624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 105015709139000) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 954870333855924252) (lf 882796791798988838) (lf 86322065875085)) (node (lf 1564855) (lf 8855401009271242670104) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 105015306608690) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 134155183489119) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 7453223273088327909388) (lf 13355786375)) (node (lf 6912663591) (lf 1080971125435793466) (lf 7453367412465659838520) (lf 6912663591)) (node (lf 100949364644900102929465358) (lf 927843783054671916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1004413777510744084) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3539297) (lf 8560027921910960783380) (lf 13892722831)) (node (lf 3288719377) (lf 702640709794234384) (lf 1098999269451268178) (lf 3288719377)) (node (lf 134705007206549) (lf 963886874261880878) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 1062972118746890278) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 878307490117713936) (lf 1062939679261065252) (lf 12282159251)) (node (lf 35737953558553) (lf 7895909108658213191704) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135028616763703452) (lf 9150666030031676768320) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084845) (lf 122610312052804) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 107215269134380) (lf 909820588183650346) (lf 221199)) (node (lf 1728707) (lf 1008892084880769052) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 860278797419986952) (lf 7449927719) (lf 7449927719)) (node (lf 17249018049) (lf 666607514862911496) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 7453232278088559411208) (lf 1106053)) (node (lf 1826967) (lf 107214597963822) (lf 1044932977064558640) (lf 1826967)) (node (lf 1630405) (lf 7896044218846057807900) (lf 1630405) (lf 1630405)) (node (lf 136905372803301) (lf 1098953083654496264) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885787659) (lf 3211591) (lf 909804095509233676) (lf 2885787659)) (node (lf 3825508361) (lf 1080977173353726030) (lf 909834882237677636) (lf 3825508361)) (node (lf 12396716473473078771728) (lf 981901273039798316) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279994892218925104) (lf 105014366699556) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1204243) (lf 3408249) (lf 828743700665794580) (lf 1204243)) (node (lf 12550856883) (lf 819734300642885648) (lf 12550856883) (lf 12550856883)) (node (lf 16711950551) (lf 7896071254737473241142) (lf 16711950551) (lf 16711950551)) (node (lf 16577880247) (lf 5369225264) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094446217) (lf 878304192119652376) (lf 8560199067492894195748) (lf 101715094446217)) (node (lf 1531963) (lf 1008889885857529880) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 9298122900026426048596) (lf 843877) (lf 843877)) (node (lf 9445872513900345131228) (lf 122610312101962) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3440927) (lf 7453313342881852227592) (lf 872488965)) (node (lf 10805813393) (lf 131954482479150) (lf 1098986069003108400) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 8043744272225569259548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 909804096918732812) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957195) (lf 3211601) (lf 990899679556829196) (lf 1140957195)) (node (lf 128655344099490) (lf 1080981571400237142) (lf 1098999268511744068) (lf 128655344099490)) (node (lf 8929206034056162730178) (lf 1135043453861691436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 122606553006116) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 990907376675209236) (lf 7748434236364146507923)) (node (lf 2007225) (lf 7896071233846752313360) (lf 2007225) (lf 2007225)) (node (lf 12765696389844703002650) (lf 9150666024534118629430) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16712130793) (lf 97862910869554) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550627475) (lf 107212853067804) (lf 882796790993518630) (lf 12550627475)) (node (lf 1581213) (lf 9298023787849274884120) (lf 1581213) (lf 1581213)) (node (lf 1990851) (lf 9298276023513268551766) (lf 1990851) (lf 1990851)) (node (lf 2105567) (lf 134155384815696) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 9002956938666584981512) (lf 11074183301)) (node (lf 1400995) (lf 1080971125167358006) (lf 1098993765584617520) (lf 1400995)) (node (lf 7315529741) (lf 136347495284780) (lf 7315529741) (lf 7315529741)) (node (lf 1135039063399416036) (lf 1004392886789505044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3359067) (lf 9002956940865608237068) (lf 1171471)) (node (lf 26941189349415) (lf 1135043458626453624) (lf 1062970471895367754) (lf 26941189349415)) (node (lf 121510330785989) (lf 954868679756480558) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306045013) (lf 860285396503117862) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14295474325) (lf 878285499884830736) (lf 765702101975515172) (lf 14295474325)) (node (lf 101717107957911) (lf 9150548910053085855760) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 8855392024062220468288) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255266907) (lf 1062950674377728056) (lf 8255266907) (lf 8255266907))) (node (node (lf 121506840682637) (lf 1008913529384468508) (lf 9002893904764476096550) (lf 121506840682637)) (node (lf 11806492703664705503264) (lf 8855446045267516456984) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15638241477) (lf 14965932095) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 1099008064269221996) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 8707601870102859120652) (lf 13356032135)) (node (lf 126455045701766) (lf 954868679756505152) (lf 8707746009480191049784) (lf 126455045701766)) (node (lf 131405532717199) (lf 1116994970222805036) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 945860935041040404) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175837705) (lf 3309923) (lf 6789149498030877360148) (lf 26939175837705)) (node (lf 62125695688721) (lf 8043483056850111528976) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426781003847) (lf 1117009263874179118) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114389) (lf 860288695306485802) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429905047) (lf 981874338628845584) (lf 7305739405685070168100) (lf 14429905047)) (node (lf 66524279136281) (lf 819738698689380376) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 8265096221399022469198) (lf 778331) (lf 778331)) (node (lf 1711438235534573684) (lf 1062957271447494724) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 516119) (lf 116561319460908) (lf 1098971775351783466) (lf 516119)) (node (lf 11953940565910645915652) (lf 819740897712652316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 860288693024784392) (lf 16577798375) (lf 16577798375)) (node (lf 9482761497348356702400) (lf 8559955857719852957704) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 765686706665242632) (lf 1597573)) (node (lf 1318945) (lf 107215269134382) (lf 101160438923312) (lf 1318945)) (node (lf 15637995657) (lf 7896071240443822080028) (lf 15637995657) (lf 15637995657)) (node (lf 1117024664621465828) (lf 860277698176778252) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2885902347) (lf 3342663) (lf 1062926485121531916) (lf 2885902347)) (node (lf 7046897713) (lf 963886881576763476) (lf 8707773037675025088580) (lf 7046897713)) (node (lf 50033618214931) (lf 1135023662652096556) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837160) (lf 1004400584444756004) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570207763) (lf 3506553) (lf 8707691946493453205524) (lf 5570207763)) (node (lf 102816619585683) (lf 954842291477266448) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711868569) (lf 9298023804341949300790) (lf 16711868569) (lf 16711868569)) (node (lf 9150697582724241866934) (lf 14765514800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805780617) (lf 927848735823216664) (lf 1098968476817162276) (lf 10805780617)) (node (lf 11585104751532957909018) (lf 7084369463003828371480) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892581) (lf 9150593983432754987092) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 1062972121162809418) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 8707691939896383438856) (lf 1409392645)) (node (lf 12953329817) (lf 138551552344110) (lf 111056043720752) (lf 12953329817)) (node (lf 981897982089117834) (lf 9298122869240100470812) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 1004418175020449804) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3195219) (lf 909804095912099852) (lf 24740957921293)) (node (lf 26941055131661) (lf 1008926176385433690) (lf 909835981749305414) (lf 26941055131661)) (node (lf 8929206034056095482002) (lf 1008906378532012078) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 120959098191908) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496389) (lf 3539327) (lf 9003074038853966594068) (lf 15944596496389)) (node (lf 1351829) (lf 9298023783451228373008) (lf 1351829) (lf 1351829)) (node (lf 121510733439131) (lf 9150449853951027707962) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712114409) (lf 120959098306610) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698373275) (lf 878304192388087836) (lf 1044926379994775590) (lf 14698373275)) (node (lf 138551351525532) (lf 8855364980474223640600) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315726437) (lf 9150666047623862812768) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 1062972121699680338) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1105927) (lf 3277107) (lf 666609713886167052) (lf 1105927)) (node (lf 6778363941) (lf 864793393975787578) (lf 1062977062656868400) (lf 6778363941)) (node (lf 1495254455284219916) (lf 927841584031383596) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 138554371817700) (lf 81370236190740) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301739535) (lf 3490139) (lf 8707908114877520871436) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 6715299469142098378768) (lf 1044950569250865232) (lf 91277957943850287122169870)) (node (lf 134704470319253) (lf 1080969471201902638) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936101522781798484) (lf 891817740720455718) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 107212047745040) (lf 9002776810074652622884) (lf 3691192343)) (node (lf 135801968418967) (lf 9150593946049359642640) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103322218709) (lf 8265105220901695832128) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 909834881834975295) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345237) (lf 10939121708) (lf 1044926379995037734) (lf 14832345237)) (node (lf 1597507) (lf 85764994334748) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 129755190755423) (lf 15906676901) (lf 15906676901)) (node (lf 8657969217) (lf 6124949611188743929864) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1677795335) (lf 3408193) (lf 747674509326467084) (lf 1677795335)) (node (lf 3825524773) (lf 981891934036115520) (lf 8707773031077955321912) (lf 3825524773)) (node (lf 1071978770998050958) (lf 963875879145439276) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 120956211945492) (lf 1974385) (lf 1974385))) (node (node (lf 82208726765350394861289480) (lf 3285391) (lf 765693303735009300) (lf 82208726765350394861289480)) (node (lf 35737416605713) (lf 9297861653864642740240) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134471) (lf 1080981565829988398) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040563618513108) (lf 1062972119015325738) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759285257) (lf 1080971122617221136) (lf 8560118002699601379364) (lf 31337759285257)) (node (lf 8120639513) (lf 954846689523761176) (lf 8120639513) (lf 8120639513)) (node (lf 1827035) (lf 8265105228598277226574) (lf 1827035) (lf 1827035)) (node (lf 139105067180253) (lf 909835982755938374) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86441664369572614215221262) (lf 119859854393388) (lf 9002839863767970807850) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 954848888547033116) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1004410478170505224) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 738665108900970504) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 828737101985349640) (lf 1597575)) (node (lf 6509830173) (lf 116561319460910) (lf 1062950674377408560) (lf 6509830173)) (node (lf 1908873) (lf 7822347314543632957468) (lf 1908873) (lf 1908873)) (node (lf 7315742763) (lf 105012756086796) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3260747) (lf 828739302619283468) (lf 11476770955)) (node (lf 32438747504683) (lf 1080980466318344227) (lf 1044942872669454404) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 1135024762163740716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663525096) (lf 882795693293994020) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10403094675) (lf 3375485) (lf 9002893894868871446548) (lf 10403094675)) (node (lf 16443187379) (lf 1080943082922688528) (lf 16443187379) (lf 16443187379)) (node (lf 16711852185) (lf 9150539923744552026166) (lf 16711852185) (lf 16711852185)) (node (lf 66528306077753) (lf 127550328922160) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 1008895936929988632) (lf 1062970469345230884) (lf 3959660571)) (node (lf 16845856939) (lf 9150404799263056248856) (lf 16845856939) (lf 16845856939)) (node (lf 1876131) (lf 8855419057754612645974) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 122609640030288) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3162411) (lf 8707745983091911983112) (lf 4630683653)) (node (lf 15101075617) (lf 878307492667850806) (lf 1098989367538040880) (lf 15101075617)) (node (lf 5436432453) (lf 102258474074156) (lf 5436432453) (lf 5436432453)) (node (lf 8389501035) (lf 1044912086343999500) (lf 8389501035) (lf 8389501035))) (node (node (lf 86321394720907) (lf 3342675) (lf 8707773006888699510796) (lf 86321394720907)) (node (lf 59926403964941) (lf 1080987066810892384) (lf 945866977925791818) (lf 59926403964941)) (node (lf 64327135158293) (lf 864793387331960878) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 1062954526426628132) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046451145187346) (lf 107214597963811) (lf 7231871364596804927524) (lf 10182981046451145187346)) (node (lf 1499191) (lf 9150512881256066826256) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 8265123232001670463546) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249018041) (lf 1098983324385181746) (lf 17249018041) (lf 17249018041))) (node (node (lf 1279039888305635348) (lf 878307490923020316) (lf 8560118003799113007142) (lf 1279039888305635348)) (node (lf 516151) (lf 9150539907251877609496) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 105013293342740) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 127558315901032) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 6272631652368769122316) (lf 4764852231)) (node (lf 1368103) (lf 963877535123947578) (lf 7453367409167124955186) (lf 1368103)) (node (lf 61028197556295) (lf 1080963973643681836) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 882786897200971796) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301723143) (lf 3440993) (lf 6789140490831622602772) (lf 5301723143)) (node (lf 35737416622125) (lf 7895891089861657165840) (lf 129757136912464) (lf 35737416622125)) (node (lf 16443416773) (lf 1008919572671741998) (lf 16443416773) (lf 16443416773)) (node (lf 16712114419) (lf 945860936248999974) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893331) (lf 878301992559493136) (lf 909817289648767012) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 702645107840745496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520916) (lf 9150566950839874437184) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250203) (lf 122608700489796) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 107214597963820) (lf 8707908129171172032550) (lf 270359)) (node (lf 680003) (lf 927827290380140572) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 1004384089891045384) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050849) (lf 8559919828922833928200) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9739988966106397196292) (lf 3522881) (lf 6789167508031340363788) (lf 9739988966106397196292)) (node (lf 3288653833) (lf 1116999922857476160) (lf 8707809059874974351416) (lf 3288653833)) (node (lf 7583965263) (lf 1116998268757737516) (lf 7583965263) (lf 7583965263)) (node (lf 70926084186161) (lf 1062954525352886292) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 79724190736521) (lf 3506545) (lf 882786895388868628) (lf 79724190736521)) (node (lf 7583834161) (lf 864770297587662864) (lf 7583834161) (lf 7583834161)) (node (lf 14430036119) (lf 1080987063388209198) (lf 14430036119) (lf 14430036119)) (node (lf 8121147479) (lf 122607894986800) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428896601853558792) (lf 878287699444989976) (lf 882795692287361060) (lf 10330428896601853558792)) (node (lf 106115288719513) (lf 1116976278525018136) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585337444088922192) (lf 8855446074954330406990) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224719069) (lf 1044943972181205062) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564833) (lf 131952334995500) (lf 1062942977796210730) (lf 1564833)) (node (lf 12027736546106338197510) (lf 1080949679992455196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 122604673957896) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 738665111048454152) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3490065) (lf 747672308155727880) (lf 155655)) (node (lf 1826971) (lf 138549404860460) (lf 828760191729549360) (lf 1826971)) (node (lf 14430036103) (lf 7896026204447548293148) (lf 14430036103) (lf 14430036103)) (node (lf 136905372803303) (lf 1044909887320743944) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10268844169) (lf 3293509) (lf 9002776796880513089548) (lf 10268844169)) (node (lf 3825606693) (lf 981897981551394894) (lf 9003074058645175894072) (lf 3825606693)) (node (lf 6510223377) (lf 1117005965339246636) (lf 6510223377) (lf 6510223377)) (node (lf 111225344864161882050265136) (lf 1099000914557960212) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 87970662170764) (lf 3342709) (lf 1062930883168043028) (lf 87970662170764)) (node (lf 63225878470707) (lf 1080943082922672144) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711868629) (lf 1135043453861691438) (lf 16711868629) (lf 16711868629)) (node (lf 16712130775) (lf 111063492804656) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893321) (lf 819744752580083736) (lf 9002893903664964468772) (lf 10268893321)) (node (lf 16711622809) (lf 927825091356901400) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 8265105231896812109908) (lf 17248821469) (lf 17248821469)) (node (lf 16980549869) (lf 945866978798223434) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597587) (lf 3522845) (lf 1062924286098276360) (lf 1597587)) (node (lf 6509830161) (lf 123151745310766) (lf 120959432949808) (lf 6509830161)) (node (lf 7181393995) (lf 8265096193911231774748) (lf 7181393995) (lf 7181393995)) (node (lf 16846266603) (lf 882782499154460684) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 3457359) (lf 7453367388276404027404) (lf 13624369291)) (node (lf 90068884478223274941366282) (lf 981902379597906006) (lf 9002956971651933814852) (lf 90068884478223274941366282)) (node (lf 120410819158163) (lf 1135030259721961516) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 909817291058266148) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 3539325) (lf 1044916484390387732) (lf 12013756563)) (node (lf 16443138197) (lf 7084387473004291375120) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 8265123229802647207990) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 882803389875388466) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361555) (lf 89620667007004) (lf 8707628905994274553894) (lf 10537361555)) (node (lf 1532061) (lf 8265006119719660945432) (lf 1532061) (lf 1532061)) (node (lf 1990891) (lf 9298167937122211463254) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 127558314950736) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 120955406516232) (lf 10000375941)) (node (lf 417827) (lf 981891933365026870) (lf 134148203872304) (lf 417827)) (node (lf 7315480589) (lf 119852807602220) (lf 7315480589) (lf 7315480589)) (node (lf 8389500973) (lf 1099000914021089292) (lf 8389500973) (lf 8389500973))) (node (node (lf 85771571798154) (lf 3424599) (lf 1062926485121794060) (lf 85771571798154)) (node (lf 11068532859376786292772) (lf 1135030264486920288) (lf 990907380299087946) (lf 11068532859376786292772)) (node (lf 14295916741) (lf 1116994970222805038) (lf 14295916741) (lf 14295916741)) (node (lf 66528306159701) (lf 1099000915631702052) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537345173) (lf 119857706909763) (lf 9002758795676143108132) (lf 10537345173)) (node (lf 93696104730989123407855638) (lf 8043744265628499492880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 8855365002464456196160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 1004418177973239864) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361549) (lf 963877533110681628) (lf 7748515307749944885286) (lf 10537361549)) (node (lf 1581121) (lf 9150548914451132366872) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 105015709261880) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 1062977062656868447) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 738667310071709708) (lf 11208351879)) (node (lf 56628540203047) (lf 1116999922454822970) (lf 882806687403638840) (lf 56628540203047)) (node (lf 100949364644900102929432590) (lf 954865381221548076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110620845065368920025317422) (lf 105013293219860) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892706443) (lf 3162467) (lf 8707601874500905631764) (lf 13892706443)) (node (lf 7583703087) (lf 7084252365015470014480) (lf 9003074072938827055186) (lf 7583703087)) (node (lf 134704470204565) (lf 981901273039798318) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 1098983323579875366) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 927820693310300176) (lf 1098968476816900132) (lf 14429642899)) (node (lf 66524816023607) (lf 8264843990133075312664) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232471708) (lf 9298239982621621616704) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889558125) (lf 1044942878508122180) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 516123) (lf 113260637044780) (lf 93463857463338) (lf 516123)) (node (lf 1613893) (lf 1080949679992438812) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 860280996443275272) (lf 7986798631) (lf 7986798631)) (node (lf 17248952545) (lf 6789068426640514777096) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 747672310303211528) (lf 1138821)) (node (lf 1564815) (lf 102265520603182) (lf 1062947375842476080) (lf 1564815)) (node (lf 15637995717) (lf 8264979100320919928860) (lf 15637995717) (lf 15637995717)) (node (lf 16175145189) (lf 1099000913752653832) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033271307) (lf 3227975) (lf 76971183046668) (lf 5033271307)) (node (lf 7046897701) (lf 1117005970372755534) (lf 7748542345840383574084) (lf 7046897701)) (node (lf 1728595) (lf 1008922871206674476) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 90166329212964) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 3424633) (lf 7748461254658811691028) (lf 1543675923)) (node (lf 12282388627) (lf 837748699420803088) (lf 12282388627) (lf 12282388627)) (node (lf 15101255833) (lf 8265006136212335362102) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 12818448432) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876937) (lf 864774695634100248) (lf 120957285564452) (lf 10268876937)) (node (lf 32439015923739) (lf 1080947480969199640) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 8265123246295321624660) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 1044946171204460618) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 828737103596027912) (lf 1409359877)) (node (lf 12953329821) (lf 136350381572142) (lf 108857020432432) (lf 12953329821)) (node (lf 129207314800843) (lf 8265105201110486532124) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1004413776973873164) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957888523) (lf 3244369) (lf 8707745985290935238668) (lf 24740957888523)) (node (lf 128654337392778) (lf 1117010368419266646) (lf 8707908145663846449220) (lf 128654337392778)) (node (lf 8043744303020015894674) (lf 837769590141796398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577896691) (lf 945860936114782244) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 3441023) (lf 1098999265290518548) (lf 1220629)) (node (lf 12416491669) (lf 8265006115321614434320) (lf 12416491669) (lf 12416491669)) (node (lf 12765696389844702937114) (lf 7822284280641524072506) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 136905775456441) (lf 122607492530226) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111123) (lf 819744752848519196) (lf 891803990382477350) (lf 14698111123)) (node (lf 2072769) (lf 7822347312344609701912) (lf 2072769) (lf 2072769)) (node (lf 1990819) (lf 8855446081551400173658) (lf 1990819) (lf 1990819)) (node (lf 2105535) (lf 120960372695122) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 1044956068956667912) (lf 13221666949)) (node (lf 1466531) (lf 1116999922186387510) (lf 127558113624112) (lf 1466531)) (node (lf 7315431437) (lf 138546786975788) (lf 7315431437) (lf 7315431437)) (node (lf 1135039063399416036) (lf 860278798225293332) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973579) (lf 3391835) (lf 1044956069225103372) (lf 1140973579)) (node (lf 61026049777679) (lf 5756068777307456864272) (lf 1098999268914397258) (lf 61026049777679)) (node (lf 134705007206611) (lf 963875879145439278) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582389332) (lf 860288695038050342) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7822122132367603810436) (lf 734172510832263184) (lf 990885387516067876) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 9298122862643030704144) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766869) (lf 9150539929242110165056) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255135803) (lf 1099000916973879352) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832378013) (lf 1080971123422527516) (lf 909818389563260966) (lf 14832378013)) (node (lf 96718788228421268019740704) (lf 9150593950447406153752) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638241445) (lf 115461539487826) (lf 15638241445) (lf 15638241445)) (node (lf 8658034785) (lf 1099008059235991647) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3522875) (lf 9002749775282748817420) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 954870336271843392) (lf 9002893914660080746552) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 1135009369000722476) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 945837291984273428) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 3342691) (lf 7231871355800711905300) (lf 44531361882121)) (node (lf 4362477613) (lf 8264843985735028801552) (lf 4362477613) (lf 4362477613)) (node (lf 47834326425623) (lf 1135023662652096558) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 882798991828877354) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026202252887867526) (lf 981891930814890000) (lf 7453313358275015016484) (lf 7896026202252887867526)) (node (lf 4362543129) (lf 837753097467297816) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 8855392031758801862734) (lf 778327) (lf 778327)) (node (lf 1711438235534573676) (lf 1062972120760156228) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 778263) (lf 117658683621420) (lf 828755795293700138) (lf 778263)) (node (lf 15369674949) (lf 837755296490569756) (lf 15369674949) (lf 15369674949)) (node (lf 15638257863) (lf 1004403881100640264) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 9002677715489687502856) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 990885385637019656) (lf 1138823)) (node (lf 2214830105) (lf 113260637044782) (lf 945857082320945200) (lf 2214830105)) (node (lf 1908933) (lf 8265006121918684200988) (lf 1908933) (lf 1908933)) (node (lf 1925227) (lf 738667311078342668) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3162443) (lf 1098955282677366796) (lf 5033517067)) (node (lf 7046832137) (lf 981901280086278228) (lf 9002920942854914785348) (lf 7046832137)) (node (lf 102158438020456222141603906) (lf 1008923970718318636) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507124990184) (lf 860288694903832612) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5570256915) (lf 3539321) (lf 9002839851673342902292) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 963849490866225168) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843413) (lf 8265069186607118663734) (lf 1843413) (lf 1843413)) (node (lf 2039929) (lf 14764728368) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 963859940656201752) (lf 990907377748951076) (lf 12416393353)) (node (lf 11585104751532957843482) (lf 7822239225953552613400) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925349) (lf 9150666041026793046100) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 1098989367538212938) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 7453367386077380771848) (lf 2483134469)) (node (lf 15100813465) (lf 837769597188259894) (lf 120959835652144) (lf 15100813465)) (node (lf 1053955576127045770) (lf 8265123215508996046876) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 120959097995276) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946296333) (lf 3227987) (lf 7748542315054057996300) (lf 1946296333)) (node (lf 59926672416811) (lf 1080983770423492698) (lf 1044943972181082182) (lf 59926672416811)) (node (lf 1744981) (lf 1080963973643681838) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 120957285687332) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 107212584542232) (lf 6272640672762163413028) (lf 46731190542357)) (node (lf 2007205) (lf 7822347307946563190800) (lf 2007205) (lf 2007205)) (node (lf 138003542139083) (lf 9298023806540972556346) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114361) (lf 1062954527366152242) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286173) (lf 864776894657355804) (lf 1062940778772693030) (lf 1286173)) (node (lf 1564735) (lf 7896161310237346398232) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 9298240000213807661152) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 1098993765584724050) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1006706695) (lf 3309875) (lf 6789068428839538032652) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 878307492936286266) (lf 1099005860212703280) (lf 10773348923200854310916)) (node (lf 1695823) (lf 954863182198259756) (lf 1695823) (lf 1695823)) (node (lf 138554573168868) (lf 122605479002132) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 3154239499) (lf 3318163) (lf 6125057704176870785044) (lf 3154239499)) (node (lf 91277957943850287122137102) (lf 7084234350616960499728) (lf 1062964968028782672) (lf 91277957943850287122137102)) (node (lf 14832804037) (lf 1116998268757737518) (lf 14832804037) (lf 14832804037)) (node (lf 13724936103172250566740) (lf 909832139229970470) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838675991) (lf 89619861717008) (lf 801730896981262372) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 9298167898639304491024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890928797) (lf 8855401031261475225664) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598971) (lf 909834883244310596) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345229) (lf 4496670764) (lf 1062940778772955174) (lf 14832345229)) (node (lf 565315) (lf 819740897712635932) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 630578720997998600) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 6272523563778688778248) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1140924421) (lf 3440961) (lf 8560036924712169029644) (lf 1140924421)) (node (lf 2617548809) (lf 1008911880586788928) (lf 120958627741752) (lf 2617548809)) (node (lf 1071978770998018190) (lf 981890277923356716) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 122610311659540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907429036952849072140) (lf 3375473) (lf 8707628896098669903892) (lf 82209907429036952849072140)) (node (lf 62126769446957) (lf 79167924568080) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577650899) (lf 1135024762163740718) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 1098983323848310826) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 1116999919636250640) (lf 8707691955289546227748) (lf 84626873552489231146975240)) (node (lf 12953526455) (lf 963853888912719896) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 9150548944137946316878) (lf 1827031) (lf 1827031)) (node (lf 16980599021) (lf 108858027147334) (lf 16980599021) (lf 16980599021))) (node (node (lf 1319067) (lf 123156241842220) (lf 990902980105027626) (lf 1319067)) (node (lf 56630687948871) (lf 963856087935991836) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 891787499385962504) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 6789140484234552836104) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 882780298319101960) (lf 1204363)) (node (lf 2214797329) (lf 117658683621422) (lf 1098979471933243440) (lf 2214797329)) (node (lf 127556637982856) (lf 7896134290838605381660) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449960491) (lf 76972189679628) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 3391821) (lf 990893082486964236) (lf 13624254603)) (node (lf 58827026571307) (lf 1080980466318344259) (lf 1062957271447371844) (lf 58827026571307)) (node (lf 102158438020456222074355730) (lf 1008926169741606956) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 1004410480049553444) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 3391869) (lf 909808493958610964) (lf 12013707411)) (node (lf 1466533) (lf 1116971880478523408) (lf 1466533) (lf 1466533)) (node (lf 2040033) (lf 8043744286519220420662) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515496) (lf 129755190755376) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107144219) (lf 1008913529116033048) (lf 8707908128071660404772) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 7084387477402337886232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 9150566962934502342742) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 14764728400) (lf 974943) (lf 974943)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 9002893888271801679880) (lf 4630814725)) (node (lf 1335331) (lf 927848737836482614) (lf 115454224498736) (lf 1335331)) (node (lf 7315529803) (lf 105557411610668) (lf 7315529803) (lf 7315529803)) (node (lf 7584194661) (lf 1044957718492545036) (lf 7584194661) (lf 7584194661))) (node (node (lf 86321394720901) (lf 3391829) (lf 9002920912068589207564) (lf 86321394720901)) (node (lf 26941055082509) (lf 1080987068958376032) (lf 120959835701322) (lf 26941055082509)) (node (lf 64327135043605) (lf 927843783054671918) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1062939679261450276) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981044251920580612) (lf 102265520676922) (lf 7453232293481722200100) (lf 10182981044251920580612)) (node (lf 31339772796967) (lf 7896161305839299887120) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 8855446063959214129210) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712016057) (lf 882806688410271800) (lf 16712016057) (lf 16712016057))) (node (node (lf 1279039888305635340) (lf 927848736091652124) (lf 8707691956389057855526) (lf 1279039888305635340)) (node (lf 516143) (lf 9298113859841822457880) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 122606552866852) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 129757137592428) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3473719) (lf 738667307924226060) (lf 4765048839)) (node (lf 3691372583) (lf 981891933633462330) (lf 1044932977064804402) (lf 3691372583)) (node (lf 43435743043599) (lf 1116992771199516716) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 1004410478975811604) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3473761) (lf 7231862348601457147924) (lf 5301985295)) (node (lf 26941189365777) (lf 8264825971336519286800) (lf 1099005860212703312) (lf 26941189365777)) (node (lf 14295802005) (lf 1080977167783411758) (lf 14295802005) (lf 14295802005)) (node (lf 139104664576213) (lf 120959098208294) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893319) (lf 837759150552727568) (lf 90165322580004) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 6715317487938654404632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 8855446067257749012544) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846250171) (lf 945863680263340100) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 102265520603180) (lf 801734195516145706) (lf 270351)) (node (lf 1614019) (lf 954848888547016732) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 860277697908342792) (lf 7449944167) (lf 7449944167)) (node (lf 17249050817) (lf 8707493781512778776584) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9731907719) (lf 3547567) (lf 765688907835981836) (lf 9731907719)) (node (lf 7046832167) (lf 1135012667535679552) (lf 9002956965054864048184) (lf 7046832167)) (node (lf 5436465169) (lf 1135012667535654956) (lf 5436465169) (lf 5436465169)) (node (lf 62129722499121) (lf 1062930883168428052) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520417976457) (lf 3539313) (lf 81369229557780) (lf 88520417976457)) (node (lf 7583703057) (lf 927820693310373904) (lf 7583703057) (lf 7583703057)) (node (lf 135804116164807) (lf 1117015860944044078) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 107764957872176) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598984) (lf 89620398571544) (lf 7748515306650433257508) (lf 10330428900450345598984)) (node (lf 136902151184567) (lf 1134990677302935576) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457250336) (lf 9150593980134220103758) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 141304224653533) (lf 1062958370959122502) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1826977) (lf 131948912074796) (lf 990907378151604266) (lf 1826977)) (node (lf 12027736550504384708614) (lf 1116978477548290076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121032807) (lf 945830694914506760) (lf 8121032807) (lf 8121032807)) (node (lf 3211529) (lf 990882087102087176) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p36892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf141ae435f878a0d7a256c3e509590e7e1e1839e84d7092c1354271849609c225ac3e5096912be1f284ae84d3092c13445018aee14021abc3c506ad0d6e1e2835a862f093c18b42b1849a0ac2205c3e1081510de1f1843688730f8c21c44b387ca12ca2a3c5750a8d150e2ba85428a8315d42a045458aea1512979c3e325e5162e2b9858aa7df0f849f754158baa4df29d8c3e527614cc61e2933089cf013c27353f7a7ee042240fc56b0b02236c490881f0776067499381bf019a02ac080541382f6504646e88179222205aa07c29d229145ae8b584bf22f1503629a8212905720ac0fa540b807a0fb2a04c141280f4e5c1f65405822a344aa01c8611193238c464485d92222172a00c07b20394ffe1198108a7fb1b4c9fdc3ed110e24128e6c1131a2543be87791cca7f3203c48253f780ce09b29fac5d307e54fce324864b0b614fc60d98738a7df01b42fd840a87db0f5c1f653ed802a166c06553eb8b46007413653e98ad61f5c2c051c785e20bcc59850f18fae04dc9e7936f27cd12c61f284b0a1df43bc87884bf238d43be25e84b921dd4f9e10d93e5833a06f29f1c4bd25454f863e7856f27ba124446688cf1256248446c88c50b02077427853df8f9e4f3c10e88e5037a209e43f8826a78b08a49e253dd834a1d3c248852ca7b7021c9ecc2330331438e87191808b0b15ac2c253d78cd619a42d853d5878a05841ab53d3843a15ac3e785810e3e4f4646e890f9222243a9e7c56b043a16025cac37506d60dc45ca53cd86ea0dc44c953cb8be218529cac5db27294f264298880a3b344bc95684bb25c9344e1eb803d027e4e5c1f644b18d7e12c25cecd131739473687991d909764732926d22d221212ec92644b1825612c29e3ca7d06de268a9e2c56b0fae16049e1d34f07994f061f186350b614efe0fb8201033120fe021806301110a9e30e808d0b260a9c4778871107d344e1b783691a254ef60ff820d03314eee02883f2973b2e741b18baaa773048425953b7802a007404453b5a75e09ba9d9c5770ae61492137c06304dd4ec62ba857709594ebe2fc85f50f810c261238308a75b08ac0cc53ab87ca048425850e3a1c612ec8cb53478fb64d1a9d4c3e509614a2e945929708b24a8244bc24b0be209aa423c897108d4e9e06982d687a71fac1e953a5a17242b422190d0a74716e41f653a18896110494840f181e24074077908881e303c40798fdaa73f1f1c3b6539d888a4aaa443c8d7110d4e6e08a803b097a4ca4991813e901f235c407539986ea1b4a9cbc889102321c4408539580a2032a97fc5fb25fd11d62b980e508e94e4e33083bf05da034c16a53918f960f2a2c1c56b0fa6122c2c1538f90a6202a39dd36b0fb21f02397c72f0e761f02429c91910a5042e3228641194d041608581fb02094e36119938b81ca040a9c4d3890b8a17049595389a30a16f48c35387851209f489e5385a2b609dc8d65383825612d21a3c3bd068d1ffe3ff8882a703173c065534d87724d329bfc5cf26fb0124065537b813e10d29bcc1ab035210d29bbc57702ce00a40d38212a6eb24ac4235373a1b609dc87553718ad6160c0dd936f91b64db6490881ea6d71d4c3a885b084b7457c8d882772041032e124825a818f031c00780ca84db092c1365369813e10da97fc24b25fd4d9e922844324694d961e087e506fe0f4a9b1d363253e4d749465363a6c6111422190c6a6c74b0c22790b4a08309dc8c95039a072412c2219040a6c30f041e9406987c208e4084806901ca102a9afc19f0a5d4d76223844321514d6e33082e70d154d6604f8438a6af1d642528542a6ab430c96e844f25354d4e2e486290ca14d462b58229269a160c9a7c87b11c3238c470534d84520f3a9a5c74f034a0e529a4c3c30ebe4d1e33487c0a68b15d41e187610f814d0e11e83d2a68312fc0898140a67f17a402f83fe8fff246c3ff533d83ae032299dc8c31256204a99cc7f111014cde3c58652a66b090401b82c504ad4cce07f80c08feb1fd448186d4a6631c4c0b6835aa65f16b42cc83f2a65b1a4434787c0a65712f408a8140a653171412b5327843a07d42c0882912562362992c141264720dc406c8f510194c860ab86fd263f05fc393931d9036238c48a531b8cda1a6298cc3bd02aa1bfc1a493178e4e4c5642d892b12151ce63aa85428e5b1cb439c87c08d3b0f8c98a46978d2e1eac34e53158c6a02a421b5313800a000c989411d823a046c10953138d4e0c22988c16106f20662987c57908e94c36982821291ef0cd487f489391ae224a44bc92b11ed222e48c88968fe31fc444544e787be139a41ec9191079058e0b1821291731fd445c488d8bc20ff242ac7f510a91fce3f9888ca617173c2ed85d5255d139e2eb84e707e54c2607d880591be195e47d880482cf059c0b580288ca7195c2cb8652a60f05a40b28028a60b057c0ae8028a6071d540d58542a6031a642e4869aa5ff01b413747fd90ca24ac48e43cd87720f323fdc661090a1f4c2b680d3044e160c46c88df0ffa1fec466880511f214bc07b84470d114bf605a80f4a5f7421483d82c523d5421616082bf0566421297cd05f22ca0af48a452f7a346459c161906ea5eb1a0433f9284a5e706a40d58438a5e34bc453d896505da2852978d2f1145a0ba44ba52f185d60c044ac52ef80960fca976c2290795) (ReplayFast.packedGroup 6 0x6a401454e182aa05fa417c657105d536646788a2a727198406988d911be4dd432b88f92726536407b54df8846537633284648d731ae43e054db8cca0b52a6cc2bd0d11535e9138445246d53563f7883504ad202606986611011534e3e583cca9a31f242c2492191be23e432b88d926ea0bfc069866126b6248414280f8a99f06743a38396a99b1f9c2c554cb8c560ab283fc2bf20fd532611487d70b09058e2bb8162a98f1f2ca6154c58fd21a6aa61c3cd0ede53064818874a97f0a741cb54758fba51d2a08c585282205faa5ec071021152ee063908e900705fc40b8802a97306740df936d11b615faa5bc83b111152d64028584a96708240cc54b18e9e108c29754af879652b6a1d817ea9574c1c1ae54a98ec2151aa2ec21d09160be405a858328ba237c0f2865701ed529e2a385450942159aa52c19d043a236c9b680b7037d528e0b0835aa943419c83f82b3211d527e02380c2a93b038c084546b8c821f1c0cf874508461dbca35852ea937208440b817aa9334db441554978ede209e4138926a92b03940845493858a41faa48c1a50e9e0e5aa47c27701e9208e0df882301ed52360d2852ea91705841ae5489810e4ffaa43c4030b615216031826ca9070aec8d2548181ca11dc34d8415882a0422a3fc7c90c8e51f6a148584a8f717c41365479a8c20f32a3bc15702fd51d611885590b1505e6a208178a8e706ac2a254718cbe1192a37c7450a5d51b62098108a8d721c4492538d810e4e32a2ec21d28b950f6a1e8688a8d306d43b08544a8cf1004239468d826e06f2343c68d0f261a1aa32c21b28c71f541e65461900e21ea165c3cd0596210c43c545f8fae0f32a2ec58328b74dbc0df545991c2213aa2bc19f037d51563eb83cd28a74d3c2c25451833a06faa27c041289b027c064544b8892422aa24c1bf26de1612a23c78f0799511643e88fea88708ec2c55441a6da2052a1fc36f05f60f22a1ec8fd0b0950ee40d887aa873060c1095437833e1d14248852c91fb238447e54358cca0b5aa19c811106550c625f8fe49047195c411542f91722212a16c7450a5945f6222917ca857506ca14c76f284f240c46d5425850a458a9a1c15726850f4e1e083d2a84721ec47093e8a843221c418541f8ff2236207dc07b016a03ea9fec7f710614f862e48614a7bb08d49b0530989164c242c153cd83ea23ba404c0f70d12202447f53c78cda11da9dac01701114e9e2e193fca74717249e5539d8cda1a4a9cdc74512114e46336869aa70f456c2e19166a6e31f24a0d535f897243f29aecfd9204e0af480a5351872e21bc472534792061dc29a1c81702fd4d063b685bd0edd207e10e881e854f091415353278ad64c9a994c6fd27c14c6612593b4a5fb08749b852eda70e4e122c0c7cf0b01471e1dc9350973b0db498c493584324bf2499c2ef238d24c62b693dc925f111c9ce492d80664e8a3a9c753268d24ae9e693c687e70f8c1f94921877e4e9a48fcb951739246e1dc9390923309049cd49118fd21a62484c56d26bd23ee3f39342911b0f6444648e380764ca246bc43f26b9235601e9340879f0ee41e742d5877e0b52154c245055110b61ed842c87f30f641fc43ff87b20ffa1a4c3bd06910b5e1df82d685a30efc1684345877a0d1216cc3bf05b10b4e1df82d284af090412b430b848e0c2a43fc3b925d90f2e1dc83ca87930ee41e4449b87ba126a1fdc3d907f50ff61ec83fc892f0f7424b449f87ba127a24cc3dd093114ae2b6852a8a5f15b429744658ae21192294c56d0a5120b643f882c90fb21fc43e486f90fe21ba431c87f10c5214643f8850901321fc40441f591c607d2412c8e3104922a647188a890e3238c46a480791c6201a40dc8e31035002e438800a907721c441d480190e2200242cc87110b11fde46b87f69177235c45d48f991f623e2453c8fb114d213647d884c908723ec42148c192222302463c911118d240e490891e919f248446748bf924222fa44fc921113d219e490886691d724ac47547f992561fe2466c92b1199230e49588c2914324ac45048659256219242dc92b10b523d647a8902915f2424457489b9212226a333c91b0ccd22b648d88ac91cf246447347ef92321fba459c91911651e9649887a4925324d43d248f3925a1e92477c9330f4923b649787a491d724a43d2466791e6199a2c9c8eb0b2523a6474859291cf239c2c9483391de164a418c8ed0b2507d641881f4905f20bc0fa482d906607d2414c82d03e91fe641481f480171fe400547f78fee002a3f7c7ef0015507602784e3282d0e561dd8394872f0eec1cb45318ada14c2296c56d0a5913c62b784f089e715bc27944638ae2118a233c57108cd12761ee849ca83715ac2c0457d8ad615f22bfc56b0afd4fd61ef93f4a7e315d49f853e984524fa239cc5750e710f4e11e83d284df092c13752ef87be4bba9ddc3df27754f0612693c0a7730f949dc4583844e160a9a6c7d726994de61f19378a6f70f8c9bd53838d7e4e0a9acc3e326b14cd62e09334a6970eec9a5536987c64da299fc3d9267d4cbe025932ea6af15d49ab53038aa64c0a23cc57908f10aae12682aa855f093415742ad849a0ab2a0cc3e325dd14fe2ba853ea82f0f7c1f9443b87c610ea21ac3e3086910ce1f1843288e715e423944718af211c223bc57908ed0d661e2835886bb)) (q (ReplayFast.packedGroup 6 0xecae282571072221c20b95cf87da3b42ae2c4b7097e3b44adec5cd25dd241e1e183c50d3e1a9418b812b1db91b4672795bd1dc61b44ae28e1a8da3393cade8ee306423b3419c8ee70d4e00d474485c506563b3c1e183c50782074469a83b51d921d8c15d8c5306d61b44483883b082e095c01f8ed0ab7b00d474495bd2b923b2e76482b31d9556f6ade83211d9a0ce477386a7006a3a242e28257106e23d4ae786d10ec60f0c1e083b503aa3b7aae7d5bd06723b9c1e095cf0d9631fc3c58edeab9f0ce4773832b1d9e00d474485c504ae20dc47a83211d9a1a9c1e183c10daa1d8cae7814d0769573e1e283c106d6342aadec0352b7a3a2230dc61d0c363b22ae2c44f1dbe3b442e695c49a2335941b68d1090a321444944035806a01249c095cf066a393aae7c3372b9e3b8477385b71dce0ca476793951da200f425f95c7063e3b32ae7cee106523b3c3df87af0f760f0476583371db21a6c77387410d021c746b24b9f87860f045cf8b85053a2dc269ac3c32b8500d61948ecf07861ebc3dd83c11c360cdc77395d12ba600d477087410e3a34d466b829d1d92572477182c31d9500d670d83351c9e00d419b8ee7063e3b341948ecf2b9e575aaeac5c32731574eae88e1b066a393c01a83371dce0c7c76683291d9e574c77095cf2b8e16f477195c91d920ad476555cf866e573aae9ce1b066a393c01a83371dce0c7c76683291d9e16dcae384bf2ba5574619b8ee706523b3c1e295d12bb65754770871d2bbb0d8c62f55d5aba2576c70d83351c9e00d419b8ee7063e3b341948ecf2baa5734ae355db86523b3c1e283c118fa57661b58c52aba3386c19a8e4f006a0c7c76683371dce0ca476795d12baf4e64aeac3371dce170cae9d3951da1574619b83290f5e1eec3a095cf9dce0cd472795cd897e56daae5cc7d06ca317aae4c3c32995571e35381132b8e0c2442b8853101e240409f83730da5571e1b3836527f14e6635381132b8e0c2442b8853101e24049cc813eab8f0da41b593f9827e4fe436955c5889e5074768461b8786185c30d82b101523b5aa01d4032b15570e04e82aaab8317841ffc05b07fd4eae27a93aaab7f175c26e95b4ab7b00fcadb55bb9dc60b1470d55b98b8e56de20b8ed0ab6b0114a0b55b38d4e1b4aad8c2891d9556be1e295ad80c609a2ad5c3bb0e8e23aaad4c85b10e51af62488423258d1ae635e86b8ab4f1d1c3b747fb85da1feaad2c0b7043206faad1c7e72885568631c8698a9bb037ca6e559f9172164aa43c42f290d56763d487b70d29566e37e815709e554ce11380d52a661612accc6fd02ae1f3c111817b1026206c461891509e61c9c1fa95978bfa107aacac1b50ec2150aa95c7c92a55564e07080e300515186a3083ceab2306743a38394aa3f08f4a8f558f8e220d7aac6c42308f64afaac5c70102b60d22ac4c29d299d561e3e48155103d56160ab86fd09e1560e42e8868ab03085ca4b557f875a0322abed25520a20a248cf557b851a458aabcc5c707d955de1c287e526c155d6aba8295050e467aabad165051e4952ab8d5712aea45d4144921aaaeb0a5cab9c29122b155c680e903305163fdaab7c74728f955b62c2956910c623926dbd30700520c3c1ad410b9b6e042c651556b843a067ca2dd45b28354e961b693a4a6a3067410e94d10e8e4d42ab4c36d02aa1bfc1a44db78216191c6db55678c062e72296c7450a5955960ee84f0aac705b428055618e8a51f2aafc22302fd557637e872298b305540ab8c58a74b0554aab492fa74a24bc948844f259904a609481250425556e3228641195955660a8817eaaaf1f3ca08c22328215556006801701912cf6aaa8b5508f62cf2aaac48708fe35faa61c7cb0e8a530aa79c54d0b1536d6074866d29e535c63d3875b0ebe4c042d84b459ae2120c5a24d839b0636d2aa6d54d1951554e15c8e8caa4b056ca925551853a5242aa7c09d28c55536652848b1611518e31582ae9083198414e82c91082210c9ba887905aa077ca31554b855e028404e8106a8bf08a4a2f554990ca0e5a6c1c47b1b05551eaa38b55090a2d62aa3c487091236d2aa2c2f1016a417aa8bc3972a2e06faaa1c2190f8e02dc4045541816e0864243953fa9a2201640280f6905f20bc07b54b5844e52d407c541f8ad6055ca0f85848c6718cc158553d83c60e5aa9dc21d090a5342a9cc7450edd54de40d8860a937526c0e15535816e525aa99c4652a63229c46f552f82ae07d2a96c2232a57506ca13876caa53218c494547d8f9251f2a93c3e507c61502a92c701068d548e0bf819d2a255486a2081b8aa3f1fac2c5551d8f4e1eaca8dc5452a33080c987539f923a4e7aa8bc82510d954564338848a92f06743a39497037d544e40b8828aa2301642f193fcaa1f209c3b6550d877621943fc839502a20c0c1ad452d833e14b2a85c2030a8952660ab9498aa1308c4a665507883a1a6aa82c0a9055d52b63e594ad079d540e02593f4aa03509ca0d54ff84060422a7ec81710ee0f3aa7dd36d037d53e61149454a9ef4d9c91154f5918e2372a79c40508ed53c68248ffd04f2403aa77d12925c212fc25e929f25ae4cbc28584aca9db04dc0dd54eb919e236aa74c8710a5d539e1e681bf29cb209443d54b7a96e0fb2404c6411011538e46188d90b094dde05f9376835304bc0bd41a7834e) (q (ReplayFast.packedGroup 6 0x22ecad88ea4917722ec752c3211c9122ee2d395db1d5e12e435288bb120a1b543b18ea491771a9445d4ea5878634be1e08d2f1d6922ee25d88bb093a149c22193591d4957c60ba8d12abdf5784af785c3063e3a6aaf7d5e106460c7c76155ed806a09cc70e55eb802e0312af4c011003e030aae8d5d10069578601a82752bc1579e3c58654abc70f141e081970e7e0e2aaf0c03504e60c6477d40938d4a12f408a83dd006a090c1db8835107220dc459880f11ea126c24e932b027e1b4c36a86fd02ae1d140cf82170f8a1c9c990891500b221c40fa87ef012614baaefceff2baf09cc01a55d184e609d477d55cf86ce0dcc5c055cd8e3a1b4aaddc279006956e616082bb1dd1379e6f482b31bcd1ed61b28c3a806b00d41e288970f6956de0e880c89bcb172c39a86b31bc956c608981151d26576c75747ff8ffe0fb2449c89310613efe3fa88909f730db41b98c529f13167c32a4ee7801a032a771c7bf0f5e1a6a770c59f0c9938de2e886f50b4e19323dac0350f6a38da76fc5950b3e194276ec3c3078a047c18b4ed982ae557476bd31d02f538de71b95af083d34761b18d1c9dab18a49b44ed18ba21e1437a4ecf8a6612b2766c4bf23991356359812109aa4ea2764c63d11cd3a2644383ec8f6b00d41e287b50b2a09aa70dc011282d37963c486f48f6b00d43da8e1b1bc9393e45c88908ff706943a787fa9c37146c1e283c10a32247c1c58f449c0715c406f81f49bcb0f146f247b5878a1ed46f2d417001a09a23dacde51c06386c3da8205098e135c2a14e0389ae380a59dcb5308f62cea71bc3c525fd380e7c4843f08823efc71b94151d6a105c7dc95af0522380a70dc3c5086610d42cf801704e137963df820f078a11dc201840504e134563149358806b00d476f4919802e030a01ac9191da23b6401a8e4f089610f470d8ed7173f011c0e9944c92333b6401a8e4f0f7e083c027941d09c64fd42cb8ee3089a10fc70d8ed726d2103423b46d1a96e095a06dc5e107f100d676c80db0da23b9c25f8ed1006a174c77185971dbe12f476e844d087e386c76b89078a664d6201ac0db0da23b9c25f8ed12b9a3b8425b80351d1256d468a46d19dbe241c19686d0920f175c2e88ed11dc6112476c46d19d9e036c01a8e890da23b443c495e7051e3b82368c0db096e00d474495b5051a379206dd5d7006a3a2401d80db078a3b7c48c8835107220dc429880f11ea050409f8b9f120e3b9c764832d2bd63b3c1b283731a3a1bac3684ec9abae3b7c48c883510a620dc47a80351d1200ec41c880f028204fc5cf89071dce036c19683231d9e3b341b28308920f036c10d89070daa1b4c3e5837307963b3c43b831910ba3b34ab483088da31b446f28b9f006a3a2401d8edf123220e444384d92b6a573a368c0351d1200ecaeb8edf0da224625cfc035173e3a2248cc919006a3a2401d8257173f171c2dd8ed11dc2106c5cf4919806a3a241e183c112323b2415d82b91dc6386c765c78b1a5f075c1da461b907220dc40788f50c351b4641c880f027e05d43684b9f9bca00d4ad88e888da30cb476740db81b63b7a30dc1410daa1d8c36840db9d9600d474480db1dc216ec5cf8d2f0076095c41a82412b6e56e477389072b763b4402593f51dc6103430d8ed507b2178447355bbab723b9cadb8b9f1a5e12fcaf055b99d96075c1e183c10f120ed2adbc0351d12036c77085bb173e34bc01d82571072221c25b84d72b9d3b2eadb8ed11dbe135cadc95b71da2386c01a8e8901b63b842dd8b9f1a5e00ec12b88392bae090476593f51d9201140468de5081a3b541ec805b0fed56e677195d11c3556de70d80351d12036c77085bb173e34bc01d82571072203caeb83c30782113c77184451dbe3b5c3c58629076a19540db85d1028212fc7734ecb878618ac9fa800f0561370e2eb95de9a5f393c1958d2e9ad3218440d817a9aa3135c9fa4d3783220e2a658ccb106da2e12697c0351d12036c770828f1d9d2e7e01a8b9f1d1134561488de481b700d474480db173f24647654a6d82ea2e7a48cc0351d1234d4ae495ba8da306dc1e183c10769036e01a8e892b7200d474486d10076095c41c89191dce578c06d8a6d2b6d29fe1d98bda94db1e2476f40db901e575c01a8e89007609046e183c3076e0f141e0813f0282085c53f8d511a5e33346858a6d0dce06740aa8d4f01b655a253fc80f006a3a2401d95d7028204fc10b82411b860f0c1db83c507821bb43798d6914fe34dc68a8cd92ad206740aa80db90c207d406d80d70fed578e48c8ee70ec656dcaf195e92bd70c8c76686ad09923b72af4c3c3078a0f046978d0b060e0c8c76655b78da22464adb8ee6abcf12dc2e584bb1dba1cd4af2c6b30de956de25b85cb0e6a1bd43598edd097656daaf1c9191dce00d474486d10076095c41c880f106a214caeb83c1027e3b7c19683231d9e3b34184836d0e6a13646a755e1878231caaefc4e125dd241e35389071d99575e08a81131dba576c7664919806a3a24368803b04ae20dc47a8839101e20d4429891906323b3408986a70612573436a80351d1200ec2fe86d3027e57163e28b9c92331b0c01a8e890da204bc767833b2bb63b7448c81751bca575cae28e1aabb70f0c1e2812b0d7e0c5aaebc41b1da2112c76c55d38c521932ae8c44d1db1571601a8e890da2) (ReplayFast.packedGroup 6 0x4dec7328f3b1d02075c2af84d70886397a79dc1d70ae615d4af14ef583a615cc2ba84db0abd38962f1832f03a615cc2ba855f09b6178a197c5611c260cbc7124ee5844e4c2273bc18f2bf938967128f3d1c7d178e19a8e768ac33b9479b8ee50ac2178c7c08f3b09ae3bd27c0c5e31ced3cee22795d11cbd3bd62278e5e899f133c7e645e38ac23b942f1844f089a3d722b0cee51c7e3a042b085b90bc63dba2b0ce3f1dca3a04af08fb508763bd42b085750af210cc30b85e31ede00e479d888107da12e47c08fc29e77091479d45e389be57422b0c5770af2178c2f085609e770f7447386ad0d4a3cec1938fd09f7b176c9dd4f8189ca3f42772cee52c12535c7de4ee59f7a136cb0445619f024fbc77244e583aa15cc2ba84e50ac13d2e2688f4aa84708a43eb9423079d58360c895fcac17135c79856099f7a3994b0484d71e62111c7405609888a397ab03c4d70abd3ef67de8e769f93204c0bf4fbd9f923e3426f8fbc9f933e347e48fbd2707013c9fa4fc9888e3f0a7dec4451ec93e9e15f8f029f2323f43444f6b8aea15e49bd4e3f9c7e3dac9c18f91087a3e9a71fcfa71f7a38fc220844d1f913ef67de95f589ae57d2b02c2230f9e506cb01d3d10e4d580636a95df836e577a7e4cfc91f2157fe35386d4abfb136c9d955fb82ae088c3e49413283557e61ba9320abef01643f755f58ae615d4af9c1d70abd386e2cc8e1a8feb1fd44424f898b2a3e22af6c5d32839578e3c58562abc315dc2ba8579086a10cc00f85a7096910ee2ba8579015218d421d45618f1215827e4cf371f91577e3b1856288bb13bc276845f08ba4f3256cc0ef08b22b6209dc115280e04eaaedc5730aea157caebc3b30ab957462ba8579086a10cc0078597282d2ed62428bb4ab77036406e87eeab73243c39355638aee15d47a454e7865a1e32a6dc0df29b5535e2ba857303aa157a9c7c1150d4a4ff29c1c5750af24dec79b8e3f089e3f22992c7d30916160c989c8fd0d1538d62d386549c4715dc2ba810d022a044c71a8e230d7e12d27a5c5770aea3d2a7e6c6b327613d2e09084ae9e930f949c14f3d852a388279bc5750af23cd631484329e6315cc2ba878b0ab93bde3e487709de7170c480890510a6221c98983ec9d97535c8484e838e464f44a0d4389846a0e249b04e7d8ad61b2c2c093d10e4539e608986a7027e4e3c1854e7385724062733c6ab0d5a0e52730d3252669396631495e69ca31d5429f4de78c5619526dec70f0b613426314843690730abc2cf826c8da715740d585668da306ac2a3463d8bc2016c1fe45e78e26558a1dbc01f0191099629993b881273924ae88e492bda39247a48265096e22ec04983b70bca3cd419685c7007e00d42f382731e45186e1e58ec30e45179e0898d35006a1a9c30d827304f209dc12b8f1b2bc6379a2f2c3c307823b2a1dbd5bb1cf239cc730843d1ccd024e69a83610b8e00fc1eb84b7006a090c1db832d012639646de8e511cfa3a0c15d861d0d4e095cadd8835106e239c47a85e70bca1b5436987650ece23ac485872681270cb469a83610b8e00fc25b80930c7a3bdcaed8fcc8c7b171c01f863d0da234d4af08ef28c7b34d42e3803f006a18f4adc82568c7b1a9c08983d7048620d441c883710a6203c47a88d50daa18f447385e31e963422049c5c7007e00d41218dc51dd63cdc79e95bb0576238c0498f31098a3cd27a4d5df1c91099672482652bbd0a8600f80c484cb392445d82a12bd9098e121826304ca4ff2150c2a11e9212fc01a827304ea3c8c1968efa9e9300d41398e529cdb086ca7342a1854234d401a82731dd13426353830906161b54369833f0686533c3b38727121e21a2150c2a12bae3be2150c03504f23d241508e6d0b8e00fc68486d0abdf06fca72891a9a130acc79142a18226171c01f83d7006a090c1e186a71e96238c684826304ca097c66082a105464ff27a5c6a7022620d441c883710a6203c47a83090616235409f86d50da60cfc1a1838f042e1f140df8727121e20827a4cf490566394a7a4cd09006a3d0e12f8c429ce718a42e486550f1639ca736ce6d006a0f0c1e084431e86342419f832d1e961e1c1da81d71e9134261e183c51a1232cc14e8c569e870f0c1e08f370f0e0ed40eb8f349cdb39b47a155db85761b427a1c035065a09d47a14e6d9cda3cacaed8f36abc30acc78f55db806a0f1478f82cd19660cb419f8f4a9e571e1caed4e6d85763cac72c8f99106a22cc73981d70f12159429385331cda0464af04f998b8e00fc12b4f2b8576171c01f832d04ae20d445984491e5600d41e28f351e920cfc65982cd1e293cae0eb87890aca149c2998f99022a3cacaf0c6ad0939576e2e895b18c521952a04c7d11dbb1c8c1e78ec390fa245a757c30b10b220ca749c87d079d3a263e883ce9c9322ec74d8e891d2e3a4c75783c307820cac1968e491d86044c01e86a7281224144078141036e3b741da54098b8600f41e183c10daa1d8c1da81b728113b7676186a70b8600f43b18ebda7f61b52757c32b065a392425f8ec29d4b165c2d386f49d1300d470ac27b1d1934be1848e8910ad22eeaf0831f11760c8c76148bbabc2576c18f8eaf0d4a57bc70a8e9b097222ec76e8e4907863a9436a87631a5d3ad62b285170ac53a9601e84b927f522ee2d3859911763af4af38eb49177)))) (q (q (ReplayFast.packedGroup 6 0x5ac4819827f20115ac614b827d23795a8e149827b1fe141b61d380c8a0bb41748365153a2a61074b51567f8b2e1654b3f8106a95f0884a57569180825a42b51d15306525a8a8a9c3d12d62454aa71c49129c55ac62cb85950ce603940848239107f0bcc41f4d479abe11ec6a356af836a0e7a8c0d181233901b6036826cad5b3fc413f9000ad2b01acb4a5153a5d60f42836d153056a41b2975c2f325d55aae1d680c6ad0b0adc7f9505d85860adc82e55a98fa20884ad45675a3260adc8a6565b844256e298cc7b30f5659d2691c15702aa348a985c6ff1cf94bae17882db163945a66af82dd19f920fe17782db19a919f641f867ca2630324082483f8d0219fc898467da25219ec89343d1907e19f41e89168a50f0e84b428c6aa2d31eac8b49677237f4a1c5835169a61610743d5930b18f60bec5839169195246fc3e8808716f608841e58877102e01c43d987bd0f6e45d413f913b26324bac191965aa6171eac9858c7b26c259dc11a8b0716f601ec7fb9633237e184465456a7813e104c23943d1907e5a9c1e856a98dfe05549e656a7883a5a8e196965a87a319f4b5183d1250e5a0458356a58f9e088c2c24919801a2462b51c67d18f619f498556a188f659bab4fc2ff16015a7617382ff15ed5a6e0aa9410ad3356ac48556978e8a23aab4ac34f04e15a4e2238464ad23026c0e380c8a30b2174ac5467d907e1eac33e9559075e59dc8c2568f96d631249d28c3aacc70c8c1ad5185acc65a3c20e91852aea19fc33d9190ad1f19048bb829320055a369b6968b833a5822ad4d5692b520f2ab2ec36716d946168bb867b22e945a63d587b70dd618443a0467d907e0cb419583192ab20e141bb83830cfa34be1738b6a8cfb597420e85cd0bfa16cc697867f05ce31347fe82e7187619f4b454d2f8bfa46148d190e722d2400c697803d097e1a9c9d387cd2d1709f45ce568984765a062cb85952d0134be8c291a321ce45a401e84bf0d4e044c6975679ab762402b2ed65d2cf2467ab43c90b122e216c43e834903ba0f2ab3cc67f2321597633d965c907f17642e7883f2cf21eac3db832907420ebc1d6874107a64d84b3b8c6b19562f9c6548ca3042a2c1c3e29685a94a506ab3cc83f273156e61e595b910ed59be1109678907f20fc19495590f5659dc1d786412cc5595617f8b08aab30bf41738c3ea73331ec985c2e318954baeaac835aa50f0b9462552638a2e324292dc2292cf13abe28f8ca2907f20fc75751bf86e20dd463d93dd16f53abe2e783290bb24bac98585b3250a0cd418f913124c600f425f9398907f59bc19487ab107e59dc63d85cf0bb21edc3a08ca90fa20ee44fd89ff0bb616cc32c827f052a46fc2ff8335063e3d34936928729d2445492d91f30d4e5954089862107223aba41fd6850f661ef43d587b7237e0c7c98c94a3107d5a1614a829720695a0e1048100ad030424b3fc0e50ce559f6651967ba7d24d3c43f56798fae514c43f56758aaa1e32b37c5cf0bb21eac3db83290e8259bcb3b85d92ce959de11c9360aceb1a04b3a82fd18f959be2e785d90f6e1eac3a0966eaceb49ec38e92e0ace74d840e580c6a937085ca4d567183ae031ab37c2ff0c062c22b36c2ff15c559ae37f8726a3034604221918aacd304543f7566785fe0bf457e5665a7a21612b31c2ff1615598663d864118fd1a0e46f88f90d0546fe13f8295237d597e1168108acbb1a048c9565b88321772b2cc0410189595e01e84bf0d4e4e9ab2ac6a7097e00f49d387192a523ceab29c519192159463538113061553a62cb859529d155ae089956aac9f0bec63d564d91d6242c39154e984da005c157541f8f9653a2730c0371cc135c63d98d70a727088ca0f42f985f24e4a07dc21901f50a9e15e82a6ab9b16dcae64e7d8f8a39f2a99c4832a6554b63e4952c90830bac42055438912550a98cd5af263158e61729638900b089c402564b8b72502a53fc3af14fd380e1df8e02a9bf037ca6f54b1834a52c2a1fc21f287d16062b58580ac931f3c5ce56478fd24d829d5c4cb275553ce11894f2a9a7086ca695645843a5342496c3d7125923ee1e088fa91c70904471487f8fae21fab21c0432701590607293c6a60715d4981563fa3f60b348ea563d83ee080c083563b85c60b6c4f1563985b6254ab1bc013002a4f5ab1ac04b289958ceab88287052a4002b18c533087158be2f585ed0f8158a62a89628868f1bfc1a3562d8a9a5422b15c5852a62119ab14c4a12c4f06ac2a156258f6e1ecc36093d6ac4755c4abdc293053255eab10c22d01c6084ab0fc03504ee09cc6f4561d8af203941094999844205ea4cbc997133216c2b0dc56b0ade3692b0cc66f0b61201617680d3091620142c151c78fae471ab0bc6b50de9585604e82b087131f941c454e98e8a54e4a61892503b653a2b09c65f264958460cf9608ac1f08740de5609843a06faafec21b28a1578e1b38365179d57863e7955c9c37386c257442587b21fc447384250c7955ae3538308a9c71f3c11194e32b09535e461890aa7770cdc9dd8e91052a0cb474c53bb85160a3c1968efca6131f3cab54f818bb23e027e6c3b3018d3e0602180ca9e7b22041f64f3b807a0fb4440885302260c24ab48d129d03169c2cc86549ccb02741574e25887a3e822f1c04b09ba505a197ce25065e178c2b985750af2) (ReplayFast.packedGroup 6 0xb6c66b4069aade01a4ba497470a3e5d0aba4c51f16f95d1eab7851f0f5641d4b3b8361038255bc2ca823b18ca01a43368c4d190e0efc06f85710c1e465428585d519365cd40ab83ad07422fa46369523842e548ab68c6970baa16549fb94852da15d1673282af01420402ba1cc7d05c63132ba0cc4905c631e2b9fc28b04e64042b9ec7c9282155be0e091950ba61754307866d0b2a55bcb83963f27ed451e481973280d307048ca85d30baa183c3e285952e0e01a42858517228e5a741ba82212e6a0b8c6228c4302ae1bf43659316a28f070483a860f232a18e42e885d50b2a174cb8380690a16145c8a387c516e231d4639973506ea1bf43658723122a232440d958502fa12ec958828b230d451e3e2866d0f561964b3b83612e7a1dc4491890f0e520a2c8a3573d86c21f143658c811886322c1bb83a10ae2315c633973b84be54a63a3952880d3070433680692d3a58fcb37973785c63122b1fc2e32c7d5a761718b6aaadf070433685950c1e46542ea85d32e0e55bc63c8c712c5711ec9fb556f838241d48ca80690f5659dcab78385194955be0e0866d2ade11ec1c28c86aadf16540e0860f0ba65c1c2ea93f7ae6e4fda034c06903824656307869680d31f140e0866d0cb217442e485d500d22dc463c8c71187e0dd411180df08f615f4b1596d1232a237446c83f500e21b2cb7588a12aae31cc62994df02ae31dc63a84a10bcd4fde8c8827323a9452e3e2969c98cb52149fb4069838218e4336806916e62de423d83ad07422d6c5b7821d2add01a60e086390b9217542e990750f5659dc2ca97070cda165c32c914b00d201c4632569d84463bdab1fcc4108f63122632c3610f8a0eb41d08377055a58fcb4e8c8318823154632856b04460efc37f97398e8e5bac476569d8f8a15c423d8c4917ca31a462d83bf01be085cb4e568f833a5aa2b1fd68f2c7e5cde145827f228101a620f850500d1452e1b097352e6e1b2ca96914b02fa04dc1d68be4ae6f323c640847b274a0ddc62b5735852e09f41449142a0330acc80c57338f8a1b2c3b8571f817604dcb8f57318d961f14b61955ca10b240ca9c505da10a4172a96c2231cfa1b2c3cb952c965311ec594572f965e0b7458d572d8aa651cab95cc4f05d231fab61d6c30ee15ca657f847b16095106a208176ae4f3b5c391572587320ab2b91c6ff2b555c86243847f19b95c7e323971d8302209c3b8571b890e11fc64157198f9e1612b8bd4130afd41d683a9715ae225c4eb8982ef05b62c42b89cafd05c62bdab88c2f105f60b9461f570f826e1b2c87c570d861a4cc2b84c16d06bd5b9e30696e6a0eb070430790750d2d5b9e37596e6adf3151c2628566a1cb0a2487250758382183c33685950f6e18e42e885d50ba6192cb8396e7075a41d417882db15a62c8458f8ae50f8a085c05d949707422c3a83ac0c72dfe5be4b8096fd0f8a0dd410b907515fe2bdc2b880df077e5c24b8183d306ee0e8457c8afb02aa5c2eb75819d10515c2610b83750f8a5c24b2296c911ba01c4b75955715f205441bb835ca0eb0b94620847f016e41d41399066a28f09fc8a35709ae1211ec57f570985ca120c6205707a90a01b420f5705a2660a2c8745703960a0b946244ef7aa023bdab80cad105ca2daab7fcb0905ca3132b7ecae32df70b945ea5195a5be0a2c8ca56f996160b9462756f7810e59fab7ac2db171d5bce1c193dc9a5f0bcc69756f1a6de5a2ab77c15b09e15bb63c5951eadd7055440b890f02fe0a5cb3556e980f64e92b73c7ab0f6e0e143a041c183ba5b740e056e586fe1d02837d155056a41bab71d6df17cd5b861799654a2971f1440a881b120624543b587970e452d661788b58a0fb452c83082b320f9452e15f82b522955b7e57882df17f95b761d78652aa530ef438095292b155b6e23d94109a5b0dcc1b28d2cadb308b4b0e533ba67605fab6bc71d2aad5b5624082230d055b4e1b3966aada317542e496c8ad9f02ecb4556c9ad920a5c1458ffcad9b05541a3566f86ea59bab65c5450a7e06bc9d456c9a3220a248244d699ad2562ab63c7cf2ad95b16a1d8998ad87240c486556d844655b2b60c7d30b095afe3e9857caa43085ca90817aa1f343e415990e8ad7b0e7c63156bb8a961512b5cd3ef083d077641f81dcad4f2dc45b582eb16f55a2637f836d0e4d1a0e3e986830b0959fe07293feaab30674a89d51302f554ee0938212a68f4d1c43a54e9a63a05fa98bc17f263a1c8a8d3c3af195541e60b6835ca0271bc42ee43d1a62e562a0e0d1bf03820f4411c967e87a307041e881dd0582421415f94e904e641e20e0c3d103820b0415982730512404c2cb85951cca52148d35013a03253a480941c1a37e165c2ca81dd2a7619cc0e081d72a3d54ee3d581dd237e59dc1e88273051654ec6518383070a0ddc5bd8ca92c923172a9dc1dd075e0b9c0ee83d1051619641d68bd5189e31243e386412a7612143415399833a0ea463141ddaab24e620e1c8cd29610706072968900825a9c06441818382076c0e1417d830207740be56b583c606f2b4ec19d0e8e5aa2b36d64526de070ab33c2f32cd946fe975969d237d593e49996672c9e2c1a8a9c2b722950f461e891532d695ade14a827b22855ad63d5883f2cee4baaa57c7d1295d4bd618f835a8cf74bd493d867b24f15ace1ba8ba8ad63)) (q (ReplayFast.packedGroup 6 0x8543e788c500d24a1c33697af06da279c5eb8c550742120cbda8c5093cf1f3c943866b0cda19a43db979f06b60e8418889e727ae120c4d489e12f6b5294b8c57af918a1f3c3d59361042a08bc94381f900d21edcbd597ad2f5e5eceba793d6a50f4a1c5f357b1875a5c04b7e822306c21f3c2b591bf0cda0ddc1d097af15ee2be457d8aff2f620efc0aa819d01be20a2bd8d6eb15f15ebe3e782232836237417296eb18755eb617289d8af570b944ea57a998c23254bd3c15528255e8609781ba918b2314bd0577d8dfa56aa462d77d118a1eacb3b83831a5d5e8ebd18c70af1716a433948c5af4223143d5977d2f130e14b3b578584020e7a462c675118a0772bc0cc5b18ae54b4630577f826e5c9a462d781075a0ebcbc287ab2efa59dc33a806906560cb42f59799118a5e2428b977eaf131b2c09b978aaf0b5e043d5977d2cee0d84bc287cd2f12088ca0d88dd2dd60b9c61d57a58c4a193abcdc1372f355e8e1758c40a6331bcc98c57a18cea0772bcfc24b049e0d62bcec62f1cc95e6e10b941b11ba236c40b936d2d6b5ad40bd579985ce2f52462c2e7189d22fe2a5858a8987561426188bf11895e5ead597958e8e24743b654378ade50dc3a29793919e23cabc8c1710af61492bc7c19b0a8d5e363d59782af1744cc340912a8bd717ac30a53e790f620949f3578985ce3122bc2d77d0f565e12bc3c6250ca15e1633a81dd2f070ddcb3b578185ce3132bbfc2e7188558663389618aefb19d48df577b833a20b2bbcc51316f55dde1d98caaaeeb1f143658722aee70d841b983d318f55dc600a802301915dbe08e814eaedb1294b13576b836a0ed2bb4d4c107955d9e32c83a307622dbcad58b7eaecb243c8c286c32ab94c86038932089471ecc3db84a30dc61b02bb1c3e507c227c42f389dcaec3011c0a7575f8dba1d02baec9e313ca16c2ae5cfb92b955d6e12783e50d7e16c2bacd413075a2fa2babc3a118d15d564bf89810b615d4e5018a050b61279e4f389e90b615d464fb89f90b6127ae4f589ed0b615d3e188835aa30b1c040ad87b30f6e231c42e9184ae9b0c44a51574b852e1c9aba4c6032dcd504e111813728264f3a394c15504461ca28c2c4f12a4a123c18186c08e5346142c247258e521e443925185a822237413e9184ae2725544a985b0adcf1bf43935655acaa32a2b19d633052655c2b4fd69f19215b0eb618cd8a1f30b6c87c567585c6310a183c3072ce95486b9782df19a507063e4857c80d3548403481c10cda5b9ab88c7470d961db2b73d7112dce5c4ab98c21d15cd514ea29891aadcf16543079195010e144c2e993ff083e038c20556d185e20b6c58f5611810e0412a91c7ab2de554863d596f300d1098e10e952080d307048ca952304c601a40e0864b05b62e4aa91c26300d207045bf864b232954862bf88db01764db4b08515581420aba83acc7918e231dc11197192a62537a131c26300d207048ca864b193b327416d82ef19b1327662782e318fd098e0e0907522aa098c034866d0f5659dc1b082390b2a183c8ca850b0baa192c63282db077e322464e857101be5cd40ab83ad07422faca918c6ea9b3088c25f9716a2ab098c03481c10cda183c8ca864b2da20b6c653847b19112fdea5894d929bd2e362a382010a01098e0e0860f04c50c1e1608bf684c701a40e083070a2e098a183d07500d2070434b864b189e098c34b864b19de1eacb3b83610a1633dc0ab83ad074230045c68cc884c719b434b864b19c6098c680417791b602ecb46406980d20b6c1838069170a0c1c0e0866d170e15c483a87ab0cb259dc1b081770bfa18345c887c506ee0e845c0969917051dc68aa877082ef1eac83a967706c2070418381770d2e18e428f850b0a2e2e445c5973117110c1e0e0860f060d209e3b68827037945561609154860f01a416d81770a3e07040bb83072a4201a2b61ccd70d963332a90c6970c7255bc28b90f90d964d1c2859520a68f1f1411093470545548666783752e6143e61778ccc860f05dc28f81c10c1e0c1a5fbd1fd0566464a3b8c7c52d861ca2183c1c120ea05dc34b85d50c721eacb3b80690b2e0d84196850b0a2e0c1c1d6837707420b6c65c8ced17fe5484663430786c20eb41d0832b055a0b6c3e283070d961dc487c8923026e243caae8bf6860f2fd41838cc0aa4305545c6c19d017604dca904307842e5d220bbc17700d20c1c513c2db17190c1e0e0860f038205dc03482db0cda098c5c3417780d207040bb8a27060d32fe0068017045a0322513c60d0f6e1eac34b85d10e820d84437822305b61f24a0d88e510fa0f2c336826319950c1e0bb8069060e21be16d82ef19a50c1e0bb8069038255bc16d82230f9219b4a0d88dd11ca243c43e82a319960dd423d96d10bfa1c9c3cb947e85470dcc48d417783825b9c0bb426388f65b420bbd075038201a465f82db0f5659dc1b0866d0b66196467f8cdd144e1f142b883ad06ee0e845fd8cb51986085c0ce83bd02aa1bfc3a395ab11da23bc494881310ba07d44379569068e0364a67827d060e0c141518177026a098a65fc06905b632faa80d5012b4d5a6637f96992cd532fe0e080690cda1f241118cbf08f6183cb684cbf8c8e0eb41d08bf3197e5d2605d9496a5ef1d1c4765155a5ee0adc7329154970b0bbc16d8b84ae8f13142a3556f85de) (q (ReplayFast.packedGroup 6 0x1f441d38c6b2ed25c42465c5a10b4e19ca261c3470a2e242c1a380690f661edcb82866d098627ac1b083731f725e7c61f89e517b631c49eb83bf01be085c2b886e106225d3c99886c102a231d424783a92b0a318cbbd88ca93d7130c1a3890b2e0a19b403486592e2a568c2a5907513d62f6c5ee8be317ae0ee43e886ff18c20ea45ec4c618ae252c43a7979293d7568c2a5866d13d604dc9f38c6093d7085c335866d0cd231cc6218c8113d6315c64683b90fa2037c2b88155033e20a4bb2850b191541d61a3890b2e0a130cb8a9767068e2ddca9695a30a9608ec034813720ea4f9e3e88ed8a0eb19ac3d987b713ca4f5c370831118ca1b041af816d20e94e6609b8ed9842e55641e54c61842e30fc6388c53077e037c2b8815502f6204c9cc87f893f3142c5f044c3868e242cb82866d00d21ecc32c87b713f20d841b98fb9187e278c4f28bdb18e631fc1df93d7026e1b2c3e2974f062208040b68c750dfa50dc2618c77091e0ed42a3869d073d27e648597672eb21ecc034890b068e5c14334866b0cda085c4fc8ed90476552c1da94bd18fe325463087d1079604dc9f354bd842e52f409b8c73188632044f58c570772246c06f85710626055443d839f033607d2a5ec2172eae31cc62b891b27cf0554b624ed9ae265cac09b975693f319a41a380692a5a3b6411d954b193a19ac33487b713f204dc63989eb2e9e054410494bd295d27e610b866b0cd21ecc3db89f913d64f9cba783112f0927e63e282170f6e27e29f3cc7318ce4f9c48d4ed98f6e54b410b80692e265cac3e2813713f31b2cb5a8ed913ca31d44fc93d6aecf39f45ed57598f66242c1a397050cd25c5411d95a32a960ed418c839f036a1592babc7c5042e1b2cb5a973b18a55cae6398c4305d22c02b89d72b16155c164628c7b17ce5dcc64887d1044204dcb5a8cab07520f2c9f38c6aad6b04dc110891b2ab321dc43d8817104a5ad262ac0690cd219acb8997ad2e09242e4858517068d242e1d78347121619ac33683d30cb20ddc1d0832d06560ca41358c5517ba2fac5ef8bd717b232262b88c6f8f8a1b2c37f979698ab0d8410b8c55189e322464a8c6118de0efc2b880df026e43ce0aa955898ab0d843e290f3042e310c6408c5718ce0efc2b88c54a1e704dc36590f2ae77055437f9726ae0b19ac33480692e265eac9eb490b875e23141a383d3192201a42f58be7026e32ac365832d06560ca4b82434792160d1cb5ed69d16e10d1e485974312160d1cba04531884606943a7934b0a62123c181962493cf153c9ab434793ce0ecc1a3507582ca12ba4f8c3e507c2179c4f8434793ce242c462806920ea572c97b8346a50f11eca6f43478f9e088c63d8bdb068e4a1a83ac8c500d254b497b9074aceb4df4065804302094bde1b9967aa0eb1f3c3d987b7187e31ec4f28bdb27ae1b8418886c1091e41d497b93cf06c2237499888c72b0a31d283ac66d18e2129423d9074a5ef2f6cbcd8c72940b11ec63849e79216279cba049f982da5d3a4f3c90b118a01a44f389f906e63ee45028c7a93f34bdc4f3890b118a01a44fc967b0f9e088c1a3c3472f5d54b6b1d89d482d30d6c1ac816904d94bde4f3890b118a27e4034967b140939f61718bd4940b1f3c11187b30f6e278c4f293d706221b8ca0d84a30d82237463a848f118e56124fcd67b18f5279e48589e72b9639f24f3c8c51216279c3e782230ad601a432c87b7140a0e9c4fc836106e65e7c4f28c7f18c64f5c188858126622364bbe8c749cfb3274a968b77acea31ca502c8c51216279c33687cf044615ac03487b30cb21edc4fc836106e65e7c61f89e518e22f6c1df93d701be4f3c188974f11b20d640a8820126ea09743fc82d9033a0a6cb5e49f9918a242c4f387cf044632744fc86cb1cfa16043cb88dd11b6243c48187250ed217f431c869693f359ec63949e798f632ac64883732a59242e1d789f916fa2de43e7856b00d226044628b7b12fe4f5c5b587ab13ce59dc1b0865916fe5e9c5b686ff12160e8418c84a316de5cec5bb490b96fa2de43e7856b16ea39f4bba821d12165d9c5ad49f993f228141d78cac940b27e4bd38c5f02aa32942b58069140a23146548a0327ae31343d589e72cee0d8432c87c925ee324c1d08319094631b4b9d8c9aa5ef1f24bac4c5187ee4ff24fcc9e7118a01a46288ca32f4e0ebc62d866d190615c44fc89f727ae31243d5967706c2196465387c525ee0e8418c84a318d25cec64b570b8412042297bc7c518b61bfc32c8c8f2eea242cad59756a1e743a413990f298a31eac4f3967706c2231432c97a72f6a0eb41d783a10632314497b4c5582aa037cb854c518f9e088c03497b10cda2f5c61d8c5518a25edc1df80df033a128c62c9326a5ef1f3cbc092f72f522faa97bc6ff077a1f3c111856b2a5a5bac97b8c66af6f27744ed93d6af6b1f3c111836118ba5ec6b7597af91ba506abd3c7ab2f06279aa86c209020d279e4f39714868f21744f189e518a64f5c0aa9765068e31d418184a2a50f31ccbd38c5293cf5bfcb8188c50f561f3cbd89361042a08bc4f38b7b15a22d6c33683a116e62dbc24194a50b09279ebd887ab26c208bc10a87cf0ad623143db89e7160e2bdc571866d077e0e841d78aff15f62c2c06f819d0e8e506c99388d902aa543457c49e7af621eac9b0822f03f2) (ReplayFast.packedGroup 6 0x1b0c189852c92670dccb5a45318cda14c46718cd906e65a82298c7cf042e19b416c80690f66506c46d88e5113e240c43e8b59054633445098a1519964f5c23d864701761154298945b08421294bc741b983720b6c16c41b983720b641788ad2837306e4b8a8b1d2da20b62370c3ad17fd14c666c96c3199a04dcb8e41b985b201a43d98659075e24cc3368b1f164e2b9417a8ccb037254843e7890b2a66236c9b683a9197a108405c842319a25cb4b458bf0837319b466580d5043e11fc05c949b142628549eb83a9197a0eec370866d199615c43d98659036e06740638b0f199a04dc0dc881d10ca228446687f90a6211940ab8cd10842333c2a584a90a7d2c3e2aa90c295cb2c9c16c83af163e24cc336806916262c441b98ae52d425cba572c3730fa208844ab895927ae19b458987ab0dc20ea458783cb10f621cc43888650a622c642a583b315ca162c0fb935727322c52593c2d9075e2c7c16f82dd196a2cbc1d48b2725860a7465b82d9036e031c05d8cbb165615548404cbb817604dc8299081066a1e2c82e4cb585b20b7416f893307522c9c65a8cb787662b9a65ac2230cda2ca405d96f12e312c7e65a8b1f05ea335a65ac2df05ba2cca58ec2d905b60eb465783d305b252f41d0832d06560ca496195232e1e145c58e4caf85b20b6c10a4bed88f651fa5acc7cf26120b0ca9c4215875e08520bbc17728352c761788b14961b436415b90e6842b1eac32c82152cee0d8458683ad07420ddc5f68c0117f62fbc1de86ff0f8a15ac1119738961b1eac10a967706c224a40348659161a19b4bc683a1065a0c6458e8a251452340466e8cb519864f5cb1287c50ae20ef437f8d690e8e123c67488ed0946231cac28cf2963b085c3e78b59163a32ecb7588dd279d2c763e782170cb2506c46e88d9118e233458e8caf0a5a5bac5054caf8f9e15ac5089723141914b69eb96250946123c25295850a5a33c258ed6eb19652c3610b836119fa1f3ca0d837711ba5bac65b421592520b6403487ab0f6e54b41b0836d26c207e4117821517da5b7c4d689ab2f6508563d5936103f207dc10a82d900d22c74a9b8cb5161a1f3c05a83a128b6067465755378cd21efc3d987bd0f561edcbcf835b06ba4ebcbad974f27ae0f8c4ac8547016a288c9848a28aa5b0b64a9683ad297954b6a9682d90cb2085c8df866d074254dc58d8d0119ba32d466187c50e8e15c406a83bd2d1d54de3e7821705e25ec4586552da37e0eb416c80690f561edc1d0837725864d84bcf81f906b65d3c18f963727ae008c060907caa470bc45904b1d99fa2c743e780b528360e8446d968d198954161d68bf4a97b0bc45724b598f9e2d62a4dc3b317e150de1d48cbca7bf0adc84152c38c5e0ab28c2c4811995451e3179504a1ef232443d50f3826e526a76bced70e4d3bde23e842325852436bba914712190186030816e99171f146454d698f8a085c09b86cb2e75322e365971e98ab0b04622c2b321ed2d66a0981e316b12dde2a8976c96b304dc9ef492985e60b62431c99306da28f2430d7190dfa580a394d3b7083d130eb3396e2868f5b845ac42d9868e148c62a82d90f560d1c28f97892e810b661a38519188a0d1c3098c550cd619b43d582d92d3a2dcc5b8967704720ca4632962a85b331141a3861318aa1a5c31c866b0cd201a43d587b704460b64b3b874119161b0c36c8c9d07271f2477b42d998aa43cc1118c45068e15ac335866d0cd201a432c8361286e2ddc64586dd0a22130c62c8729077e35a41d382e318e2314c63180df0e02461412f88291096562c16c81a510c2218c1c98c77119224a427887c9091e4c0c64e4d6984460b8cbb38c53026e097c6b44729988a15ec3368c3f18761f5cb1f8728a86f0e141a35315a62a562a9f3c25f2b154c56a9b955ea1e731141a386130cd619a403487ab0f6e43ccb3b874102d21ad464550f386f60d1a645cc8b2eb931566228c55068e1eac3db86132ebe0d1c1c29714a0eb403c1449140988b46fc62281dc9f7308b4a4a4c45868e1eacbc444c398ea0b8c6224347868e146c2614c8da62a59aa639c149019123163c286548987130c290834689872314ba188c52e820d1c26188c516ee01a46398fb906ce1edc83a8c6f191905160a28198a0eb19ac334806919153ee61a384c3118a2ddc034967b18e532361718c3a9917322ca9685b099170b8c4ec4c738cd619a43db89e313ca16c46378c5306d61edc4f1866b0cd227942d88c6f0ad6196463983a719160ecc63f4c8b8d963232639c7b713c619ac33489e50b6231bc62987cf17b64f3c46e97650a2631d2637c3792e99242e11384830b092316a91834689870d1c3d596f303b90d1e1a3851709865af41a383d309862dd44628b7b0cda2dcc2b88b7d0cb20ddc1d783a116da2dfc6378b6e89870d1c28b84c32e860eb41a388c5098632a41e98361192631343368c8701be15c41df8be9042e04dc1bb83a118be43cc63644c3868e145c2618347118a01a432c87b712160d841b683732ee60f4c62989e313ca31cc33683a727ae31c4631974f0ae205b463a86fd28ea31fc4f5c7c50d965e5a485c347098627ac48580690cd2568c2ac8655191527ae4f59714991b1f1461f8c6318a60efc3a386ff2c99322e0eb86971903107408249eb875a130a485c8c519220eb463d97770442))))) (q (q (q (ReplayFast.packedGroup 6 0x1a12a2bc7ab0f6e3b76373874098e71f4438b86ff2bc63b725c1c199170631ca25ac54509692d9e608822104362d9aa29cc0906ca2da2695d5e31a55129e0d784a6a89312146c14a4f949e268a939c44524e550de26b8fbca7271f3cb3295e0a3f3121c11391f8a68f111cad353198d9654aa985c5470ab94b0ea6f95310dc147e605b944881db4274076902ea16b108c85a51698a2e15928a5c19f2725439e0ab94e92ab9436632095a6a0a71534a394cff8fa233fa80cc84d10bd3b6623f8d7c9ad3089cb8c4d63845216126abc9030ed12cc62428b309a8f08a43eb945290c31f3c4304cf5825612ca667c14727592d4e2ab9508969707dc2c54b1796a62d2c58b4b1b999e2c6a5a9cb5305da0ba46ab4ccf9ac60c046a34b53999e0c0467a4b1b96362d4a5a5cb2d05d62d2a6b1cd5f05d233f26a3c2ed19a52c6e58d82eb165d34b60098021018534469b081f906b9341e3409648971b1ecc3db8b8c96bf2d841b38b5e9a03218c1b3898899ff1f146b14a4f94fa0d945274cfb8ba2193267bc23b19e303940834ce38b4a16ac3394ce18fa20f2a5c5c3e117153366264854299ab04840a74cc98ba6107a663c64125d1330e2f9840a997b11cc2a385450802131429244a7894e151a65dc56f2a512e2e1f18b8b196f03942394cb58f9e1f446af4caf88fa3082645c7d12b71129e2a284a70acd2e6e5cd8367175132266968d10988b1f44b2d4c11845208741118b609803357c1118ba897ff07e4b414bef8b2a2fba5fcc1f92e152fce5d38217182d2fc66a3848508fa35125f7c5970ce52e4e22192729717168cbc54b878c5a10da5c1c7bf0f7a2e0604d8099042523b60cb9360837323b40dc87ab2de65c52476c2d905de06e429088ec96b3406480148ed83722d643d588ed03b92d7631782ae96b306e428d87ab11da01a4b08937d05b208cc04386692e8a1ecc3df87bd0f6e5bdc335810901c62d64996830710de0b6c23d8cca96b31a5ca818a27883e144c20548ed870659da052c0a50425128e16d8cce828b4c140a28028842b0c7c1cf41c5838a03220dcc2d9042a06e469796f4837306e425182d9042a2e143d5967716b219b432c83a1075e0ddc28b82db170e2e4c5c48b8319122e02251c2d9042a2d640dc8a270f560b645c2967709460d845c283ad075e0ddc16d8b9316ba2e245c0821d2615128e3d582d9170a59dc1b083a1075e0ddc18c82d900d20b6c4c1898527ae128c4764b5985b62e42476c56b05b201a432c87cf05b6260c4c28b9317162e0c5c093d70dfa0eec3a3976511d9085616c82db04292c9e3169368963f19a432a4b1d94f211ec5354b1987520ab2589c04716230324587c01f029d24a6608847b182d14b60fb94fe86270db46b4421592520b641898d03042a2ff458783b10a5a51d48b4452d876214b2587c313125208545fe8d0305b234141d6864719aa0884151887b10ea2384481973319d62b9428b916895cb1f14a0d421592520c4c68182d900d208546828ae52f0e0ebc66a92f7263245a2572c313125208546828d0319d61dc41d78cd48ee31f441b99398842b24a41898d0305b20854645851719d5085649483131a06085467e852da5ee3352189c52d075e0c4a370c47b0afd0c4e3b8852d0dc21dc468382d900d2191c05d8ae50626145c67f4313842e1f241899497198d2b963b88d0705b201a40dc852d0c8e19a432a87ab2cee33b409b83a106560ca487392c318891dc629683af037214b465787ab2cee0cb433482d900d22b9428b86550d2e17f41b083ad065230045fa86cb0ee12b962968caf0a2e06dc0dc852d195e19a403486550d2e1eacb3b832d0472552c16c832b06522b9482e96372ee2032401093d695cb085c2fe836105b21ecc3db83a106520c64572905d0d82142c0ce80ab091e06fc41088c7121e56143928cf70d963392572ccc92e1e3302296c66d03720b642968ae519c2335c58c8cff2b462c4c587854b19da2ffc67d81370176060440e88cd29622c4258ccb1907662ffa58cc66d19c211ec3eb82210176161446d936d2bfa2c461d48cc695cb14b40dc8ae516222c741b982210fa20f2c43d8871076619b45f98bfb2b46152c5fc94b116312c7697b8b1096330ea45f74b1195ca526a587c5592b452b9616c821715ca1f441b983cb10f6209497b8b0f16222c4e2aa95a2962302ecafe83a919852c3e3e88373042e0f2c43d8825161e568c2a58ed9026e339c05d9456961f0dcc3e8939919d12b9610b866d05b2332c05d8ae519a6568c2aa854b199a334409b819f0376207446694b1286d2b9605d866d1996085c23d971911b64db41d4968b197914b616c852d2add0c4e5188a2f27ae19b4670847b2ac259b467d8137062633b425286e32c4914c60fc950c8a5b327433480690caa14b433681b905b21eac3e2853115ca08841b982a310ee21d44878903161e145c3d98bfb144a28a432393d716ee54e467c4b0f85b21a5c2fe87250d9643e2572cccb19a62fc411d95a30c8e53ccaa5843319a2108c8fc82b503ae42f2298c52d05b214c497b82230cda0b6403487b3142628546658bf127ae11ec3238b772ac23342298d2f72d86191c8a5452d85b214c42968c9d0a2e322c87c452d842e0b640348cd3144a340451487d105464f5c43b887b118e21c44998ce90c8e02eca4b93471986) (ReplayFast.packedGroup 6 0x419c21e90648ce7438433990e8a1c312e425f90e08daf170c01e84bf27f61b5a699d5171a664932a9bd56724fe020c20e95612a6d56e6849827920e1559e93f807f24dd55862ea80ca9de73bcc36a5559a12249042259226aaa30b8c17e8ceaaa97457c92182792361337e1718cdeaa6f0774a98c78b2366493c13c9160896b1e2c19584b509d154b6a96838a979f0dc45e751fda7b647f2a96c7b72a530c641af53f1ad96342400f93a927e1548e11d938aa96f04dca06c423092244827c8c7d31f225afa9c3d387071517d62fa826a9a1b05fc0aa81571a194e169c28d0099a7334c17182fd19f933d61c587b7292652dc292940d19e95436379831d29254abe957950caa2b13347de535fa6be34029ccc7d5273152de1c5949b8bce1492a49c38b2e121492a22c4c7282d501680e921b050a46aa9edd3db0576524a9edd067057a45329c3c31d06bd3f567ee82831fa9475e97c82bb25f5412eabe8ff3a04e0a448b24fd79fe63f5a820d1d72082412a7f9c2bd058a3fca879cbf12cf6368c5e68c391b26055c22690f2a70b5114a4d535fa88a4d7a93fc5f30209470614682772381450e2e997868be717cc93f8bf90a5a19b40dc86130a321a5ca818511083e450c6615367a60a4f62957d7352e7e5ab293fc5f3075e07727cccf990b8e00fca5b52698b8650128d0c1150b8612e4689510f8b864682819c73f083d400688591170972443a2f9d0010be61a5c20b9032a3330dc4aec5195851a401a819d0330be640048ca937d0cda19a49b4914124fe4d9c8228cbd04ee46da8a0d385203d40ce5fc852d228649ba800c5f30cd61edca0a83af0a5a2fe48a1903324de0f7ca8190010a32146c8a0503397f20ebc347866d0cd61edcb83841f07c240048198cc30a2245028a1c7bf0f7a5884aaa51418716247ca785033a7fe038c513500186be093c18893f29fe3045425d8d12970718445c190011fe20a0c7fb4b8397060a3c13a90109707466481946118c220a64140828d22851846308913b050a45d2308c29104ee46f22f9d2690c221ecc3d585f30096505c37991408be717cc3c48b82a08b40e421e84492089474e2dd85c10b8e4aba69fc43d23a52e0e2f986e724d21edc60783af06460ce49ed45f3a4d21ecc3d583b30f1a17cc26d8b1304662e0a2f9c5f30a3e1ecc3d5926907661e3428c855f0a221c5c308937d2aaa49bc1d483b701d61edca86873f1a7e12c42968bf929e2151c1ae809f062e032434f802b270e407c8148fe9274d4e1e81f9385051a436ca8b9522a4ff4594221915c8be718442f5937d0766555493783af0f6e17cc93f8bf92a5117ce20f85f32cfe289a93fc3190f6e0e2c5fc835ea4df17d413652698c225e1a8ccc2792011413601993a6a07f4e1c2e285c7245940ee81d84bf097649fa81dd26f097a49a27f5c05f0486025c9fe4fe9a0763fa47f584b91fdd40ee81d84bf0976413281dd03f097a40ea339c4bb2331184630883b32c6a165c2ca840d196e19ca378d16522ba10fc8af46118f6e1eac37886110b9e54541948741063e0cd41d793daaa4700cc1f68889100205d4a9153db97f24f6c1ad891f183348545f7d21d08924842308d52d2a2a404c30887ab0f661bc43c683b30b2e14b45fc968103f608ec1198bef196e027c21c854f183154b6a8a8411202554a6a78835d123d548e03e80071a25335602384d119a95436a1290252a1a3fd2a12d523284a44e2a91c29104ee46d2a90d025051e3fd2a8bd24d097a12fc91255158b92174ca0a85952e0e1e2ca8a43b780220edaa8ad24f2a1a3fd41429138aa1b0a4413c9006a2ff1a9436a50dfa2fe437c25e9186a9ff409c7fa82bb202953c68d5901d04ee4562a73d0071fea09d480e51bba48a0aec8f3514189ae1e32669cd5f05ce334a807d1bb2282403c7fe514185020a348a051bba37645c413b902ea9cb0e2c18c9708a9b719bc9ac8cb69fbf3f7ca78500f84ea403aa29c7cd2acd2e0e0c88183028e2e0a7efcfdf050a0a448a04fdfa32209dc8ea4fd79fae0aec7e94e739fbe39cc8014b198c5e2c62a1ec03d097e4e9a02cc05b00b246ba989c6bf19e934fe3c4833a9a7b16fc9c44d31843a098a695d16323d20aec92a4cbd887e11249104bf3a3c60aec8ad4b6796ce2fca631d5cb16e1306633787b30f6e14942af8401183232f2607c7b30f56539a5ccc7d3262521069e28b991082086ca3294e51a792fee0ce8e6c90832fec61c8c0f10822f9247fc7d50c8a23fa600d5cb2cba2df25afcb5f28a5098e3e98d2a82ef0ea41d98bf31a62098c0bb87cd2836236446f88cd11f234ac53f8c6318ee12143a7930918021a22698cd5b1a62305c6698c79033e1d3c05d829d2a2d34f6afe81bf033e34f2600c44712112e666d78d3f194633f45cc95152aa12fce6088bf282ef357c6008cb502ed50363df87bd02da50342f348418c8a21025afc37316bd35760098021019134ae242864528792e6667e8d3f1afa328c14e94da84c735846b28c7d1aba306c2428262949f578c69583731731218e4318a4ea25b44b488dc4b9223553a60cf960e9a031f541e748639a020dcc43143458dfe0d129afc7d50d114406914843d247134ce9af910091fb23f43434c19920e14020bbcc7b183205dc69954bd8fa650f24c3c37306ce261a47fc68911fe21f41e6549b8faa)) (q (ReplayFast.packedGroup 6 0x13449dc426589a2099202ac5710ade015403283fb1efd3ede25c8fb89ee33dc425c8449089610f47db4f718b66112c224843d1ee23edc7dcc3ed285e3e0a7dbc5971f2e172471e8fbb1f1e241c7d84f979f8239047c989071f653e0e2b6856f0d4a125a7b8c03f1ee217242e78ebe9ee300fc75d85d508923f1a762c04126b211ac04f85392666084a742c6a51b9216742cd856d0ade127c24b810d022a12dc72e804703a600a4061814f02be062cb0e4e45813e00a2706c67f1e01013e0278e850ada15bc7068f71007a112c224843d1c8a3f147e78f970c524da404f89071f6e045425d8499117222141f685b90b8e3f2c76280492c8603147dc80c89c1b105c20c8e0d1f96013c74295e31f6e3e0c44888b92ace12dc7de82911d89578eaf185970ba63f3c226843f1c8a3f144838f96abc7578c722804b2889578e22684411f9e3e5c7e28629099a58c40079416abb318a4b1855cb8132027c98740db8ae215bc06d55678ada15bc08a84989f0715bc20c840d1c1a57047c14b9f80b60fea027cb9f009e3e5a5cfcb9f1ee210fcab3404fab96013c72255cb973e3dc422695679f9e57b47e2404f813e013c0e98fc4aa97137c9c1404f973e3dc402780c8aa870744a264b9f889610f47228fc5173e3e5aa7ac6ad061113ceb6094f509e554c62a5951eaa5b0f1438487c0aa1b087c03d95f8a6031c1c3a050878fce19b42c581fb08ed01a60349300a0df41bc15f82b3210d0a8600882a08c67004c01080c4873b0e7431946bb8d761adc3e054ef8e161f0435d85008ffb1ff41cb54938d621abc3e05481843202d40df547980f6146c5e15435844a0bd41e6470581be50d2381c7050e0616c29edc36f27b55186112946101f1515e1808d00a87719b49fec7e70d354f6e03d82fb2abe50ec9a6539982ae1bf43e883cf10ee205c463890f1332561425e8722a70f1f94b3b5323a876340207dc2f101f51c7e3e6848b2646237446f890f11f21c7c9b1c79d0d154c8e113848b0b094bee1b9934ca5f3008421c52958cda1f6c1169480a4ff097c1a44cf78fd219b407293010d3256c49874ce399c633dc1478283227146f61398287237948ce11283cc90a315c41df866510a20b5a8fec161033147ae9918138a3a70894a3c80f4a3270c0417a8c90a30b489c92984bf22053b862ca8ee099c7486c6719158a25318c4219511b882211da880c7b30f4e1a52879d475090a2d42870c7b30f4e1a620a1d3bb1c7d04f60a180030279431e2e4859f0c4e1cbc30a50bd83ca1192857c2e72309429e17695429633417458c4cd583a6335269ec6391a7933fe3e78cfe996b1f3465a50a38eaa5aea83cc36d2d9931be3868c6e96ef1d645bb4f438eaa5cb2779c71320f117ee2fd806c9d0712dca77445d8ae21172212c5e1084934363e28e82901312244044b9997325b0267bd1b504ea458a67ac7870675338e13c91aa97170dbc1b88bbc92534d8c420ccf50892113421f90a6896b12d44208449089a4262420d09d089e499a25ad27b24da112c851405fa4fe017c4948087075e1edcab38841096a247c1918358896b49fc25a841900be24a45c54c0f887e49925c5c1b918312106ab3927f096a107420c805f1252020c04383af0ec61edc1d981b91832247c1ac835d064214c45c5944d10812e2e92392430e3a572a420d101197a496438e8840896b1e2c93f90e10d1e017c49481b9008612d2494c41d28ad12d690c924f051e4582021c0432ac1017e25a805f24fe1e4620e8696896b49fc043805f249a0ebc3db84b50dce1e14ad1950c896b49fc20c80832ac2017c3478087249a0ebc336836100e21e2c1d9832b2b462d9c25a85190a220deca9882d921f22e14437967b094634340ab8813102e230c46e857f283624a43c8813709e2446c89744b580be1e2cad18319076649fc20c80832ac2021c92683af0ec61ecc3db81b929260e2ca72903f096e0cf41af820102ca14c4a2684b50d3e494c9138ef324152c6697c91d725f60ae484a46f1a7b647f486382b92325017e93f841924fe107402f434d9e86315a02fc6f100be19bc870927f249a021c60787b7082632dc1d786e72a1a0d342a593588de3017c87083af03ba0ecc58c927f249a020c043832b06520d843b18413196e513467b85312a5a1c5c89488412b9619e48eb967d18f50d361d78531270d05de5568ab709222a8202fc3af21c2303c0bb854b0a2e142c46584ad1632338c5c5927f00fe020c11d926f0a3e06e4209841d0832021c1958329071654b49838209069a041c045809f0de209048e9805f197a53da02fd10724aa483c91591eb246646dc91d924b007a044c1eb85e100be188c35693fc99eb33d4220844b252933d6857843d217905de1d9927f083a1064043832b06c21d8c0bb87170dce0e14288851919ea077489495cb0cf243ca894d25724521b5c8824cf5a1c205dc373927f0a320e1438b841906560d843b18cf5010e2fc4b3d939905de210267ad2e1253e1b5c8944841a20e48ac36b925882ef49fc2098087075e232c93f924d0372438460786592a5a0ea40fc82090a6233d4055854f108205da9cccb7919462f9463c9399191d4fde9fb954aab97491c91186d721fd54de8af8f992445545e2e48650a7f705fca1d83c8a49b018c93750e98f661edc28082010a8543861d79536a0cb) (q (ReplayFast.packedGroup 6 0x3db4027850b0ada15ac6c7855f089612fc72081d31cfd026604c850b0ada15ac3228c9e813302642858449089a105c71385052be50266015850b0c5a18a42b6856b1b5e1a4c3ed855d09ae11247b4402b809e15a42fe802b0cf2112423a85b30c0a372421f844d1eae389c04f88991ebe123404c84fb039a18c431687c10b0e10042b885690ad635f428285110ea635b459e86cb1b01073627e8dc90ad24da49ac846b0a72084c0e680c681333d5c04f88991ebe18e42b7856b115e4da49ac84690132152434b8da2813315bc2b580991b0e368c75f86930d961f6c6d340998ade16242c3854d01321a4c72e84bd1b1122be2b8856f0ad6167c31688ad085e102c6ba854d123122b62b6856f0ad6366c7158d9c913313d426285332c62169c256448d889219e40eb80eb0ae215ac44c88b5115a123244ccf83097a3974023944c8c0b103423a45b388ea103401584491ec511d6015844908ea3d8c015847500aa16cc268c44d09a2505a2d9c4750056015402784b7089a16cc268c04b1c7111d6015844900aa13447a884d7089a11d2268c02b0cf210fc02784490b6e01542b8856b07b2178406d8891111e1fc43f988b9115e23c42468605089a03ac268889909ae11d244ccf5f1eae389c04f8dfe89a316dc26284751eae389c299890726263ee430b8f270d8e091c4744475ab6a4bbc7de84d0823715b42b7856b02363612015c02b113211d2455c6290b61226602a804f113212dc7de93832b6a376c25e8899096e0154a0b800f2b6a540c7de88aa9bb7376c1488e4a9133015402785b3001e012c0228051081a22647c188ab9156370614582911bd522ae70b8eb11d6e1104aec8ea6913322d43f980db1d760a4475045b3a82e103426b84c71ef63ebc06d8e4f1f0513466e08e1688eb3f0401581f389ae3ef4706402b88ea112c23a802b009e16dc0f984b91f6e3e0c01988b51c121fcc06d84131efd07ce0f9843d1f2507ce2108fb31f823e5c29985a709a23f2c73f402b809e0154225843d1bc200ac7c595e703e615c42b5878b2ce2194c0758675091907ce2db88ab115a1fc4459888301b607cc7c183ed007a16ca0f9c4bf097216ca015c5b70ad20f8c3148d1526d2194432a8899002600ac02480471f6e024c4588e59120e07ca72cc56f0ad63ebc737854b0a9e12fc6c34de19c5a396471c4899a89a027c9b49295018916ce2d386291f0e3dd49d58e6288eb01547b684751c4e11047ab8e591ec511d62fe805508ea16cc32886550fb622649c885710ada15ac9b48f431af5226633a85710ad6031c075848d1156222caa78eef085a3d5ca268041009237cc1488e9c885b15c42b680970c4610b22d9c5710ada15ac30b86290c563d5c7778097085a22643f988ad01b63d446f080c701d616ca6f0ce851e863782742c5710ada15bc2b58d9b080235ea6f0c5710ad6194c33a848d01d659c47b1447580aa013c2b8856d0ade36f430b859f0c4e1894314862b1eae3bbc04b842d11321fcc06d8f5108ea51d482985171f72142c28f8da10d96367a23ac0c72aaa11d46e5c50b081536f62b8856d0ade194432a9475018e568c285854b1ae6345433684749163194432a866d0fb61d543e0870b1b79015602a85db11623a146e58de105223a3a6f0c0551bc222c275fc5710ade15ac6ba961b0cda1f843494de18bb63a146e584191bd5372e33c85710ad610641458de101e6372c2464ebb881a37da742c5d30bb6383675f8419052238226ebc6811e41372e45587f101b610347504dc18522375a458c0550b9a22c471e85cd0ba611347e348b180aa173445881d71f7522c602a804b0bb6173475d85d31f8e165c02785710ada15bc2b58f1d0cfe0b046e080c301d6123445588b1116620ec4718e7b087e3eec7c784e3120e4da47d896f70d4a127c086814e9b83027c21f8f8e80ab165c02785710ad601546e58dc11eda113421f8e271eae027c483936926b23d7c29c8e85116a22b47628e0d091937062e48dc11ed13c060798f008b6716cc2464dff83ae3e0c06184bd1bfd3b1607596709c57161c3494dff808e39726e5c0551ec537062ea8e9d05163c02401c0472a8516ce3408f0080ab3dc402a85b30bbb11247e045b38baa07ce75b828b1e2d046e28b8d9a80cb15c42b7856b0a2e35d202ac44b03e63dc4027859d0b36165c2d985690bba200c25c8fb71f0600ac019803d116a1fcc06d8449087a01942ea8e7f1efe37547048f9303a6015408d40658b3a166c2cb85691b8237847258ea11d4e01940e9811b813e4da4014811b1d89200e0f985dd0b2e200c2ea8eb1120e10f475348038b2e112421e8f968bbb385c2ea84491c8107ce7b885fd009e09442ee844b03e502660238569018657a404f80990136053c6e5943883e710f42d9803f1f6e165c3c586530cea37fc71580c7036e074c999803f0ae207840f781f30ad612fc1f6888911060a2c40888ad1f9e0a3c148848d100603d2715c5b3007e3edc2cc85971c6638b4b188533003e13142594dff8cea16cc01f8fb70b3215c42b580eb091a22ac45687f11106036c1f684bf1c56075c2cb829105163c24483944f1bfd4ee648393592606031a999ce63120e39ba715ce331c224eac7154fcf897e04f27e5c4bf098a3ee27e2c533087a3e3a7b8cf71009d3ee62b6856f0ad636142858d8e89a3) (ReplayFast.packedGroup 6 0x13c00380010ade1d4c206870a8ea711c465b866d167e12246c4470b8056013c20886051f8a3da2367c54b1696428a305c4b9089610f425f8f8b1c5a398c66a8f868bd711c498784f50812080c1fc8546891b2e3423843f98eb21d742d840658cda4c3a000c0650a160002090c6411f810006000802b1f76105c000806507c601540278f630892112c7e08e390c5234549b483f90a0a04821fccd150c5200046e8806500aa15a47d784f70a764cb432841219ba215a42b584b9153222c2032c00107c600ac02a804f0ada15bc2b5860b00ca366c554842f086217ac6c383f90d9e105c2468e751ec63ebc224844b02423f0471c8047005236d432846cf80563eea2f5c60b0ada15ac2b780651b3610bc554800107c600ac02a851b0a322f0c6d2858d03ee07ec9ab96190b6216ce20184768b1b0dd42b7856b0b6601c4a4a807b16910196290851f0a2e0004a8f860b00560154027856d0ade01943f387dd0bd60fe42c68d9f1b5236b421786410c9a3f022c6c56f0d962f242c68d588bd71e7c0f0856f1b1635242f58bb680cb148428f85170002547c015879f03c21e542b7944300ca362c6a48bb7167e0dcc39385b3122e03cc74940658002162c11894430a42147c305802b00aa013c2b783f90d9e01945a646cf8b1608c4a21856d0ade1b2c3678bc115ba2f245b2842f016e1d543c68dbd1c711b3e1ba81cc87f30fe420b8fba8c170004015879f0ae207842b7856b1aea547c6a185e51aee14845d885eb86e6322a2f2c56f0ad615c428f8d748b1b0dcc0e6448d8972105c7b143f9897e3d8a0e6c79f03c207bc3ca8ed682f31e7c0f0879506e60bac3938ec31a0102660728476800302640158055009e15bc2b581cd0a661814246800700025904309858d07f2152428d8b491b4a2f0ca3c817887f315bc2b58d87167e362c29083f9176d1636299848d0c2618140039641085e15bc2b5858d19e62d246d286cb05ca369c9818c2f277202dc70f458d8ade14842a5854d0bca01943658bc907f301ec0bcc3750b6501960f481e103de15bc6198bc7026e02dc0dd807b02f1001e2b8856f0ad635d4032851f0a9635ac6bb86cb1af10006027805500560734299848d082e00047af844926a63eca000c04f005607342998605085e0154246841d082e14dc04c83e30ada15a42b786a507f2000444a8891100222e47c1849f096e12e40018007023237246f98f271e0201f40b8858d0c1658bc2c385248b1b093c20e8df30b6218542c6873f1da60a0479f458d862209aa1fccf510bd637da000c5710ade0fe41fd858d0002016c7db8df2891b18142b8856f1efa3ec424684191ed2170c25c8fb71f060004367448d9f6218147be85710ade107c703848d00b63e0c367ce4f07f5181620684130822381c7b48fb10bd700cc210c5c31f6d073604c802b009e15c42b685690ade15ac6b98d9b0236145c2c4851f0a42367c5e086cb1b4251d46168137039a36742448b4701ca017c23b84130822548c6e98e7b023a5d820e6c0990ade15b42b88d73084200ac02a86750cda07342068411115a3da468a844b1bc107362b7856d0ae235cc336856b1b36161c9e380a3039a10e22f2cb4f0d962d320e6c6290d31026604c81cd086610e4051856d0ad614142858401278e157c2ae84771b5e122402f90f28b671e7c0f081ef0f2a4c7a27ec7b708d2140223ac36107e70db49988d26839b142c28283f30862013c0e6853308ea12fc25c8e6f09fa112c71944fd83a6011c2b380c301ca100402f847688eb0fcc02a802b013207341f185690ad62a64224844b09fa11d44588fc689fb36ec2f28dd488eb01541f180990ad62a640e6844907e614cc2b4847511623eca23ac3e301320734027844b089214dc23a8e4109fa14e60eb856689fb3e0c45989010b861d8c8bf4475809e3e0c45989010d4a01542b58a9908ea170c2b4932d0c9a1d8c3bf86cf2c5e1c5c9f043f3809e01540158099039a14dc29983e30ae215a42b5843726d20084224844b1c8238f46dd8e3308ea12e4996864d0a9e152c6b641cd8a160732152c013004a053a133c00f161d07360e684b70a66099c1528267009e01540158533039a123404c83e307e51236a0e84171f6212f473d43f3880214440158055009e15c42b6856f1ed23d7c7a8841d0d4a37cc02d83fb112222e424f81191e4e093c23a8501041217ac23b42a581320f8c01580550ae215ac21b9369151235f4007848907e62ce47b4841d082211d45ff850084cf073425b8537013200ac02a804f0a26144424684b70a7214dc29983e30f2a15bc2b584010bce4f1c10485010e161c3c9e085b1002608fc1278ac1129226745128a4907e60e7c36686c7173a3bbc7a88a6104ce4cfc1528892891b00ac02a8437001e0fcc7b48dc907c615c42b4856b26d22a24713847509190736299850b0a0a0732246c44d265a3db223ac5ed0e1616c20e6c5110ae215ac6b6802b0f2a365428984011772179c68c8ce904be2e7204cc6310c5218b404c8533085e073428585710ad614146b641cd839a113428585110056013c2b8856903d207840f787950ad635fc3658d81260630842898bb3026e53b44108817121e05ecb4483731a2e35141e287130fbe1f020e6c02b009e3f1c7d984171eda170c7db8033083a382204cc629013214140158fc7082e)))) (q (q (ReplayFast.packedGroup 6 0x15bc2cb85d70ba2172c9ce840f29e636846ce86410eba3db49ac846e881f00042e885cb273a001c2b7840f186a30c43208dd71f8d103e09085210242267420780010ba2172c9ce85d7000e12dc2b4856f12e236ac5e4875d12321e3409b84310a6613fc30289cb0b120394bb74971800217442eb86c30f3607a40f087950eba14cc47888278f3607a40f087950ade2f143208971104d26760008121000e1b0c3cd856d03d207843ca856f1b4214844788bc0881f2af4000412189aa1c5c0038001133a103c0904abd8bae17442ee4ab38d621accb134121896e15a46e881210cda524c457c8950de904862b7856b1b4e368c71b8120881f267426a8717096e00042078ed10b4e174432a440f800e15bc2b5899d1b4e2aa4555856d1b36135438b84b7000215a420785d70b964e746d185670da61d7448c84890c8210c42998b490c0a0394559440f800212dc4ce84d50e2e1bd435986b10ada15ac2b780071b3615a42b386d30da222bca0c9417008a013c5a484891b4619b43499493081e083c23b48af8ada15ac2b780071b36000435986b10da210c4357899d1b4e2aa455584d50e2e12dc2b48919115e19b42368da3091219045a48605156708b49868524933b12dc4ce49cb800239fc22684491c22370c72e499d80021e243c385dd0bae22ae2688fc089ab13542b580070ade22ac5e185232c3525c67d984bb1ed922ae00384d52c3600042b7856b115630bc361879b03c21e5437383ad1b4e35543b6892710fa0dbc48d48ab8ade15ac361879b03d207843ca86e711e2369a26ac007000214842b6856f0a3e367c5e394f3186604dc455854b0b1639d40fb84d50e7122ae2b78c33178e1b0c3cd81e903c21e544788dac82171d542a587c103fa162a003c0070216142c2b6856b0a2236c2085c56b0ada042c003850b080203945a88513096e0004361879f0ada07840f787950ad62f2c4b88d2706da4c5cb9380f3026e31cc4558c3692e31b0c2f3931326620d8403d931692931b0c2eb85cb083e144c0388bcb06ea4c5a44ac5d10b961a4a003c50b000d13fe3028f6d018611be2258e40800f042c237847509ee001a152c3cf1d861c82003c46f021611d427f8471085e0f8c38787070e261ec410785690002524c0728203096e15ac2a18ed10a26225437a85b1260625c44ce89cb054a34b4003489580021b0c3cf81e103de1e542b585d70b961a4c20f954700e222542448b2512922b7a44acd2912922f3227fc7b109fe015223ac20f041215a43e084010a0214ec238446f8f6e042c104846f0a02000435983e508da0394285866d0ad61d7444a410b8216142c23a84090ad6100423993c708ee2acc55e848900be25c2559c3e300022acc27e86b30a6658643d18add8bae1772559c7550002080427c87890a8507ce0f98fc68217142c23a84b7000215ac288840108e64f1c23b8e3714c22accadf85d728321bd435990e909fa159c5ff83ad1636042c7904ab388620f8c2b585dd0a6613f40b3810b0c0929862ce85af0de9292621883e302ce00a425584fc92930db498b48ad8ad222b448ccdc908923752302cfb31eda12ec2258e7f008e3902252d30f094a1d7433697a50c0923c6a87868c915f15a4456c7c10a6e17762ee8f6288eb519c45784b700021b0c3cf856d03c207bc3ca856b07c6142c2898511080222b45598db1179611dc98996190bae172c20f807108ea4c5a458c5cb0de91026338840908ed22be00086c30f3e15b40f081ef0f2a15ac35988ad8a16144c2888401179636c49e384770bce36bc693836d2e4e1c8c09b8917186e21f40dc8d0111570eb46ad47a387c61744455478d889219e47b4475d800217442eb84a50c0b3e4c21e8f6c82f31e8c0f0837102f1129621f84491ead11ae309869a835f06bc014417985fa4e1202ac20308d6151a027c22d271500ae97c85b0800f04dc05b8e10800300ac02785710ada15bc2b58001000e129402a8d9b1af633e430284f508e219b46d785130a222f2c6d886cb02f236cc1d78d5a8c0b000400385710ada15ac02a8d7b0ade366c74284a988e211cc3db81cd8412140202ac0010056013c0e680550c0a11c423987b30406151a02ac1cd00021e342388001039a1e3465b83e5000e01542b5866d0eba12a444ad619157a12244b8475d8ade15ac3ae8da28f1b00ac208840d1ed23f147dd475d8ade15ac65b848916911d663aa85468ea711c423987b32a151c2e29f85410f6654620e6c4a5000e013c2b8856f0ad635d40e68d810d9614446bf46cf836a52a20e6c00700560004252856b0ae23d0c610856f1aea144c2b7856b0ae235d45d981370a2235fc0e6858d86e60ebc6a244a5800e000402a84a50ae215b42b585051ada2a646c78a9b080217ac5c684a92c31129600380010056015402785710ada15bc2b58aab1b3635d45548d870b1a1eccb0c84a50c0a151c10184728b1b15bc2b580071b0e14646d2851b178615c46ba800100564c3c0fd858c800f147c285802b009e15b42b78521000e367c08d8bc10d963684a3a8c2d026e07341b983af1aa5182e3ee86ce800f145c00080070c163e2c21e8f628c17000401580550eb1001e29085170a1600040158055009e001c2a5870b0c161d4c3acd2ef082e38f42208f8e8ea7000401580551ed23d5c208843f08e23db433697a48e17) (q (ReplayFast.packedGroup 6 0x1db4493887d19c20dcc1b38bc318de3482201c587000d0ba60728167000e00043be86c30f3607843ca856f0ad6369c5a48cf30912368c3f48d5505d21db4a6083cc80ab11c402a930e839b02dc7364167800e000435981218f561ea408dc401004b073423b40078002046c20786b3000e100425440078002048401280070ada15ac2018001024213642188001081e1acc2d785ad0242046c01280070ad611a43df866d08da13f46c981f902d6059c2448b410106040c9bb85f30acd11a635a85690ad6524c1e280351b8a1e3468c440f8242046c0128007000215ac207846909b22a6423796190bd610bc2d8870f08ea1022237c56b004a001c000812109b22a64207811b0bae17442e5939d1b261d742448b4101ca100420f847700fe020c524446987ca0f8c1f0848c881f04840128007000215b42b5840389b2363a090c56d004a15ac090811b000e14146c741218236048438584f50ea5048608d8121040611b423a87b109ee150a090c11b02421ecc2008476824315a4000811b0806102421783e3081e048456e85b082430094003856b0241103e2b480010236100c2048025000e15ac3d1812182422a62201c6b30a86080410284fd2925048608d85690942150c100820509fa1f0427d84768237009400380010ada15bc2b58d9b15562aa46c3811b0242369c36f87550dde5864a8d842f0b6216cc2b5856f004a001c6c380010242369c2b68d9b02361d541018cd8824300942b7856b0242368c3b1811b000e361c2b68d9b000212245a480e508061c2c26984a4880700942b5856f023604842078da30c82100c3b18aa9155615b46cd80010ad210bc2348cfb0bba37542eb94930b61103e2b5856f1b4612245a486410ec615b46cd8001196e10bc67d8fc0880715ac2b7867109122d24201809882431d8c08d8007004a15ac2b78d8715522aac2b68d9b000219b444a8121185e2ddc0d581f30b3e000433688950caa18249ce41f387f216c421785448243046c012812102f306dc3b1856f0ad6325c1da8cf70176031c71c41218ad615bc00080250ada366c0038d870ec619b4371889502362aa4555959528d2134c21785b11f12177208dc001004a001c2b5856f1b0e15b46cd854f0aa2046c3718c2f1b4e138455486c30f3607a40f087950eda249441295a5037e2d24225844d088259049c88f6d1eae17bc3d1411b804a15bc2b580071b0e15b46cd854f1b4e00042708aa915561b0c3cd87951b46190424487691692248c072890f094a10bc08d961b0db61ba438196192ba622b208dc79f0f2a15bc2b586030e4205e41b096771aa90096000802509b2142c012800700021b0c3cf879b0ada1e542b78d850a96363408d8d890c821da449185210a3e243c5db8d8b06ea1c8a08dc50b000e15bc08d8b3f2c8210449c8411b800219b444a856f000e142c2b68d8529e63094012854b0ad202dc09086b10d661abca4982051b76151c28f8dc3023622b2090c66d112a147c37a411b8002042e71a86f4804b142c003811b2886001c012856f0a2e2cfa012c58b03ee549c00381fd03f600042b4856f0912145c5498d890cda421c44a9493290e4c3a003c0010ada15bc00384d5024207cca3a8025185a152ca98858b2886305411b8aeb16ca12241b98c310cda22540854025800e135409081f3096e0004361840f0f6617dc2c5951f03ee08dc41395270a861acc9d480252c32175c2e5846e904f1e7c2b681e103de1e542b785892efe2f022fbc1f30f120002207c1f300021e2420745d98a421622207c40f000e135409081f3096e00042b4858b2a3e07dc0fd81fd046e4c3c23b949307c6100c206841108de16243aa842f0a8616c401293a88b1315b42b78d5306e62f02237c0010bb211ba207c40f03e600042ec85cb0bae11be2e89012881f07cc090800102161e24a8f410b83e6048400380010ada15a42b7840f1aa629cc538854b0c16042c217858b0d5e16c40fd85f708ed103e3cf84d50f2a0004361800702421c8c48b887d03c215bc1e7840f0b16510c0fd847708221a6c58b440f83e6048400380010ada15bc2a5878526360bf46ce41f389aa1c5c00384b7000215a42b7840f0dea1ac435781f308de1f041e083c51ab234941b3858888df15bc0f98007024215b46d094f3186a103c000866d2f4a36ac2448521169e2f24a2181370672272a0f9c001096e135438b840f0dea1abc35986b10d3e585c09080070d861e7c3cd856d0f2a15bc23794f303e6209c33697a5186219043b48fb31e72248c08c8521121e127c5b28723117a0db442c94f4904f53cc3cf85690f2a15bc3e0934507820f146068c15180e5c441b38923121e5dd20f9c001096e135438b840f0dea1abc35986b10d3e585c2b685690ade07cc3e080351b9e371408c849f117a2164184878d867e16261968dc689ff11342258f6c83e70484336840f2f4a000425b84d50e2e1bd435980070d861e6c0f481e10f2a148447880010d8615bc5e288270c82105c0f98fc088df000425b84d50e2e103c37a85a70242001c2b6856f08de505c007804b008a103421c952308e22d1c33684891b3911be0038001096e135438b840f0dea1abc35885a70ad211bc33687c1041e24646e484a51a2a112c6dd446f8ada15bc0008d9d1c6e19047b6844b087a39049ac8f92881f048400380010ada) (ReplayFast.packedGroup 6 0x2efa052cb75014a2eec16982e117110b4e5cb80a51776190c3e382392aee2ef45c4860304be198416988470d0919c61d08ba0814b2dd433887e92cee0d845cb82392aee0e845de8ba117121bfc12f80a48d2717d444b869a8ce30b6c5c442d1891623f42c140a58e8e0a7416881e503d60e5cac1834881430aac05080a485a30a743a382d11096212442e88672a7a0d2230dc2fb06e24d32302c3771de517de13a8277203917ce8ca91aa8bdf0bb4330932485f31f4c2c1848b05f117ae81d90008bcb432c8ff82b9232d178e24895848bbb05f411094fc8bb30f7c25089288baf175c8be91888baf1104225917a8b6718a421c458d84424e62204c2e3081116262d5859d0ca9154e2a99099213a10f484d45538aa6499c22092648aa7112c939442f889210ba218c43118c514262dc910e89ff0dc4b5944fd97a20dbc6b244fb8846507a273c64509c3191c6cc44d5aab632a43238db889a7167c2cb861489a3168c2cd8614894b16942ce8614894316a42cd864c891b0f140b2953b08eb1c241ad446fa7ae1a52236c36516f511a677f803508d209f46f844699dfe00d4234964304e63a6a234ceff006a09fc7b34431878e3002217c3e726aa112c868440f8442089456f440986c6097c8d542a59f420a947b58f371c7611347e142a59f1a0a947e1843f1f410a961528eb9282a3e842208e3a87e7091404687ee854b0fcc1524403890a320a1f9c3f3082e3d921f9c57907e615d4712937b1f190fce71d8fa107e6112c7b243f387e6381420d82a487e70a2478c42e9808e56da152ce3f05163c620f7c4852d8107a608a84bd03c31a9424e41b3843a54aa0bcc583269e515a090c1f926c103ce323949680ab4f5c34d4007843a516a000c5710002001c2b680550ade142c6b9400180aa145c090817900aa001c00080f3046251d4a7981ab15661e9c2a286f50b2e4da419c81d881e7048402a8007000203cc3ee87550b1607dc2a186b30366177428593f083671acc2eb94170022142c9d440f380aa001c00086c30f3615c40f481e10f2a15bc079417980aa001c28685e48243015400380010d861e6c2b881e903c21e542b785490a9a152c079c50b0a4235e460f8d6b11e22ec202ac0070ae215ac2b78d750a2215bc2b58571000e35d402a8c2101e600043cf81e103de1e546bf81b31ada048436186b50a262ecc0bc977e8367001c2b8856b0ade14146ba41af836606ba0b3c0411c8904862b7856b0ae235d4361879f03c207bc3ca85050a22144c6b686f51afe2ecc09b858d2e4d01560b385710ad6001c2b68d7b0242154c6c0855101e615bc6ba80010d861e7c3cd87950a22144c37a8d7f2c2e2ecc2d386b10d661b449b480550ed2248c487872302f30d841b693311a2d0156226805482cf001c2b8856d0ad635ec09085530aa203cc2b78d750002505c00785110dea169c35886b3086e1b42090c16701e600042f1800102ce139c2b8856b000e15b46bd8ab3035603cc5458a890ade35d40ec822d167212246be93d7024205e41fc9629115505e63048505004a1a4a090cab303562a2c544812082cf000400385710ada15ac6bd8ab3035603cc5458a890bba0486090859f0f0e1952090c3f90f461512079c75d000217442eb8597000e4da407980010ba2175c27f40f39c8201562248e26804b1f843ed86f4800f0004003873301e600940b387ab0f4e1ea4361879b03c21e542b5812109ba132426c80552b2a150cb1385dd07c610bc10082030ba21dec67d87e902f2142420485b10496093c5608a77158a0d7c4c3840282f315ac079856f185e05e46d341218002001c399816702421f6c37a85d10b961a5a090c001000e1ccc079802502ce1eac3d4856f0ad60a943be85671da21fb453086f50b36175c3ae85330862046c1c181470242361c6d18da7091219045a48605010e4d9a08dc11b0a490a9601280070002547415285dd0ba21decae942a5800e059c00085d709a21bd43bd8fc081e700940b3800700021f8c3f387dd0b0e54742178cfb0bba13742eb86f4804b001c01287eb01e60ba428585d8804b001c17480f30ada15ac2b78d9b06c21eac3d484010a0a144c0128bcb26260fca079c2e90e2e059c00387ab00021b0c3cf856d03c207bc3ca856f0ad60a946cd84010a0a144c23b8bcb01ca1c8c98b8b511292245c07986f510fa0f3c3ef8d5a854b0ba42b780070fce15b42858d9d0fd6354c15287dd0e2e059c00086c30a2e103c37a831d0ba23d32152c0010d861e7c0f087950cf219fc15242e9800e0ba42b6856f0ad6366c3f18d9e85d3142c00380010ada15ac3998db082cf001c3d587a900021b0c35a86b302ce0ba43f187eb0236103e3d4879f0ada07843ca856f1aa6367c30d856f0ada354c1b0858906ce528c68f44038eda530467042e98ad6059c2b680070f521eac00086b30ade046c6cd416785d2001c3d387ab00021acc0b395952c4e150c0fb820308ee07843ca856f0ad610342ee86390ef61004a368da7185e34eca9a8b4885d3001c3d387ab00021acc02a81670a86080c23b85990fce1f74ae9840d0bb9059e00084d9000e00043be87a70f561acc02a84310b5e16b43cd81e10f2a15bc2b581670806159c1748477081e368c244873316921fb4292822d271a021c2028383017e0512207cda70d861f843f48da51aaa))) (q (ReplayFast.packedGroup 6 0x155c1138a1510124b0c53a480984622a042ab822707c60f94367930314ae26f405b94b88c1708c45408c210c1629aa16fc3df07c60b7c76542318462191c4f245578916120c53d8549984229aa249c3e108e108c62498a7b046215246108b1c8a93152411881c114f115261188a790f921524a14449393ca08c453c84930aae285433082e11f21155e1f083e30902307a249ca150cc219d44b292f1044e122ca5e423191a6124c4de8b4b14ea1d8c1188a7b094219042ab8a7b0f8e28541ef83e107c624a465b80ab12ca4bc44044557894229ec1f18ef714d508c624989bd0462155c5378b4b14ea1d8c2d6859b07c60f946108a6b0846142c28f8a7314fa1bd424886cb2591234e24989bd169629d40ed82310aae29bc4698c2114d6108ca3788d10a42142c28f88c7132629cc2f18a7c91a7124c4de82310aae29bc5a58a750ec60f841f183e514f612843208ef714d612a465b8a7312ca124424492d68463124c4de82310ec60f841f1858b2a121eac53d84a108e2190495c8a6b25ba116496648a7947a05544c9454987c60f943a38b3e892724bc249892f0ec6234c2508c2114d6229c60689652b46152453783e507c61b3c52b8a150cca15c45bb89ea981b0f941f1892f0ec6234c2508c2114d6229c3678a570c72086405b94970f8a124a497c76311a612841f083e3161e30b2469c3e1181a24bc61688d32c8229ea616ca79043a1f2450a83e307ca29ac58e858511b2236c450936d1206537ca6e8a750d9e295c9a39450925f303453c821d0f9206dc3b1802307be00541f183e512ca030c243892f0b0a158c46d86cf26da2e3452b48d3942a0f841f190a7196e2592453ca75036e1d8c50a84232736234c45394df08fe11f44b28a7b22d2568a606c1b70ec6008c1ef801507c6303453d87e71252030cad186970d32008c00a83e307be24a406191690f660f8c1f28547083a14b2610c3e107c62c3a606ca1507c20f8c8538965181a307e65b8a6a981b285433087c707c60f942b8946b14ea1b3c52b86af123a56ac5bb8492980f0f8cac64c018a962e825e8c0c912512f3632194bc97970eb44d84bc9876227425e3c3e307ca067c0ce89f50d9e27825e2c99b0d9e26325e1c1b70ac52f061f083e502aa055c5dfca4b0bce2aaa5dec6432b4d2ee64ae85e712d52ede5db8ac30fa62b225dbc7cd0f9e2afa5dac64124892ec61f18a91157656345634baf9362179c4e34ba38f9a180ca864ba187c60f947284b97aa12030a305c96508fe182a5c6c0b728a12dde1f083e50dfe1bf451e85e714e52dd625c92bc96cb0eac4de4b4d829a13a2305c965004600541f194750c1626f40618a75016e42d25a5c54d0355124e28f8a7c82b3056424984f09693195c46f8582968f02dc7724b3f94ae1d143678a7496370bec1718958962f184c20f4b0f8cda11c20d5c1ab2a4d0b7e4b289e505be285254ac3df07c624ba520ca410bce2a52575c37f0e120d6c0fc936488df16542d0860708dd2b7e242864129790df611a87e906fa4d8256ec37506e22eb256dc37b2e1914ee3e0853b15811dd63bf87750f812b163e791f895831aec2594abd8fb63e22559c37d27a92aa60ce80bb000d2a66950912b09764b62474c8f1125122ae45596b711d12a4e89b827f22a123f6549827311f92a4e83b828b20b52a2631286270f8129de0aa836d2abd0d1e1a3965494e3069c1168213020e02f498346e5889210fc8bd46d98db21b942d84a61a2e20b0493d49cb8892272a524ca4904fe0a2c8a24a49a33e09cc8ee49cb887e4a4a4ced551199a0b9c6a649878fc201524b8c97105ca0b8c5954971999a0bec58a44a7894e158a4a4c949227a09fc8c14949851609cc8e44927924e0a2c13991d0924f463413f913e923311fc6a248fd84fe41aa478c0e501c210da476c6a7061523a6455913b04fe45d2456c697037219543ed869a91570a2c8de45bf814a2e8a24ac7a90f6e1a6a231c1572676566a22ac66d19850376072806481b3108c0cf8909017614ac3cc87490e9a114c0dd8455092a119423185bf007a036406e8c50912b0bfc9924849843a1612423c62b2c2920b6a03813c8fef1c4cb8443dd88020262046c05b0bc20f7401685b5048a023430e88e910621fcc3fb84932b8114de31885370871209e29b91288f4716f43528ec922fd1e7e29984b289c708d4476426789c6099a3cdd54910391e563f386988a5f02ec73641df88461d3c0d294b10a5e234c0ef88a708c91e36352811527f11d766448bd08ea71f3443b8879121e23e49b187268e1f0ef40aa882c8e171c2c5e6847d17651c2e23d8bb48ddf00d46ef827d1d191ba63e5819f1cd91b8e211852e8dbf1c34188835e8a5f1614a75852e81e7110c91340a5875e029456d8b7505e20eb45b180b501e6031c2b3909081e703cc28f8bbc81e7029456d83ad16c62dd405a80f317120b7ca5d46db85be034c07b467185020a1439340f38db62efc3e280a515b60eb45b18b75016a086407986708db7029456d86db09122eea36dc7df014a2b6c36d8baf2636121cb768bb88db7029423f8ada814b2dd40528b89053a19c235acee127c11ac611c95768d5f1f1c86c40a5847202949b28b75075e2efc05283ad16c62ef43e2837707422e84a678865123a569c3218bbb0d0b1fa4b3b42d3880232da052c0a5075e) (q (ReplayFast.packedGroup 6 0x26520d0c7c9043a506c46d890326da236446688a107c60f9423d884913361b3c4c694512b4e111ca6e8984800b119c3e482a307be0f94002897d029a13a42a8899b0e8a06844ca847b0afa236446694b1074e26320d0c9a30ad616b42cd85a90b460f841f18985077e14141188997129a1bf4113941b03c62362002c46705460f7c1f2800513a205342748551157206842828aae8343088c3e4941b11b222843a2815703461e743d081a1151e11ec371842321790686111856b046228c44bb80d30ff206940d041a38f92506c3a288d90ad60f841f181a3151e28c41df81e391d6196423841a38f92506c46c88cd296206861d38a66800b088c23387c9000a054e40b97ae800b088c23387c9054612dc1ea83df07c20f8c1f281a30bce0dd4228814d09d21544a0d88dd11b2243c46680050df21bec37e8943154e078c39286c902a6557c0bd802f0342202c40687f111ce221421383ed07fe4a220d0c14126560684a1641e38dfa1e5c11187c92836236c48187190ed2191c4f8400584461f24a0d88dd121e231c1f083e50bce0f7c1f1872703c600140048243048e25144a181572bf6566caaf8141101620343f888850c7a24b4211925d23860d2c93241e38f92088ca0d88dd121e1c8c36486c50e4e236446688c707aa079c3cc85df02a6557c0bd802f03c65614553942d0a52044421394330281078e01785df022a4cac40587f11166239c24d86630c7a566a0a9c3d503c6055c0a98aa7285a51bc24d84272b3d079e3e482232836237448787270e46236446688c711c215ac0f387a3085605fc0f681570d511e8e11187c9283623642b5817b2bf607b4354d697154d079eac28aa70e8a50b40f388ee885700bc36288dd118e23841ea83df07c60454995880b101a1fc4459888503c2126c49687452b3623bc02d863d1eaa10ac3f7445184461f241ef83e114d6271c0ab955f00e21096a0d88dd121e565c39341a383460db45e588628347088c3e4856b096e0f541ef83e107ca1094274941b11ba236448781a3119a29dc0bf89b1127a05440f181ed02ae054c2a88a43148e14043a2946f285a1bdc47584270d521c8c39385df09361b24acf4425825e05340bd81551361068e3e4885d03462594b4441a38f92068c35488c7044612dc1ea893d2836236c44f88ed022a00bc0a0880b101a203c3f888b3110a241424d959b2bc25b9c2f0964b0d9218f43d1842508f61142354c6a90d8a1c8a476d5fb14dd068e42e88c7044656140d1817b02aa29ba0d1c2230f9212dc1ef83e5025e00bc274941b11b225ec08881411016214c0d1891b034a29bc37f907911da1c8a0d1c3d507c60f943678551136a24e44d881a32bee55a24bdc8cd285a246c2a88a6b13621c9c4b2c2852ad1246e2828aa688cf269456682230f9e246ca0d88d912ca274c2a88abb08ce274c0d283a714d125961f183e512ca067c0ce8abb0d9e29a24b2c9a504462b343e7941b11b2119e4d28467044615ac51a83bf0ff2034c06f8964923726942338acd04460a8c1ef83e509d204bc51e88dd102e0dd40bd446787c20f940ab815508cd0a8e36182a3134a2b3411187cf12f6506c46e890f13d6246a4bdc2a3159a269436189d312f624541ba891a947b1f3c111941a92f71f3c47093ce92371f3c1f083e50e465784404c6ff08cd0a8e15184d90d860f8c1f2897b0a7e295c0dd8c1127d2236c472890310fa28f448d880906e6266a52bc6c314ad29be2828a42941b0f841f28a0d0bce2882535c3e107ca1bf437f8bae92f71d0c361897a94af0f8c1f2897b0e861d1c3a2853f142b0e8452f42a38d86136415193e913c90a8e0d587c911b62394481887d142a088c4f282a3147b202455c4a158356266c3a2876c93d70dcc4f2c3ad037526f655385e7148d264e6ab88da92f706cca95822312f925964bd8231152124be072847891a70efc51448c1956a1b3c53148a78cc228a2326cc210c99228e24392fc9093108c9cd482384ee09cc80d48098e8a1f2c3b642f585ea02d47364207840e1f02305c70906b1127e2b7856d093d00de1208037011e53522abc7c928b515265a580c2898306e407c446794a6179c55844658c72475a16fc8ab19c506ee16f81bb04630f841f18cb68377152453c856b05be08c45408a15077e0f945358b1d0cca037c2ab8a7526062e842a78759137a29bc0cd81f7043a15fc46e88d911b6230445087f926da119c232860b14e6055c277815b132628f40439311025e06ec22284c08c170f841f285e70a26229a2abc549163a29ac53c82311502285421194df17ee228c4508a57119e23645b289090f1e21222a4c2df04622a04013801507c20f8c1f28c0114ea145c290850b14de32dca3a8993029e29cc53594b713790b7e2a48a7905be08c45408023002a51d4061454985be02ac2a48a7b142a20144b242df92ca08c4540855714f2202416f85590c1520262ab8a79101215249789090901308c45408c0114ea15249788a7b142a25940698559137a122410c819f1045155e2a48a7b12ca28542ab880512ca08c454083e5101229d4981860a901325944048527142a152453d89650af608c4540855f0ff60eac52b480984622a042ad860b816e26f22abc9650aae089c50a854914f619849788a950c7252f22a4c60b0a911d661f183e50eb1182e4b2860b14f2) (ReplayFast.packedGroup 6 0x526434644c188b63084547800515460f7c1f183e508461304947446188b63084547897708fe008c00a83e307ca134423092bd0846111455c85492181134622d8c21151e25dc23f802307be00541f1928d08462ae45a589d1018602dc854446188b6001455185ad004e166c00a84b9097614842858aaf09222ae4600962d0dea053c895445b800a2a8c2d6802307be00541f183e51592116c2308acd28ea274426889770186122405b8929218242a4768855b89724322268c461159a300455c8ac9000a2a8c1f083e307ca32dc547847d08464af4260c4910a162aba230cac9000a2a8c2d6859b07be0f841f183e50ec6190437a84a108c232dc547847d25c24a7c25c92d688c316b42cd80050ec61bd455184a115921904233845b004600544bb80c309122d2c0e98e8288b72b24011801503e21f74a3a944313a2030c4bb80b70912430a0f8c0050b5a166c37a81f088570f8c1f286bc83e32b240028aa307be0f9456684a10c82036697192ab09724ba2002c0d90e4a03640f8897708562a3c2418a310a36268c10f800512ca4b0c55c442b8af610ac6108bb6885703640f889770856242c2c18461151d10ae21581bb01b207c44bb800511be195c22d8a8f090e130405b8bc8898303640f889771462034c28d89a3043e0f841f180f7037211c222dc8d91142036451881f112ee00144b28ab90906537a215c0d90e4a07c406c845b0bb22a3c4bb842b091611866108ac888b703640f8897701aa145c561848308570ee41e380d90a36268c002896515720f841f287d724b6218c2f38939155e452c4e841f181b2145c5618a3101b216b42cd85a90b465d4c21580d90a36268c11181f103761f5c6b182dd278510ae06c83e107c632dc23d8a8e83e30ebc00240d98a3614141ef83e108560364268841e81b3107403880d908562ab428b81f10b52168c2cd85ad132e088c0028965154e0f841f184852d4a4e9446f865708b6090c65b847308e225ac06684c088b71214b5288d911425634211947109b24b040f596d7258910ae28b81f10b52168c06c859b0b5a265c111800512ca2a9c4a187cf096e0f541ef83e107c610ac6108a852b1a11ec211941b0ab64ad494688d9138e107426d88cd12124b0488f874d0e9211462dc964b0bc25082215c51703e216a42d180d90b3616b44cb8223000a259455387cf0856156ca0d89c711ba067c48782230f9e0f7c1f08c21083e2a142fe847b0dc61e5c1ba87268857259455383e31842563454241f18cc6036628d800512ca0f841f1893d03e2266c4be842b1142233428b899f043a109446d936d113e114402f891b01b224bc4ca40d9926e16b42cd85a907aa168c06c975488a325f44a680b712ca266c984897c885700144b2899b033e1bcc1ef83e511b22074212899f0aaa13a409781bd043625ea212c7cf279d07c649e800512ca0f7c1f281570de610944e4821703e2204c46c842b09d204bc4f5442b92ca15542c08ab483e300144b2893d084a272410b81570ade230c0f88a23077e1fe40ce83a914bd07c6acd9585000a25942128945127a27240ab86fd0ade1d8c1ef81f10a2e2ad43e7842b2d4a2374470881708a22a1c23088ef0d5626344959599026223b2228c23108a2288a215c0cd07c20f8c22d8473150d10960028157084a25ec1b994ae884b1bf40028425102e206c43b8915131a27c43e882212e960f3a212c071084a00140ab893d0ade28044bd88750de60f7c1f283b906e6266409784e90aaa27344b9819f085620ac9b695a4940324f40118015226127c64bd8004884b00140ab86fd07be0f843e7822313e224ac4c68424925701c4aaf83af125527c611188c093d705ec4c6c37312f70ebc0dd48ed80ba088c0ab84b707aa23b49c98861026a16dc4bd96790da925ee2db8fbf111925962a78ba08fbf1f7cb3b493d800a24e62ad83df07ca1bcc5a6491b890e11ec0d1c1a312992416330898491db088c0bd88c1902e23742c04875842e087c4a8480987c20f9437e8808901703043d1d07d0e310be611382f88f430f8c1f288eb2b561d1446047258a2e2b0a38cd1e122b20ae484446f984462b92354c2e3278915461b8967a800b146c00281e70a2e27343548ab50aa206aa354c1e7000a145c4e68ac715861f144cf85ad0b3616a42d189eb0d5227941e5975110ea191c84246a984422792331c505155518f61f083e50dfa1bfc5df45d992ee034c51845298ade15b4553446787c61762215c0d314510a8e1f183e51789079e0db81e38b3616a41ef83e30caa0686bb88928800b0f7c1f183e50af60a8c2338005036e06840f186cf0ac613a409781e715724bdc21581ba83c70684233800505461f2410e941b11b64db40f1812f27ca060405d89e083c71f2410e941b11b6240c46c88a1036e15ec2cd85a907be0f8c1f284e90ac61954bb888410a522f1c4f089d903c6516cad386af12aa111c50080dd29ba27a2294c21d0f920f8c1f2947f01761d0cbc7945a88a3034c4b7442b8f920874a0d88db26da4f9450a424387c20f9451f85e7150907b61f083e51771079e3e4821d2836236c9b694e883c70874a0d88e50ad627641df80d3264e1c3c0ab97628343119c00282a30f920874a0d88db26da06dc2bd83df07c60f940d0894d171a02dc4c686cf1336158c0cf97a109d106860d081a38462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c47586651445156e36587c52f29149e36587c50a4e2a14a5888cd123a5c42293c74707be0f8c1f2849112624a9c96488cd088624743b4449383be07c40e189cd000a271436587c50e8e124c98c876d03b7076c3fe449383be26b414e89a888b7279417ac74704524c620e1c08d07c20f940e185e7156207c40028aa508b62aec994893109222b1c46888c72b0a0bd222dc08d03be274c1f083e50386179c558856f08b607c440483bb1696124c5638a910f9e198a0e1c08d03be274c0e18ac716962aec0f883bb000a2a9422d8a530a4e2a4440494b111a2231c2ad45278ada20241f083e307ca308451a8acb0bde1f3447788c905da12a455841c3811a077c4e9845b03e220240028aa507760f841f1856b0f9e1a3455d93291562149c46c88eb0cb2070c2388a9083874ca4558852703862362346c1f10f9e15ac04681df13a6116c40483bb09262a44331c47b0afa236447586651469124e04681df13a60f8c1f286d10f66124a2f7c6650cc22a446108aca8ab70bb41e545278b02088c28989a488b70f8c1f287430e9e1b4455d43cb8a162ac217ac5211349077e0db81e3011b02341f293030046005406481df011a58f43ac41df83be0f94046930312a230044e6822703e21f3ca0d88e510fa1f3c1d781bb286a26a20efc1f103be1f444bd41df875e06ec0468759033630040ef8973155225520efc5ad0b3616a42d191f905ea5d420e6c3730442515a0dec3df07c60f9494892c70976448a046c1cd011a1f74011801507c20f8ca3a81df0b16510c0fd8237018611cc0de89bf12a2108c23f92be837b547c00281bd12d22a0c05b847f218506f60dd81f10b5a166c2d485a3037a1dc44cb842b132906f60dd821b03e21f440d283e107ca179c2878863079621ec4128871037a52c409b899483db07c400283e107ca07b20efc08d28ea0f7c1f1977103bd0c06854855b2181077e3c58928839b023401183df002a0f8ca3a8bd103be2adc04694750fba07c43e689c90f160674a8f9443037625bc18081cc83bf02340f889f507be0f8ca3a89c9033a5dc449483af0f1606ecad187d105ea25ba046c1f1011a077c55a89f50f9e2aa44e4845b12de11e623c8a2288b70f84b2083b1150e06ec511847b05ba53e20efc08d03be116c4bd4479890e089c6b480b911be195c36d445ba7d2236446694b1184207c40028a832652090c1b3967a83bf0234002845b03e21f446108a8b03be1994514445b871a16b42cd80230b52168c1f181bb056228a46108a8b08460ec4ba8855f053a47da176c4912ddd07b637e86ff1481023629381f1000a0f841f2808d15422afc55b8a2d12ea4ca42b581a501a6121c1138aad1ad2179c4728a4d0e1e144c4d0408d8cc6116c5db83bb03e20014046856d0e9e07b431e8a9b1452229c4b987a511e6034c17684890cae23e44678689291a24c42238aab01ee144c10f899e83db06943a7856d176e0eec0f8800507c20f8c242857d11ca23840f688ef0cb2198423c8a1d12b203349948227141a28843878513130907b637e86ff141a1fec0f6408d877607c400283df07c20f8c1f28a97156a288c268896f0ad612142be80d305da17bc3308227100a236446f94bd26ea23ac32b8447089e0b543a580f9251202349474663976e0f7c331865f08fa077c55a8a2312de0bb41139533100a52f405588d68a4f08c422d8527176e198c32f81df156a272455489f48cc72afc55b8a2d08f62fda293c23108b6149c32f86651459149e5db81df156a2adc51183b103760bac9e244d187c20f9437e86ff1379077e268847b03bd13461dd81f10c7a318222dcbb7077607c40028a8315162a34543856b265212143a782430afa1bfc47088ef0cc228620f8c3e308b62b0c26886630a4e2b2424296bf11b2236c466890303e2299c357868c83e3149c22d800507c60f9436786ab0aba07c2355c3ab0cc51a365668f43157252c41188a8e8a4f198c268845b15860f841f183e52c822a3c23d852715721b3c9818a67159a1f240e088db1206569c33183e50a4e2ae49818acd0b5a166c2d485a30c8e5d4a293c45b15860f842689641151e11ec33180050a4e1a342ae83b103764fa446c88a129be28c2346c3e109a25904547845b180e2b0a331c4d108b62b0c00283e107c6198c2af8ab90d1a5904ac68a8e8d1b27443318ab9033e1a3422d86bd1585198e346866313a2116c56183e307ca1b3c3ac819b0d561af65db80068d57299c346845b1586274410e84d107c25904547847b29711a364e885ad0b3616a42d180bb2ea5198e22d8ac313a20874268800507c20f8c1f28acd0ace4dc40f888d911b65904466936d151e212455c86cf2a4e299c0fb820328a202ac08344d192ee16a42cd85ad0b465d4c22d8ac3090e089c2bf88df0cae02e436d8a3089830f8c1f285470da614fa230c7c927d2509ca9c445b88b630845478005154616b42cd83e307ca1184ad184c10a162abc2688b4b28ea2ae437a842309224af4964844b0bb312fc85b81d32241134622d80051546142c5578521134630845478027002a0f8c1f289d1029e04dc2688c01281a2ae2268c45b000a14844d189d1042e1184ad183e307ca15943678a67033a1342260c4c1157230045a581e28a93143c0a744d188b630845478a3101be0efc2b880051546148428589a3155e) (ReplayFast.packedGroup 6 0x1564bb841c194be108c52c4177811a0f8c1f281770d9e298c0e083e507c61b3c0469303136a08743ac819b03e21f3c2be88db26da0f941f186cf136a278405d81be838307c404683e507c605dc3678a630f9e069400285ad0b360f7c37a84c114d21d0c36581c1254105de06c8c21011a00140f1817714b22a1c16e81f10f9e069400285ad0b360f7c0ef86f515221b2c3a281c12559077e04683a914b105de211817703be0a8c12142dd874e157a121c1f1048625ba151c08d14be0e9c0f884d1034a00141ef83e10abe2724043841f253617f425c93d283bf108c1f083e503e213443e7857d11ba243c0bb800507be0a8c4b7808725a6107c2af855d0bfa0ec40ef87268547108c0f8824388f227d20bbc0d9011a30840bb899508460a8a0bbc1f101b230840f181a502ee0b7421194e304850b7600283e107ca526c52341e3956a108c545417783e203ce37f87cf0afa4e94ab688dd121e19c206cc1a5011a07c400283e307ca036453286cf156e078c5db8abf01e605dc1ef83e107c60f942548a8d08f6108c946857d27a20f841f285e7149a1bfc28989a102aa0db4a6c872281e707c40d280d9011a29941f283e30d9e03cc0f182dd000a0f7c17092a3251e4a64953855d0f0a10fc95242e183e2069406c808d14ca03cc16e80050b5a166c0f383a90de90b7636583ab1595079e1f183e5259210f496c41e381e60f941f1808d01b2299436781a503e200142d6859b07be078c0bb94750dea2b2c25086cb25ce4b6422492a683c703640f181e71519078e06c83e507c6023453286cf156e001421181e301e6069406c83e507c607c400285ad0b360f7c963928f0ab24af437a8acb0942112436592d081e703641f283e3011a29943678ab703e200144e7819f01e62afc16e8a8d0846142c0bb8aad0a56234446385212b0a268216ec0d907ca0f8c0468a650d9e001411889cf00460f7c00a83e307ca030c4ba80b703ce05dc85590b7087a43020f3c3e107c60f9425441e38a1605da079c0d907ca0f8c0468a650d9e2adc4e7819f034a07c4002802307be00542bd87cf279e157c46c88a1145a4a1c5468231018625d407980b7215a12ec45141df83760dc40f841a1888a4a82080c3df07ca0c02079c3df07c60f9496392a3088a432a06cc1a501b2068408080f30f0e0b820d0c1a101b2069404681f1000a16b42cd86f50942077c5344101834203640d2808d03e20f7c1f287891a66040416e83b10ab2079c0dd8a6303c60d9ca1142dd800a009c00a82dc820304bc0f887cd011a0014013801507ca3004981875914c626d40a7819b03ee080c24292fd015602dc4b0818f0201068606c81a105e90f561d5855e85eb0bd41f283e30d9e069400285ad0b360f7c37a85651a66074c23342f5834a00142d6859b07521bd4170c3df07ca494c92484b9244d0b762af81ed8a42053a0f3c4eb000a15640a3852481e70f7c1f1925101e648da0efc6cb0c82496206cc1a5011a07c400285ad0b360f7c1f183e501b21bf437f81e30d9e13440ef86f509422024365864125a214a495941e387c20f9452e85e71471036604680d903c60bdc17081bb074a28420f1c3a913c103660f181f1034a00142d6859b07c60f9437a84a103ce1b3c2ae81ed01b2191450440d987be0f9406c41ed8d96331a0f3c5ad0b36001437a81f10f9a069404683df07c6298c53486cb0c824b4495992e9038215743a184c083c7077c23381e305fa06ea0f1c1a5011a07c4011801507a60d840f18a69074603220f1c6411219077e04681a114220b844f041a18b3616a41ef83e3075619440d041c388fa1224541823112d106ae02f8698834b07c40d587d1000a0f941f1808d14b61b3c54b89ed034a27140e182dd1439069600281a5154a02341d58a5a8387067c29741ab800a0694552808d14b60e940dd41a5834a1d8c0f341a5800a023452d83a7138902360f880050776077c0e187c5034a27140f681e316962a5c0468641154230845418c610cca2872046c1a5000a077c04689c505ea06ac2cd85a907be195495542f58b3616a41f182f50caa4b3421e92dc85eb06ac4e241e3800a077c0e181f10f8a06940f1864713d9078e54d89c513ca569ca1393e8838310f42218993038106960f8808d038606940f1838d004e16b418b86cb0b36001437a801d004616a41ea83df0b460f841f183e5056209c40d592cf25ca4ab495d92612406476c356811907d20fac2f486231fd506ae2cd85a907be0f8c0eb8655125106960e181f10d9616b42cd8005011a1bd401383df002a0f940d282f5035647640a7852109250bd622d81a507c20f942f381c303e21f143a381df07760bd45a589c70ade156c475865907c20f8c23889bf0cca26b217ac3e107ca179c0e181f10d961f14002808d0ace0eb40dd82f52e222aac491890f06e2557222dc1a5038607c40ef8a6b1696116c31e41a5867a070c0f886cb0f8a1d1c2d6859b000a023437a83df07c6149c37e84d1034a17bc94b842304864a84610843f09424aca2f7c3e30a5251bc466891d258a11243b445298b3616a42118443087a090c32692e08a4f070c0f886cb0b5a166c002808d0dea16a41ef83e30a4e4b3c95684430caa4ba2293c3e107ca179c0e181f10b5a166c002808d0dea159429381d708cd149e29487c50e8e0eec6108527150e)) (q (ReplayFast.packedGroup 6 0x36403881a302e24fb4011802707be00541f283ad0c22053c39a85eb0202403a0bec17d03c607c20a9c00504e2036612193eb0376068c0be8223003a1f4c01181df01b2120424581c302ae054caaf4243834605f411181e3003a008c151934d02f2120443b81df2686070a0bec1a303c6007401180050a3e090c0be838506f606ec525822126460c020bec243000a147c0ef8aab0ade146454d801d114e234c0d186750046166c2d483df07c20f9416e86e70c9e2b1c3e3864324fa49c493684ed09761e84409817c85bb090c002851f0a322a6c0d1817103c60074011802707be00541f285eb2076053c1d681bb0faa1772121c0050a3e146454d81a3178205c40f1801d0046009c1ef801507ca0b7412187350bd640ec0a783ad03760884991899884870b74038824285bb0014138c07107be0f848194243a7da008cab841a3800a068c121851f133d068e0028523003a24140f182710346120415181bb075a0ebc4be89a5043a2f32138c01d05f226120f8c0232845079e2e183ec83c70bcc00e40d9803a008c00287d32d3650440a8815714860dfc06c41c3950a08c44b54101838600760f38023000a07c40f18101003a0b74526401d800a1f8400e82712f1206ea138c2e305de276200ec01d0b4609c44ae8b1b004600140dd89590712097c9db8385201104060f181f103ce008c17081df05da06ec08083ab12ba090c4b58959129a056c12f9314820304044b983ab800a0bd63f0978885db077c00283e105ea5904121851f0756292c514825f05d90eae0118229269a21dc40b885d0756290ca3b89888757008c2d6859b0b52168c180899727ce2612180c02329c10bd6002861307be0f84121872885db008c00283e107ca2a2c382884b102e2174ac58aab0a2a1c1c280899f02a208840bf42e183ce0bb452642dd83be090c28f82e083c703ac0f18243276d078e0f182dd05db0014291851f03be07c401182e1955a2afc4d0870102b6557c4098a2d10b649fa16ec00503ce0f7c1f08b17149907c6002852303e10a8e01191c683e301c40f38023000a077c28c851f03e208c40f18a8d134229345568aa1157e348c380822308f65c5c2bf813711ba273c42e83ad069206ec13e942283e307c44d0807b12e907c603881e283cf00141bd81e683db21e41e441e787c20f942f381ed155a090c4d0815703ce008c00285190a3e2a8455f87d727b6504c4ba89cf04622a340f8965f00e25b6a0f8c00504124fac06c41ed848607b49db81e283db001430993eb0d2e0364298941505bd079e00281bb0fca4fac09080d8811b1c041764023800a147c046800507be0f8401186130a461ca2011c0050a46008c4cf894d1342160c24582270fa624844c2408d80460d84002808d048626241b181ec811b001428f808d000a1c241b085a30462090c0f887e10c26079a121c523000907c6011899f132a2684114848105fa5152046c361011a06ea0f6d3870375079e3a0832302d1078e00283df07c22c5a011c02306c200149c3836f0375077e288800483831f6476e41bd816a0a7483d41a5863e2baa011c17106c20014011801506de0da49db93ed03764fac3f29361255e07e4117861301b203048df895d13622774aa281a18bee17ca0bbcfd71ce5040628f800481b31c241ae408da70e001604681f1000a16b4013859b07be00541f083e307ca069406c8101184206f437a81c102ee1b3c5a58a6914b21b2c945843d03ce148425d814f224905de0d280d9020216b42cd8005037a1bd40e0817703e20f8c1f2856503be078c22581ed2592068485f41ed87c60f9425c85d883c70f7c1f183e5251e4a5c3658abb09220f2a0efc1bd000a069406c81010b5a166c37a8c2103e216a41ef843d087e090c3658655256505de01183df002a0f8c9d081772b46542421e80c32159070600281a5037a16b42cd86f501b20404610808d03e20f7c1f183e503be1b3c2ae8bb102ee1b2c21e92ac837b03640808c21011a00141f183e5037a07040ef86cf07a9077e531847b14b107060de8101034a00142d683df07c60f940e081df0896078c42090b71da212e485f41e3a8ea5dc20efc1c101b21f6c1ef83e303be48840dc869883bf0f8c1ef81c107ca4a3ca3a81bd034a00142d68027002a3b4494b84bd03da44620e0c10128ea30040de80d91842069400285ad004e0f7c00a83e107c60f9421e844103be210485290ab1da211648588a87097a124482c8549150906f608080d900460f7c00a83e3274206f4a3a95a3018642e421e90ac837b04041ef83e327420364610808d03c611ec52c81bd087a42b41d59770837b2e8406c81011842078c23d8a87011a29640d28005004e00541f183e5258e06f424881c11509078e06c8c21174206940468005004e00545318ab51516078c21581bd1556070628983ab029d068625d81d3224905de1ef83e307ca4a4496384b9259d040608081a507be0f8c1f2928d257a05dc25d92c50672447a0bbc3df07c60f945ba928c8203069404681f1000a16b4013859b07be00541f183e502ee04043678c0116961bd453486cb25424b6425d81ed225504060bb80d9184206940f880050b5a166c0e086f504861b2c0808023002a0684ad18b9683430f7c1f2856503a62a62080c3df03420402121cabb08462a420e0c08d01b230841d481c083bf) (q (ReplayFast.packedGroup 6 0x17de2fb82b320fd17de8a682b520cd114622885e98492092c16f85f7065617a22fbc24904960b7c19590ea88a317dc124824b255e052c127823f049a104c20c860b04be44e48da91a9234a46e48d791ad0d4e0f647cc829f08a1182e124824b255e10642fb824f0c46182c8b1915722ce18448ad4623849e092c8da91a9237246b4308d56b2792592a305c5ef049217dc12592af083240fc209814b049e08fc1308279241a495c91892290d4e55ac1ec8f9910aa0a7c2c945f78492092c19682de8bdf092c12691e904f246922f4d0db04f244122d7c3af140d16962d7859d0b5616944ed85d92ea9177630187528bb3093c125837927a9086e0a5829d146e17641d38023074226bc522821b1475176651b83a914a10af649d89410dd2251a10dc21b0dd20af4a6145ad84424fea121c38b123e1e8a015c02b083a090a2d4c7b30d35081e102820684870ecc2c48696805700ac12143e5843a0f922abc21d0aad168e3e592328b3709cc2fb4179845205e22b2c0712c45078e11186e0835b06b40f1455bac3e1bba284c5c70a11103e114840e8ab30894a2b4549ac72052a2a0d63b029514be04e839c8a570004734452980023c42293c0011eb514060008dfa89db00047d244d180023e7a260c0011db512a60008f2c894b000477844a180023aaa249c0011c6111e60008fa888cf00047c2445b80023e6a215c0011f55108e0008f7687d70ef4b5443e986d25baa1f2c7c92a010f8e1118d0c87c30f9c82243dfa9b602621eac3c716bd0f2e1b98c448763197cb6a43abae6a50921d1c21715c90e461b295a886871f44b69402b80560ecc01085ab082e1044b208589086e210418ac1d701b100ae01583b306290d060d0913922b20a047fa43158b12092412682f9a376457a015c3b305f200142d7859d0b56169400989f72a122d4cb16858903ae505c015892885f30be4180c3ad13c50be6354814a85db039498742e180f603d216eca55033a26e20edc7470f96569c0ed94c685470b8c10d94c684e326cc05a895e82ef18cc2c481768487092412592ae836b0e441a08343279906a63e5943482ef09241268176829716742d5814b142627540d48a2b0ca20bdc32281b51aba075c92841b593aa06a42d5859d0ca206d211ac3b31ab906a64ea827112ae02e412182350352423a138c23503522754124824d04e22894ad186f10f161622138c2430352052ca7c8a12848708d44ea8249049a41742c4878b048626ac05d9081056641a2121c9d50492093411a905d0766162211ac1a913aa052c5098249049a357431981d72b462894a7c83b30b120c1a0d4c00513aa052c50985af049216742d585a5049a08d46ae863303ae5424512822908f6285c06e9295005628cc2c480230c8e48048ce8a0f056606a211ac9d50296284c177800513aa052c50985af0b3a16ac2d282350b1209c451287d7090e11ec4ab8a1701ba4a5401589ab004602ec12142718b121e2c3ed814b142651d42c589ab046e260c28b851f14361dc4517423593aa06d6124824d163106a63a394c68297275411a898305ba282c0aa814b036a283c1258369035209c41d689ab05da0be417091c1025e0a8a17cc2dd141608d44c1836905da0eb44d58155036a283c12583390dda286c09b90ed04ee0a8a176c3ad135608d44c1814b049245e419c86ed21ba04dc50d4271870a06a616e8a0b046a260c1b482490042093400983ad03520cb41388239101506a651782dd141608d44c183af075a28cc4d583130352286a16ec377049e092c090c35906ae1ea40904235849e092c11a8ab3141508d61c48383075a26ac0da8a0f075e28cc3a38a2f046a591c51587cd029609242ce85ab0496275432786430ed62474432959105ba451419f917685bb28bc11a83832c8e28ac3e6814b036a283c1d78a330e8e2754321876b123a21942ce85ab0c9e0eb416e89d5036a283c12589ab2b22533c19f82b3236d0b7612691f305664872138c2490496591c25282de8297052c1d689aa8297052c1d78a32829706dc0da8a0f049e006c010824b0026052c16e8983042e0bb409783850c16282c4ea93e5104a24941388a2b0d0a255c060808906d202d403d8fda85db1b0c1c282e1849e092419d42dd8712052a138c7c71779052e361824f049228bc3658a1b0352260c0a58383067506a610b8a2f0f8a06d4507824f0492092c1ba89d505ba09c450587f706ee287c19d8157035109c60da8a0f145e1f1410b89d505ba0dd40aa827129c10b763a3819d10262054432936d1206533c0df82bd0edd0a8e10b944127c909c6038807b12ae08e40da8a0f0a2e207c51241b587460e944ea8249049a35742c48b18804706d4011424393562fec50742318fae0beca3041f1843a2b920f1c315073d077e421886a838700f4aea41bbadce535cacd41a38e561ccc3e0417d83a6027ca4f41538fce51d4457413b91c600ec8f54101807a04ea06cd241246e10f49134027843a086c10c8b2e8047093c1268761073d007610d821912c500562a385410eaa159a002c023000a009c0dd801d045205e400a8955046227a424082a305d62762002c015000a147c2d6859b0b52168cba84027802a001428f85ad0b3616a42d19751002a001428c89ed002a00142918981003a1f4c011979b075a26a400ac17d27d606ec0a980050a32) (ReplayFast.packedGroup 6 0x169425b84e5065205d42328e5f1ce21a941ba93a68b4b13947078549096e0a9426b84c509b610546fa8e011bba170c08a86a51a260dd42d2469f8b8657c231ac5190a9117ce2a48329054a136c9de4549865208342b9857703fe17cc2a481990a4915262f982a50ae615d42a493b28be70cd419484e50f721eb43a08573082e184c15285750aba13943dc83290f5a1d042e78717042207fc3b183af26fa040cb278f031e4a1b5c72b4549828e157a272c549277638fc19484e48bdf04544448811178605022eccf31054901460288d508b5f170c76645a59bea4e9c707454989b20a92130c2a509b20982272c26109ca0a92232cf4f1d0e05d47074415882a00f40198ddc882b397c0178df488130a2477e430b807a20b2182c73f1a6d0c0617882db16410b762e295fe857b1a943538eb32ac63a52151c5190a360e2a14fc3711a3909c62418d4084c308340ff8735276610740cc42558d3e1a9435393b11e65094e46f86570de108fe2d385990ca1086e3c3865283b7174c32841bd8d4a1a9c7b095631e5105de072841508ed04ee2a59442827315eca2440c198ca32fc13640238dd61b742d8402186c21a1448f401d82ea1e3200dc1150976126a009c5c7007e12e475e40018002052c15182e504920084125824d002604ec0bb801d00360e841d6898b1366030413883832a8a41c413a8718803b05dc09d814b05460b941278249049609348d2914923be09dc2f7827504aa40548f0841b065a0cac8f191ed1d9a43d200dc13b054602e409d801b02960a7c0bb800105460b9400e8023037a04e40ed401b82960a8c172824f0036092412580132352455c12f882305ba086a0edc177027600040a582a305ca0924010824b049a004c0ed80c103a20e9c875898b04be176410d41dba0be41c482a827506561e8a0dec177027600040a582a305ca0924010824b049a004c0de83a70182417c838909704ea0cb43d141bd8296092c52a898b0bb228dc204825f065a46e209cc11302960a8c1728249004208fc12580130d4e0c2c42b8859101e06f406081d7036e04e41299160837b417c838825504c220ca011c93f1296008c1d382bc82ef04ec151801d0036004c0b8807b011205da09dc00102960a8c172801d140e277c31a83a70742269c4f180b70dd100060a582a305ca0074124802104960934009838d000206dc1da80c1037a04ec038807b0de616941c1825f034244e209dc24d02960a8c17280010042004c0db80c1037a00741c683b50036092c09d825f200e02241c1838923560dac501413b849a052c15182e50002008400981b7018206f400e838d076a006c124824b0b4a276c0b883770112539a000c14b05460b9400d824904960934009813b0002076c14e91a52292405412f8275011247842ec83831475076e18089a680030a8c09d814b05ca034c1128001015603d432b880710f21c94395413b82960b94124824d00e201ec09d825f04ee503c2d2413b8296093c124824b049a46948d491390be60a74196832b0a921692000c01d071a0f1c1da814b05460b94127801b0492092c1268013000246948d49139200e0a740448171028e16948758409060a0cb409d91b88003052c15182e500360924126801304be00048a48ff5053a02240b885a48003052c12f82a3044a0b9400e824f003609340098275079221ec0ed8089202a406c14e838f0001076e0a58249049a05c42ec85a514a20a7423281da8a9346e4875830502750a8e2d7801d12f215240a58249004209340098953053a257c01183a7074225b44a780c112c61d1423282a28b5f152400d8249049609340098702803b152400e814b00360924125824d00260ea41d989a713660a748d2914904be09dc39489ae85bb1764044401d849200841258013036e0ebc1d48549018200742d7819d05ba257c4ef82710e465514838865704ea07b22d7c14b00360924125824d00260ea42a485af12a6257c14e8703a34a452438182770e53176404490148b5f1d8c1d783a90b5e201c01081b7002603042a4814b0492092c06980b70e5100060a580d3100e0efc127824b04be09dc2d289db01f21fdc000952f13dd1ca682f948f20e11c8e0a580d3004206dc00980c10a92092412589df04e2551449a827720e116be01081b7002603042a4814b0492092c43d872901a616bcaa280b50e4641c452a8275079116be2d7872ba87e0f241b185a48e5321ec43685490296254c4b1895f288e52fa392c29d01a6213c43d82d50f2650d2391c14b053a213c43682d50f3252fa2d7c5af13c51c1e05a953e8e07052c12f895a8e03121ca7c46f5849e092c4ed93d512fd16b60aa85ac8de701ec4bf46f1844e03da235c7e108d51bbe9b694808c6b277c01189f2855f02a431a82ae85ef197c17b88fe8ddb03a401446e791260ff2371c11509390d0e3e8834306ce1bfcb4341c581360712370c7b70f561d0236dc6fd092255942c04005800a261a36cc00514e11b4e00286d888df00142374167800a059a0f9c00503e50fe600283f8835f00140d74055800a0152368c00526ed069e00281a68d7b001438146ab800a52aa0a2c00502891aa600296188d1b0014ac94663800a36da327c0051ae1193600293f28c7b00149eb4633800a1cea311c00526d5184600293068c1700149824029800a00a22d8c0050b61)))) (q (q (ReplayFast.packedGroup 6 0x1d442d843f388760fcc32a4719883e13d429247039a0a2ff46628cfd0de706742ab46eb814e3422374c71508751b762b1856707f25d1a00ac50509f200522afc71302da09843314015802a157a36cc7b10f4e1d0235ec16f011d1aee2e888c48d73174c32a41438d7a050a337c04b018916862ca859f0b42001445641938326061413041958472041a0c3c187032a023a31ac261018918ce3ed8698834f069c047411f823e00a22fbcafd15f20d9c58445f3835e150a2f7c1fd041e041a2ecc7a90f6e1a622d2cc8917361d722bcc2c1056e453a1e8c6ff07a10c1e17782db19950be618382f88aef528405585f722be0ae48f3453d8fd25bca103c53d040d15d61fc85448ae71724ae94569841a55522b0d08b24461104910455da9ee152665e923b087a48aa0b2c16502590f4612f836b07a114ee0fd94b289df5a949a792fa89cb4aa420c904e899f0de4667406b80d6019c047430984064de4979866f08ed0b7625f803b03ce221447a888110a6044c35384cf05ba571418444cf8b8e4732201c47d0805126e2e1940a891b12fc46a939703cd1196896912e88bf1f3cb44931d14ed11763bb865483671c24b7241a38e8e06ca00dc01b034510ee00d8a88882b006c29d440980362b021f9c01b0ee90cbe00d86d8858b006c39640a18036028215ec01b09190a9600d94ee84c3006c5c0425580361aea109c01b218d084600d952c841b006cb1041ff803658ba0f0c01b0d7104a600d8128837b006c9d7417380361cba0a1c01b0c65050600d932c823b006c9a4410380360472077c01b0f81023e00d821280bb0d84abd96332a4100de1b89422805b137c7de401b806e023c71f801b0892112c21e805d1f2a38bca0a802d05163c2a02ec08f0036112c2248f371ed6390a016c01b011e10f422485750af23b0479a8ea88037023c152805d0e2e146400d8f9d099e3d2cab18fad005a39aa00dc01b083a03bc0a18fac81df017438b801b083a023c25c86a5287a4e9c197803f1d590176047801b083a38fc2dc84131ef2373403882a50ae615dc2b48e771cd600f42f781710a4a12dc26c84c507da3eb47ce88811112221435281150fe222cc40888f5093607840a095cd22fe13bc0cf821702fe204c46687f92736017422f888c815f018ca3d408f811e106400d408f9eba006c0478f59015e11047148f03083a505471f828b1d3d02be7ae808f1eb210fc7b7408f9eba3cdc7b58f6f089a38a201bc41d0037006c374402d84aa50f2009c6a50025006e00d828d082a378c00d8361054a084410681ff0af200b401b812f02ea0664047840d09ae57d4ae88ea31c32040c7548ad91d59023e38b8e9f0c6a38fc39a8ec7057a50f201bc02d0e2e10546f18e4d0a9200dc71f8735082e3b1c74f82bd09724132016c415011e38fc0578e4d082e3a7c756844b005902be0478e3f082a378c00d8361054a08342b9857703fe04bc0ba819904c2149476384d7098a3a7c8d08eb2811f10546f1801b06c20a9410685730aee07fc01b81991c9a14940ba84d70c6900de20a85fd025e1584016c6dd1c31006e20a803700363a7c20b8e3f1bc60a5c748401b8b4a105401b8e191bc6102400d87170e7e1cdc2b08ec7057a12fc826401b8b4a105401b8e19081217cc00d86f30b860cb4763401b882a00dc6f184090b4a38640578e3f08223a8c02d85f31c9a0f5c0168dbf054a08440ff8579096e13642628ec71d66170c15e81e7022a3fc4a1e8881111222141f981731166204447a8e8b00361274995917f0876067c3a287c51d523ab4081808f08ba03bc4b387ee815f17cc72683e7005a18d40b8855c806f102437480370bb211940de85f30b8e0f5c0188241054a1044272805b0de612dc26c84c52af23e644408889058a0afc4088e570e061bac7da80af2cd11c0e15284c50aea15e479a8f0b1e26023cb3446f3a76605c422585ef1cd517662d286e9051238820dec73f08c900de3748409006e119439f84170be6397a01bc6e90b4a105415281bd0de638a42ec84d9098a3dcc7b085c5022a11942bc85751e6a3d641ed84111ea6016c7d380368bb3169420a85d903791bceb0582a4837b0a942b985750de612dc26c84d7098a38a47b78f7327123d8499a81bd022a20dc73088f52c011bceaed82a48dd73ed49958fd08dd30a943748df509ae57446fc85d91c1610fc6fe46e98b4a3764222844f1bf23cdc705455d854a15cc2ba8e9f0b72157425b84d9098a24b47638eb31112221415e8115102223d436a95df0281157615285730aee15d4292855d0e2e1cdc3b186d71d8d1b7677a82a48c6b0a9474f85b91fe23acc26795631d8e16bc74a45f3ac1a0a922f7c2a51fe23e7426795631f5a16bc79745a5854a08440ff81092ce115261528eb31e963932272c2891e09102620a8e99081237ba232c2911c7d105620a8549098a0a9220ac32908ca3d1c15285750ae6139419484651e9e152425b86a509ae3d042e184db082a079c44288f50daa1d8c2f78e5a88cb18d42d28465053238fa232c5f306521ef410687ad03fe1ee42e78465282a4d8434c891f27960d72232c4e50a9212dc15284d7098a136c23285f30dba16941948211041a07fc3dc81030dd203bc570836b25ea2b52374ce131c52391c711869e8dbb39ac7d68f9d24d23d72232c549054a136c26b8415098a) (q (ReplayFast.packedGroup 6 0xebc17982db198a34145c78bfd1a061f14323958082e702843098173038a0b0c05e81d7038e02fc0509509045a1a442e483ad076615045c2838b2ade21bc32a8611078a189c314843b2c3a51cc37b83cb060d0b0e050841d05860ebc05081730d220f0411c8f890b9219542d381c506ee10ec38a850b0d1e189c36183dd0ac6225c195832d2a9e4dfc0558bf90c56012c27b850505b620b43b482ef84fa43ba161c0a102e61a44aa785c9038a15041c58319078a1b0caaa947b0c120acc1a982c285670d7c36f87b10c9a218a0b9c1c5014205cc488873f037105ce8708173038a028417781b905661a6418c85f1290a31943ed852d045a218a177c1c50e7e0282159cb8503721e5434c831910de1f0c3d48223056505ce0e280a10a5e34d473295c32f3a05cc2cf83990f2a244434c886f0f861ea41d38c1101820ace5c2956f07160d8405085fd29ca0d7c160932117f10716050841d014207149c386850fbe1ad49bf84d31cca0acc1498808838b15040e28233010e522407180e1028a14ea160c2ef0945071641f854101424dfc160804703a207141908b130192555404e809f067251ec06e83070c261824307839306461e2c3bb86490c9a168426586c0872706e42a080a126fe0acc31b891e85832e1441f854101424dfc0558393045a02f40eb81c72b4621bc16086910d1e1724aa786130c1205dcab783071a1215d422e8c9d0eee19242d083c301dd168641f95a310de1504386802108f61cea22ec22307961e5c5f643cb814217f41e582db2b1a3342160c83f072602fc05e822d170a1504050937f0c2618240dc80c10d3205dc3d483070d56168401082af14c210443a5874f058211721c9c83f0a8202849bf80ab07261a44347954f0c121b0c191864d19ea07841e1c20f0836024a191c83f014218242e4868f0d22150464e83b50caa1d7c1e1839f0b4e0c8a361d6910a590c8e41f80a10c2655bc3048323061a008438a87330d9621621c9cb8507261686050937f083a16821c9c83f01424dfc04e95c32f3a0abc1cc80c90d321e5406e80410f521f843ed886f16ce0c1c5fc835b193a1044010833b0e961b0c16083928e071f3439345c78b86171c69e91a2829314ec9ff41458292051231bc35706b218443d8870d013e18da368c09d20da570a2d0c809056605d43ae44a786320cac096445d88b249d21e1c3c301de04743ad42c3828210ec22e42bf887a42e215bc0bd0da1052e3b096ae814302840a58697237d0ace15b91f3056645da15bc2c122a5052e050885702950ad60e587588297194c2d080a10ca606e4a62971481430afc34b8789107e08e4abb82c3107e0284b3b87a707a6052c04182b7032a1a3407081b90826026415f83ad07420aac82e82b50196165c21b84a7052a1c42050c83f056e14c411c83c1057e0ca458c83a101410ade161883f00fe0afc15b83ad0e050ade1948377103e09a404e82b68e0720fc1e980ab07420bcc16d8702903f0ca41d08377055609a415bca4905820adc54942bf857e1e0440f82bf0f130ebc41f42bf857e194c2d0c7e110a90afe0dc82bf0f020ebc2d0462b84c203220a5c2db0295168634d883e857f168415f86850ca50afe16185a12ade021c0dc883f0d36213c29887a900860afc157862b2e4a0d6c3c48b950aa50afeab782bf2cc6090a427c2c300863e2406082de8b4306e42d094c50ca516860dc82c3010601fc043883f0a820e2c2d4869b06321ea43d1835f0b4252123d1c3c504020824298832f2a9e218a161c2c30d2e1e8c4278857875e5c523d1c2c3109e215cb8a476f8ace1dba3a2c0170e890afe83782bf0e3a1e8a39ec25527510afe39e82b3057e420a431c39f0769213e1618697020a213c05f956110c5215642a869a90c7213c1d98f8901824aba42cc50521f1215e3f494c510ab01a458f484f85861a5c08282c3108e5554a0a8f89109709b495748478fb6207e02f869a8b531e9c2d442c3a5d6207c08242b5856a4f7c86a42b5856a0b0c90241b38fca06ca41bd37d0b2a05a240fc837107e08e41d6881f009621066ae83b70d1a042240fc81f106f5aac41f481f901e207c41f482d99d22fd4676930919cd207e024823907822fe4130957e902301ac134480f883e17ec957439b8f620e6c1af480b898e3ef2404cb5905825a123bcd2ff083d1dae3bc876a900b5b2c25647fd8e1a03ba3fdc05f07691af611e850b0d791f8e10487c7aa520d72367c3b50ace158c26286ce83831c241bd81c08f831f6410847bd833a2b123dcc3a7045a211c08343dd87ba3b54a53474ba2e245b422c916e8af315e43a592e88f5b119425f91d88f4b04b401447a186320e7a3c9c6270eb71d6c2d84367964a0d9c59747299a1e1ca46b047898ba6379a3c1c22315ad1dbe8718465057e1dbc85646d38da61b823bac4651fd205d42f5476f897612fc866476d82524ea23b5c78301dd1c468f882b5213d1c36388870d0b611da67ff82b3202d1d7662a8b0c8ea312143a84759854203140b782608ea718c40774751890e2cea3a7d271058245b23a6c7e30b151d2e25f92aa8e9318ac2d84745803e05ba39ed151056a41aa39dd171056647ba399d179056647d2398cd072d8d1cbe3bb878101dd1cb67e686528e571cc439e80ee8e530db45d3420f83fa083c084472599720d945c847238caa) (ReplayFast.packedGroup 6 0xe6e3f08495000a17443a042db8602193c0a280150fc23a042c485a9092a1a6c16d8005087617442e987410a3e58f4050839b0aee0714116810711e2082a1cdd14722aa1ee43678eca802b051400a839b0602193c7c481052dee08cc18086dd083e289c071946c8dbb146ca81405d80ba55c22c6c3730b190e6e1cd8015028a0f1408284950a5a2fe42b487c7060249bc0608abd0d351b6e3f497828d6f005c205439b802a051418086b70b123a0436d87e9075a0e6c08294c500aa55542e9850b08aa107a1cdc015028a1b6c18086b71f121fa467b82391d02162405085a9020a14b402a81ad1daa174c1cd46db8716008400a814501424074ab9921a8d6f0ebc00a814507161f6c01080a1203a486c142869b0bea46aa34ac5d720c9090e93b844b213d05be84492150896484200ac24301fa1b0c00a816f048603f43618015028a1a6c3d7818682df1efc0c340158832090c03f86c3028a16a407e80ff00820c0435b87ab0f7e023c00a864f0b120cbcbc187a3061a1fea00ac3010d6e090c3368ed501fe1b0c07e87bf011e01fc0508695075a0edc0b786bd002a036235bc24300fe1b0c0a285a901fa03fc02083010142531434d87af0fb6023c2c4869d00420e2c90a9211087a484c29792188d3b0cbc1da830d0f451a560508021071619321eec43d2425090eb08841907ba14c492687b70f8e0f7433480a1048606548aa88f1041615da121c4130485193e0a2884687bb104c1808145092a14c4a62869b0fb658441ee85d31f12090ca4287c684875904010824307161a742a9441b832e0b7a1eecf891bce521432741458c2605141d68c810602106c0a2841d17f208e41e0862b0096172432a85a7060e05043488f890a5a33dc76a96770d1e02841bb87150a160f742b180d8828b106c18085c90d2a021c5fc820f028a0c1c32a8f890a2605042d384cf0e2905161808c8108361a54043852d041e2fe49ff80e32a9e08cc13085c902891aae811916104ee46ca0a2c3070b1207140a246958836320418085c901421a540eb86550c52105c06c46958602320420d841d0a5a0ed42e480a1060e3e246f381c5073e0304186802129e1106e1d783b30835193690a9213087a484220dcc8106021e2c36187770d1e1a440508d5d08362fe410781ff01de0c8c32686b70a86345434a82330c56012c06c469581420e2c0109218883732041808d5d076e5554050841b0f16059c06c464f8f8e090a31bc0a12116456c15c91e286030c0434b431b86ba0c6c1af4633876a0c341cf46238142520c89c460b887e42ea15dd1fb05764642100c201038a02f405f86110c160e2a00ec02f003917b669f91ca87c30f8481e4301882e02841808c8126fe18242ae925103ae0304a2783c28b430dd41b78c1a86030c0430480c1190115e605091ba8603105c180452f83ae5132180cc8126fe14bc2bc8449060115e62bc852f19024dfc050844922b515e629782af083a112421f903704ee470a297cc8126fe0be4157852e8aeb471422191ce8a5f02842ae414b876a0c640a5430181420c020f0c3c50b621c340f0816889972f3c5d3446f8fc211bcace86950e8219a401144a38b2a3b9a156c2ad0556165c00780ca88bb0ca418f816886030c0491543cb814253fa1e1d165236e09dc81343a58bda1c520a2c233028a4f621cdc41f01b2102c27a850526150b6eae482da8647192432586230ff90c1e3bb86270ca90c060508bf285e7075c3c581c483571f6c0d542db81423ba4aa98e1c84171584225843d211905ce2dc85b5245504869ae80a182e64bac050841d024214f4179412182420e6c10580a10652184c17981732da20c8c1d78307065a145c83782db0d960c02191c37705e50c1e0508121060e0ca417985c9075e0cac1d6832d1c6a028420b86090c260bcc1e0820b060e1a442e48173000216c421d871509ee14143b782da82430e6c10580a102e60c8c30996d102420dd483e412181420c1c34882f326c207ec1918411278e105c30986090b920ebc71a82f301420c7c183869126c24e04006947b0242003c19b83af066a08bc0fb83d3078217240b980010b62342421d86dd0e2a13dc3ba84e905b50e6e18382f301421724a6583a51bcd0e4e2e48654842b08541da42f1ace25424063420b85e605ccb554199841607f404983292c86066216dc2f105b62c5219cc41d0a750c1e0b980a1237e184c183432382e60bc416d8ad2860f05cc0dc91bf12220bce0b99714858708bcb2342c183fa082c0cc41c58f420ed20b9c0a1083a04140b981c5070620fc050861301420b0c2e4854102e607141b085fd2ade0bcc0eb81c72a1221bc30496f70a361f3c2898ed521f20b042ba86fd0e4e245448b88e1119221f436d887f05b63342179c2c301421a3c348854102e607149bf82f30f0e1e2c1db955528f60cac304808729121934107868d04aa012c28d90f921de3fa413b90e285e70b0caa780a10b9215040e283b5063218243c982f28587028430981b90c6605cc0e280a126fe0b0c0eb81d1017e1b443ae851b082e43e41968578858706e43ca8541038a02841da83190586182432782f38d860e7a161c3b7038a0cac1968c9d2ade05cc73286d10b4e012c28d856721f2144c36593a923b106b603f949c805351ec014839b035905ce0b9883f038a02ac1c283ad0742))) (q (ReplayFast.packedGroup 6 0x17f43d883a504aa3a042a3878b076602341a187cf0d56001cb3d80dd033e29fa100c26b094609a20e2c1c50bf6041c01096110d2e1b7420f41b98372181c1008021046b08cc63241b98402092c0838021046a01742379415037108d610080210702175a100c613038906be9bf938117fe06ba0d0c1a10b360a241439008838b041c12f92ae83732ffcab081af809a4f62083c0870041030619d83a9062d00ae77d82731d2d0086060802b0042041402f87db078a1a6c34c8609046a0c8a060c02b00be030206ecc7705c6311a060c02b0fb6541a015c0dd005604145fc866b0042030433586690f6e0d7c18d86df049e4abc041c60f0b6100ae06e87ab00425e0c20e81070a62020c06e924d0f661edc015839a820f037492687b70f8e008206ec0210db603742ec81af0c1207145fc810500420f14296856904da1f1a06ec1af0c1207145fc810500420f1429685690b12553c136841701ba568c0eb810681bb06bc30481c517f2041401083c50a5a15a4307826d2a9e162406e8107876a0c3415940dd804206bc34883c50caa10ec38981070c52037400281c5020a17f405e80bf0d2a4cf406c8c9d037208045b88c7918fa31d411188608403351cb9b41b98372281463c41c5883a06ba015c10700421f1c36886c3040200ac0e2425f8d2e505408241af835e00841e28697020a14b45fc9415255e3e242b4826c835f1a5c7c481ae837359ecb9b41af800a4ff4a6281b9290a06ba0dcc54113c64f144fb41af8d2e5314041807f092a16a401083c50f8e082434e402b8a8200aa083c7e10c261a6c33686970a3214440838105282a540c0bfd6b9255d041e01086130fc21a6c926837b0735008608381af037205fc30780212b461f9c2858795083a083c1f983a500d31e2c7404021835e05fc2fe810700d2001412f83af000a01a4083817f0bfa06bc12f87e9075a0e840dc891104720f0401083c3020a02ac30785fd000a1954740843b0dee0e9428282d7194a2de462d8ca717ca0c4c64742d7800a0b5cb028390878710740bf425f96e2314c63e8c792c9209f422f41af82fe06bc08387e92cee225c1d783290c1e097cad1850b083a105c12d83c117f208e4082826119ee0f0c3478b870a910f0e3f483c112220fcc74083a487571ccc649425f82fe06bc08387e92cee225c19583ad07420cb411c83af19ee0ca41e08005083a04145fc825b04c2097a1c8cb7f16de1bcc5ad42d7800a2df45f48c5f195a561c636425f882e107412f869907862e1c65e425f882e183c31c83071d020e440a08505074906be0bf8107004201a40028b7118a60e2c63e85fd000a183c304967522b206bc63c823b083a3194a7841af88be09dcb24417f820e05fc0dc8069000a4ff4a62869b18f22dc4629838b18fa1f0c3ed8223073631fc1f4846b11ba0e8c5ed417f8d2e18e416b87e92cee5314194866d0d264abc1d593f7010610640bf95a3075a08e40d683af0782162475a81af04be1a3435e425f803e0edc684820a82ff1fa4b3b810706560eb41d0832d0cda0ebc010800504be0e44282817e84bf329462d8ca71906312463486ff0f8a037c12f874710a105fe39d82230eb23164460817e8723159c8c28c8f192a2f7c1f28c6685af041c034800516e2314c1c58c7d0736097497f95692c82217c638884d0e0a30fa083c6130fc21a6c2eb839b070a147c336800505b219640348b71187e314c63c8c710446097c06f805f05ae31fca2c937080d3001418083c7086a0e2c08383910aa21f6c034967503721a6417185fd0cca1074b2081051daa313461d8b6b18821f445ce82730e95154608383c7086a0e2c00283010722183c304841d2cea041406094f087231f6c349839a820f0e440028301020e16b41e3838b0fce1a4c1cd83c7000a145c307841d0e4e59d4a7882e3193a2f545b5893318850e461c885ad000a1d6c171855118991d6e1c880050602508a332d2ff08220e6a1c8c3910b5b147c2d645d78fc21a4a06ec0dd2b624c6a2d6c0050c26146428883c70fc21a6c32c83012cf6175a1cdc69707360b7a235c22d035a09a221ac51f0fc2001418086130d36144416c866d0cc9041e002810706030dbc1b18b6c820f08b41e383012b461f9ca7981d719e2041c08280e1083210d428f838b0aa50c06180967b072300145bc8ca518b60e4412f8c488603001418082d908d50c061d3822d078e0014a118b7918b616b403894950a220c02046cc4d1926326c62f8ca104be500c046475988f6321a3a7d1c719491c9e3938c928e7711ec5b94665a846312464b8c5b1906097c332958a8e672df409b8be88e4f31f45be8be92d6a32b2370c0350dc20a0413a8dde8e2b4664aee8c7c8e231c4c29246e1806a37b413b8e968d2b1a5463e836f16f91a561b8837516e1001eb3d800717b5199680c8704804719a433580230dc10d0e63c8c4918b6329412f83428c9f097413581bd806a06f208ec59f0b4e1c5408e43019892320c33283008baf329c63c8b79191e0c04b5a83a717c90c066538c791892325c62d8c690f96097c65d4005860200141cdc5d52ce90bd694d93a121590bceae5840a802b175c34a9062800b001417a801485b740c4940829122e505163e4942a800b0b6c180864f1d02162400a87e1028a02842d486c30d3600141cd954f05e619b42e98ed501b1) (q (ReplayFast.packedGroup 6 0x19e42708c9080c3018405583290126072c0e3808e80c701fc00a804100c6022407f809b26ca56b204dc0150082018c044800503ba01fc28f84190a3256b404d80150082018c04480fd01fe56bc125832f057a059c093c1c10ace036204dc37b2b5901fe20c807f013656b4093833505bd01fe00a834301fe03f404d83c5020601fc093800500820d541d783ad2cee053c3d4833506425e7c0b481671dc2136c2ae858904e90d561a1800503ba026c09785e9002a0d0c07e83c500fe010419786070686005407f80fd01360f14081807f02ce0014329878b01b1049e195809b802a0d0c1aa8127013656b405080050156077426583af075a0f4c1d088ab282a0f0c33d8be71956328c3798c6a87870dd41b48c5e8137049c00a834306aa03fc03f8041078a00140ee83af075a0f4cb3b87a90f4e5e7c1e1855f0136027c292811f0ca6151413a84e9066e1626143918089d313a47a488370675132e0508d2f16f506be23d8c84824f0d0c1aa8329024e0e2c1d695ad002a01fc6ae83b702ce06ba093c00506ee0772091c123024d0d561aa801500820eb426580c9013e1572265c4cb06a911461d783dd800a194a1aac589068601fc228801506aa247c9089215008251341ee43558b120d0c03f845106aa181e00a83b71aba059c2ae45ed8cf248721aac5ed002a03fc0209415000a18ac329848d06aa33d22c4c34300fe0e2c00a804101fe0f142288005076e18ac6ae816706a616242ae4451802a010407e84510bda06dc00283b30ca6181c316c2df1f020c7c25984ff17dd181e125832f2b5911461c583c5065e075c196918508a117b61e2891f1df50d0e1a180148baf1eec3d78740840f58c42d3879e820f081c083459b8b3610e22d6c7d90e81166e31687528b3346142998d328ad314cc25744a3852a0a1c8c842bf857e45c2237c7e50e1211ba0cac4d32a2d005620c8014815311048ae40158b3215a425180a9002a46fc9c3807f032a167c2cb84d304da59d44554599863615a626580a98ad202a418d4577878a1ff2054c043002a077418d8569002a128c10593530ca616640b780a90aed1666329820b02de4d4ca3185778aee1a540e083008aef18dc2bb844b0f164242251c329094506564748194894716642518377083a56b44a488fd08964fda2ccc4a309960c6a251c4a30ad300540ee44a3865215a41bd95ad0e7e128a1e8ccd317e20f4423d8cde8ad300540ee85688b1312343294569865215a418d45758a6e03ba2b4c01507160f14109820b0c5219442ca9485094513fe2b4922924ae44140e1920c89fb13fc27e4569850615868d491ad21d6070c8dc43018602314c1b48b708aa349548b28279236d151ea5293708a831edc3d986c10d5114c690f90fb097e4842109c2132a2d128e9fb84a30a62112c82f4531889656e2251c4a32451133e914920d24ae119488244cb802a5b72259d2232412491c23290fe894746b413c915a891b017c397446f86fe344200ec4bd00390bde23e82f6820312ec08042638142098a235c0a11a55119601e848c88bf028469841c3897e070a21ec0a127890b260508934858f0284164425f81420b1a015c25f005510d610e937082c30584267413b8fba04ea204c03f2af10fce29984cd0b2e10e400f859909650fa63258649000a00042d841bd84ba06f21f0c4bd0f190f4617e90ae8427189410943c3af3e198a1aed76b0c65005600283812cb2106420e800507020054a62866d170e082c16cc0a105b100560028381083a00543f083d10d35005600a80050785005600283810f22342400a841d0cda1a6c3ed8f89290a0e2c24a84130fc64f1a00ac419083a1e44021800507020d74a62866d170e00521aec00507020d741e8c66d170e0f0eb8a820a86bb1e4420e869b0fb63e243f080050702104c1ae8d0907350e9617d91c686bb12540028db5278e0824136971506ba247c0b740158aa6082c14380148737154c10580a10d29082e1058561246a1114847439186ea2cca1c0c00f27690d0e02095eb01110cf619e844917250cf693a843d24f50a7e14f8d0b06d6353a19cc7e927b90c8e3f78f3c8043008495f90c3088a4a6a171c32305c617b413e83e0864740e4820827d0ae90c6e18d90952896423a18dc31b2446113c922431b889a112c91542f5a05e0a248b842e38dca10fc144827320190b5e265836f06ea358215fc28b24f10ace527872884eb4a0c935844924ed049e093808e84bf00d413a8e14849f113c70e402b805600d2121cc1b06d6300a0e2d6b1280906e6121926a835f4fdc493843d129106ae8ec87ad27c6119208fd6f90ac5041e0948408811b0a248cd402185ea4e8415f40079d020152002c021038a02340838007004207140d786e10d0a06e40b8800501ba1c5419e86f504665844a44833917f206b41308047023e0d5a06ec1a122b23fdc13e913a800f07140108007011b17c411a4007800e0de40104007838a0084003937f2c21001e00381070ab607140108233292a0014b088bf904c2023448882d904b60b645c384170a910236010852106c207142fe81b9000a06ac28980dd18fa33fc04640ddacf60d0a046cc53187e31f41e88c74800f001c29e8020800f0d840e280210a4208cc0839495020a3b542ad80ab0a5a1a4434785c90372001428d8513000e0c1c0a040078ab6) (ReplayFast.packedGroup 6 0x23a155c0e708ed09d60cb801484bf021c00a42538fba510a121d167237209dc8144013a48e488c009923e81ff03fc5a1847f1add08de13e82731ff900862b38020842b34cc1778fe883e30a5c1458ffe83b30bfc16841d584a615f20e7c5870ae903a6239847101d249ba094c751025107067f2901f203611948144163ad9208ba0afd161249e0a4481140a381463422094c129167211f459d40e781ce1bb20aec47701ce16ca0a9c5090b8a16ec9584145a1ee566a0a0c6030d0d0406301935a81db3f4c14c906a81bb0dc45b440658c624da2026c28d0532466a011c0230a4601941d9804c80cb0134011814700460b04026822b277e14ec0b193ad02ba040407681d91d023e2406e815f23fa0e9c18b853b000a107c513845500ca054c795833a82030134011814701da0404011851b000a013411591fd01ba0eb45c183372e2a461414f410184ea03b602681d5038205040768023009a0b0411593bf0a76058c8fe80050a363a04768876d2e2a34cc14f40ed80460b04026822b277e14ec0b181c1028206dc06e8171000a5c54740921b242243ec28d85b902021db490b404d8282051402687db058e0374011800500020704325864901da073c38a851301423b2c20f869b08aa19b400b8b86839f01343c581c0828b03740e2404d8046148406e802306720b1c0028697092a0714a458715014218e45c181cf0486013405a93bf04a217dc15581f104be0a6c11b82150e86051457a8ae708c22bb20a2c21d278a051459a41f1908621e442288e10556517c5998b3503e22b9a121c24306e20d8c6044237876a1d8411b42ab86ce2d52150c2270e0d08de19a93bf0429070606e869682830ce4011411f846e47f206ec14101ba173c0118339000a0704b8a8337063e047a0a0c2a100460ce4002814085434dfc06e40ed8e1a522a011c0230a3e03b20f0c71d0b6e00720a9c04905e503b6002815303c203b434a82ab072107860a980230fce0aac2a9869b0cd619b45c3850b0d6e107a0a9c61302a6008c15e83d30b921a3c3f381e10c120ab20f0c023057a0f4c0a9891f07a6172434787e7000a000430481e10c52031cb8a831482a7184c01183d3000a050401182bd0a2e142c0a983d3000a031c150962d2a1212bc68a81d30bd625c432641538d1e001406394751d02054a15ec613057a03b401187e7000a000417842bd896a03b401187e7000a000415e82f1923e183c2ec83110d310af601187e70d324c6c334936906790ad618d82d90d310aae011800505e1070e27b8414824318f434c40ed87a6008e09080ed0fc2001400080230d35031606380c5002e0ad20b7cbe515c6120c5ee41218c2603b208fc45d0ac20a04814901b03863f92076c11f01da00140b786950722047c26d8120845f40848af8291248505be08f80ed0fd24d8411782bd0fd205ba090c697023f03b4090868f0b921a4430482ab023e0ab60028001123e0784314839a823f0eb49b083af03ee047a155c121282a03720b7c0052ce50486307816f0bb203b400280dd0196070400782ab02421a5419787e9075a0ebc1d08d110786133a090c31f066e0482155c2ad06b20c34155416fa6fa0372076c1c50a8e00140768141ae2a05ba076c3d50b92151c18380ed0bfa00141e081410dee05bc0508b0915a25814582454787aa1a440029671018e072c9b0971524310f5625a80052ce209d21b6c3d518062d841b68c1a8a8b2bf48e38b0489d3028c21c411f8caa189c314811f00410bce062801705e5138657e8b0906e62b4226dd41517050af600282bd09b60cbc1d783a1099e02dc1ba8be889b702e405d8af306ea2b3a1c8c39101720af2188c359062218f2267c00516f22dfc5b78b5b0a8e089c10e8ace84c3103c64540c384c2030a265cb8b0b7e0dd46a7439189960dbc1c844cb95ae0dc4570445d88ba09ec149900a88bb407c14091ac850f0a1c1498ffc867b0cf49368c0f24cd01360269560885f02ec05c8ae886ab074c0634343880e01ba1a0cfdb21420a44830432f95a20dd4584408f820e023a190c47701d251ea17bd15f03434084078c28d242903761a080dd03425a8a076c0f101da4852163c005018d073e0e782bd9faa0a641409076855b247c1d082ac8243028409082810ac109c6019807c83bb172c30a41cfa1423f6c14290728393088468041c1809a032a0b4d279205e0a448b8416785ee35fa0a7c6a905d901ae035947a82474d5421781228253122476c4127824e121c594412792322cba091d2ab089a42b2081c67321bd03fe23e8489166d032659582711a9502f623e8d6c811302ec163407f839e072404740638bda486a00ac41d0029010631191b6802b0d0c03f8041002a03fcabb404186860104030c00503b9010620c8015068603f407f807f00820184044851900c6053c08180351e36026e1418efa80c701fc044851900c20d0c28f801501fe0104288809b1f02175c065859500c61c2422e409b802a03fc02080ab01260324031809f024d0226030801500fe022428c8b1281130ca403f837b00c20d0c00a80ff008202ac049851100c703243a2862a80c30d0c00a8063036e02f41748061282a0ca43164061802a0d0c05e82e900c60b7c00a807f068603fc07e851906f606dc00280630156024c288873700c204a40918d33099e12cc1d986530aa2))))) (q (q (q (ReplayFast.packedGroup 6 0xde0e680370a462fa201bc1cd06ce00cc290816f006e2f920e6c2d916b6078c2038bdd088e2f9c0e68beb0ca611f45da41cd80be2b8c5ad81e3080e2f742238be708060b6432c8a7f01aa087c23e8373039a4d7c43d880711525a4c07b444796b6078c22a8b5b03c6100c22384570a962fac4fc86cb0f8a0014571821f06ea01ec873445796b6078c2038bdd000a2b8c23f840317aa2f8ca6f88a50a16231c2f18be0888f100c5ad81e305b2547c5ed850b0b1a2f821b3c51306cd100e5f4852308062fa2203c50b06cd100e5ad851f03c7078c5f2436797c2115c336840717ca0d9c5f384470dfa100c571803316b65a9446e890f0c060dd43814447888e2b8c01981e316b5111e5f48be7088e11762918b5a880f2f84203851f17d1101e3368be70a422d6c16c8659080e163422ac51717bd101e37e856f0f9a2f6c28b8bdf14fe0e845f58bd90d961d1cad5939e88072f745ea866d17ce1f3411389211ad100de16c803716b613bc2038bda806f0b64201803717b5078e2bd845503c62f9a22ac22305b219642238ae315be017c5f5444784461f4c245858312422f520f1cbe504460b64002866d15c605bc5ee80d500f603e432b88df03c510ee1b38be4880700cc21d840317cd10ee0198391075e2faa203c40717ce00142014407875e2fac1c1c3672d4a236c48187cf0c820e0a201cae32dfa1f3c29e8b5b17aa089c1b3858511be195c069807b01f10e0ead3838287231f241b38ae3044e161446d89030d5e0e0e1d08bd884ff1f241b38005006608e45f38b5b0c82088c2c288dd11be217447c938726ca0d845eb815528fa1e5c3cc83490d1209fc3414367890a121c5f3800515c50c2e019801502090b6e019801502110aa630e82a884d709ac17587b484d700cc002846d18b908d606c8ed52ab108ce002802084270d44135420da0be3f6414890928383191c0e041c7847652520a7c6510c52053a0e0c6451acd05fe21f915c82931334a0b40eb8e9e31f205fc41f0a4a1c6420387a4810f028401980052d4d01662de85b524ad00ce043820f2c22021c019823303a20522019c005017e08ccb08821326fe06240c884110a3656f404381b702e203ac0e381d7041a51ec1c1832d0632018418591850382016401992ec817f021c08293ff046602fc289851b05b605fca0b8595046a4aba0bfc0e502fd0b6e07280e30a363ef416d9674846f08dc83a435b9ade11ec6c943538fee563c205433da7a21c0a19cc447258108ce043823285d334cc258833a8467148c19c82330212041429d80e105d10ce608282330312083c19c80490c550ce61c183390466042407280e3041e0624082800500c218ac025880f28f614840d7825a867308cc1078189020a18ac0258339014208cc08480e501c200142698195086e157219cc233041e14b41bc8811255d0c2e2e3938885b7165451340a7814e10da026c04d05b509c66578c38806709c401987fe860f0d5c1ad85f918c90bdeaba921d250a0a2c8bb42bd8b861fd215ac1f108a90a96330845e835f100c0d78ca2823b103c08e414d881e053410f8b2e84c3082409680e6831b4dcc7f2414d881e04745d34123831a048c130814d036e0c64b8a836684c309840eb812284c306340109715063506361d68123818e008409182610fd21f6c28b818c84c3008406382b4842b45049768ff904e6402a0d8c78b2ab1063636782af05ed047611387828043008439f80210a4600841bd8015083e0ca497f8015255d008608e80210f160ebc1d9964f018e556208ec65300430cb4010811d072200843c597152ab104761d7802080df0284b7d4053831a0052010c275004100a606980df15fd00860108513004200a4348868f00a60de41c181710322225c03781b706520c64b8a81c1096640fc2ad914126e60c2c10a9185097e09547679671057901be010837900521a441c183b5023a0e4a029c37907060a8a014c02106f20ca419c4021867a1a3c348860900020c6401482a50fee0e2c1d6850b0726031c3148505004100a619e8411067a18242308377078a117418c832b06521a3c34885c90bfa0d841c98de7060e18a421d84710dee0d4cb8a8029036e12cc02995092ce2082a029c12704c22cf2014c001076a18cc06382030362014c037802888c31a441c583931d02118222ec69108ba0e4a152c5c904ba5a5422e80350b62104415244a3989e2f5461e83e5189111861e083770dd1117612e803508760d4444b436786ce494a19ec329101d0bde0a585628033003400c833c85eb0bdc143c28705e90afe22e84a3057d1176921915f051e485222ac08d209d105620e8022880b10145a0847f1ad9101623d8487166d0f6614582971fc105a60b483d920920a3c7fe43d985320a348c8404d809a413c1478ffe87ab411c8c7829125b50a8605082a084d3019c13443c38c5e4552126c24d0e910e9e000800513f900a63088028836b0eec0da439b87b21b9a165c0a105950e460028fcc86cf489c881846524150d663928cd6867b10141554339883e4bfc95740138026457a197c0b716010c565b891c716f10c462438b3085e30bc4179c485090e2c1a178cb050912328a177c01500b90b460c78014858f089cb9842c1882e4aba074c5fb01d10af691e8441212d0ab60948f0e82a7054c28491870b6e460a047c4f909ee) (ReplayFast.packedGroup 6 0x2ac0158093065206642fe83c1010e3b8cb274087800a093c055802b012634d405081990bfa00d40438eed059a3d143408c4a849f0f0412c85ef2c9d021e1e080870066028401a83c5049e10c413585d7187e0c941668eea84b306642fe8ee28333091c0cc424f8782021c0508035078a0cfc1358c528333093c12c84691ca600f415d8e1d1176024c69a8ef9066e0ca47748f232c86066477d85c3097e571c5368de8857711a4154c44b1e1d093e12c802b055238741278f1f060a11a42228f151e0e1e2c2b9424f88d20964154802b049d0aa601585ef0782593c01a825d0656105212ccf1b048f0f0410842078056024a0d7c3d700b60c8a00fc4f5003d02462de86a7005e06bc13f943d0ece1d9444080911105081601e84bf035d007e2628569003e2262048c4650b5e085c4299651033a55ac3538113048e12fc01e83d7040e0e5c30e88e700ae08142ef83ea80af015c04887ee840f1bfc1de81550226091c01e83d710d221b4433885d121e07d44798f3b2d1256ec2ef86770c320b3c33342058e1e245cb4441af857a079a0c9c25f032502fe20f859504b2372c2058505017d060e2fd947b083d00461f984cd282e003c0088206821b170445e88b3107624041c78256812f06bc00283a480630d6c19c8205087e370c0258fa325be135c20c932f081a00c489381d301862c42018c2bb20924adc02d803104820f6c1469279080e20d441e87f1080647ec04b82a90fde0e3408681130306497c2758317267e0d2c8ea42bb84a20aea203c8e30142490a15dc2bb0807027499e438f8c8e45fa1adc205087e4b6a19cc205087e4b6c19c8205088610fc94e4339840a10fca1b9190840b4b04102843f2596272c19c84d71f7a097c821918d051248e219cc43f2ce24b2a102c205089a182a102c3392189041e102810683c708840f142c78fce4c6a0a6c14d023b15ec08e41f7845215ec5b38033058d06d61c781b48387070c39e410783ee041a15bc22d056d0ab60f291f88447088c9b842718cd2001435c802084cf17243149353000a1a3c00080210aee107444b8022817b0d6c24280bc841f09c4242847b184507f60b7873f032907ce2e995b08307043408a93a925a9014e8958053226a060c224911c80a7014c329878b225d060e20b818283a34d5c0f94183830610647f74183a2120a5c89940538306447420b80530d2d060e0299135089244aa029d10900a63fbc14b8293226605bc88b4053a21200b60c18014805702ac016802b066a3922015c2510ab6014c015402d805a00cc0e8852103f900b6016820f03a207f620383c12c9e1efca4f95cb055900b63d781fd078a0f0420c858b03a6099c28f802d293e0e2c48f84031d2d101e3df87af0d360c1601a825d078a0f0420e8417060a008a201c035078a0f040198277123e37b21fcc6290d750e96b8d9728872311641cd438388e20f0c239437d896248fa1b4c16706150d9e01982ee85af0b5c24284fc82cf50541d981672aaa097c0028edf1095083e12f820e82cf00140b343638b861b520a7c005029d059e28c819482732fc46c1813902cd076e31481da84271ec43d481bd0425060e01997150a7a46fa00dc78509b21aec7408f890c4a3b442e88183003505760ae8f3483172cf41b881268307189c39140c38066062c0c180c284ff12fc24d425b8e1216b211bd6710f160f720c9c19307010846030971482df001420b802081cf039ca3340f5844a03d2081cfe9020609dc8774123800a048a0a0d157104646a2037c23704b500de01b8be500de14845ad40378af610ec0a08be700de2d6c01b853d17b500de0378b5b00662b8c113803717d65344472887d1cfa168a01bc14117ce01bc5ad816f006e0df45ed403782de01bc5ad803315c653241d288d906e2233401b8be882df01bc5ad803315c62f5c1d78bdb06c60e920a0c14102de2fa40378b5b00662b8c11396c111ca21f430d83af17b505065f5816f17d201bc5ad803315c6089cb6088df11f219d42618641028105be037845c806f01bc5ad80370f8214743ab875517be2f645f1893102dd01be1088be700de2f941b38beb0f92088c13f8bdb03c621ec47081ee84ff08445f3806f17ca0d9c5f5839106d22fa41b38beb00de09fc5f2436984222f9c1b38beb00de0e0c5f242fd83d652d2108c40317d20bf42018be900de10ec0028ae317ca0d9c5f587c9044605c40ab858511b2219403d84072e7a2f6c1b0836917ae0e845ec80370fc208444d38015034a11bc575805d0be20c0c30683f926962f8a201c06f087600145718be506ce2fac2018be102ae01ec1ba973c880701bc21d84030e262f5c0028ae300de5ba45f24403880601bc21d8bdb00de59bc5f24403806e0f043f480ef0e8614141b38beb00de2f94111931917bd0d9e0378be506ce2b8c20183af17b6101e1b783a4880701bc21d436780de2f940028be70fa6088c21d858511ca21f41d781e317b50bf62888be083c70bf41b783ce8377088437e8373281101be0dd8ae300de142c5f0851717be147c5f4858d17b61fac11e81bb15c6087c37e807b06ea51dc409881b11862454ac2977509222fac45f8be28377147c5f48bd50a162f8401b800517ce19843e681e30c060dd40dd96e707ea244c04c88f917ba11f434541e3800a5e645f341cd86c223ea0b7c51517c1)) (q (ReplayFast.packedGroup 6 0x18a40cd88f11a2a10ac32981bb0ad60284293813b191e334c11c823f0ca600cc04783b31625023e25f84b9033e3954737877f05b2023c15d41b5815e194c0cd81bb08ce06d429341bb82ce540a0dac19b006610ac0da84b9097e134422d8cd50a5506d6aa784a5085a222c440889d117210ac0cd80331f06116c2688cd504fe14aa0cfc4bf1ce9066e39680af8a52066c3f382d90d365054250827309820a240578500833714a405080050ad65c0a0bcc5710ade2e7a0a8c4851731013e07282b7009d050e25693a90a9a57a200cc24f0bea0062095d035205e11347ed411b9c3612b2080c3450f8a323201dc03b23d6095a049c19b02022e2408d809306de3332049c3af023633bc049836107a6067c67440938236025458a81cd19d204ac5fa809319b60354aa0412b86c20b0a049c66d0126184ca62411b812a2c5408d8ce9090e046c6748093012a2c540808b89043e1444672857f11ba205c03d94768237147c04941178bf604b2080c5230127025458a8093043e089c0da8b88812704046668117012614f45c440fb8822105c05f84148127024c04a8b150236339403d812b28ee204c40c885b0cae050c67783b317ea03ec6214143812a2c5467681710f8a54342fe8015012a2c5403d8101199a024c676902f06ee0ca46598fdf04ba55a2095c117025633a408d8ce5012633b404a8b1500f6118c1fa817919b6050c20b80bf083a008c01082c68287045c0bc8cdb0cda0404a628ccc82575e4408dc095162a04ac46e881700f6046a095cced0a1633a404a8b15090e5a9208dc50b19d2046c0498ced012a2c543e7955f03d6066ca5a411b82e2045c0808ccd0fd2024c6768095162a142c674955f14ee120c0a88cb319b61c4c336840102362c3c0e1812b06be02fca624101812633b404a8b15078e08943e8814319d214845c48971079e01ec43b881728ee04020bcc09508fe2c520a1c1430126496a0a1c095090e2c52049c361022e33b404a814317120dcc66688fb05860ebc62180c70126159c0509090828733b40a183711999050e29e811799da050c6668371028602546668ced19d62c540bc8ce90c0633ac0a18ccd012a2c542ac8877121e33b43e68116836b1484674414399d633b43e68142833f33ac04a8b1518865174a82419b8142310a0a1c095162a0eb45fa83af0742310c10c8cef198202d43219496822f5b9c080c50b19c90256621809b02020254674810101361214002955129f102563ea825f000a55441e380330a3e041426580ab022e0ecc09d850b012a51947368877033e243c6c897491b09045e12f823b020a0014329804180820422080c00519d5037e36981428137026c67686b11999026e01985bf199a0dd40028ceb0c061f3411c8033002a0ebc67780df013633a41e981c706ee0e8466d8cb3198215c432f969881bf0ebc67780050c8233aa04dc00519d6180c1d88cdb01ca0b6a04ac51f04be02540e38c1c812b2fd40028c290cbe15c40198b631826088461587d106e60ee44e189c101be0bac0e4887710f621cc40b88c710ba243c9ba870505aa0404602809b0dfa06ec0ab96e72b0a2664a3b88eb0b6e1a8c7018117005e188404a951082030a6c06f857102aa1bfc83c8e0311d60c0c0da819b0e860e7c605409b984a097477983611856304c0e4887911f2026c0804193968a36520c3c187070100ae0158192858b00acb6c40c38056030a00dc02b0035031601580c4811f00ac04741cf8056073a0e1c02b038501ae015806a857b00ac2cd407f805601fa15bc02b056d0aee015876c855300ac39742a780561232141c02b0ed509ee015862a830f00ac0c34279805620420a1c02b02850956015825484d700acb0e41ff805607fa077c02b01dd087610e964526de514212cd3a90056232c12a424f8bf649bc04c424780560b12115c02b0e55069e015822b034d081e9a886c50df60a9a0ccc3ad006d05fe8728fec825b04b400a841b025a106419b817f03320c7c016812d002a05c427f921f242243ec2d7920683c7144c25841c5805618d2016c02d02590666168812c82ff09d4096c19902fe4abc0e28295025907160bf92af202209ec096419982fe4abc149812c82ff4abc0bf812d05320a048da417fa55e401c8128283025b0ca40e240fd898a1e7a070c2af070502fe3368320813700146148c2b0c0600cc5b183750f9a304c0f18877121e5b9c612809b0a16309a04dc005090a30a2049c42f065e00da030c329066a0924024868d0406082418f812d10164dfc18f83350092010407180fd01ca038410482030066024c065809b00c20c0460c409b849200cc9c380be81270c7c10481fb060d010604980410092038c07e80e501c2082410180cb049200cc2ca85db0b9e107c2058511066a02fa049c31f00830014049804122aa0f0c070839d010f00ac043409381c203f4071804110724aba020c0fd079601042358291012607ec632859f05f2028407280e122ca10fc21b915c812703f49578041805603f41e582f90142039407081fb040600140358041012609dc0bf91648083028402040938056019421b8b87010f0b142694035a49a0b7a015c247010e3bec1948e8d006a00ac13c8f1a810f021c78d802b882e00aa043c283006900ae01a81990056026c01584690652021c1548e1c810f02ac103402b849e) (q (ReplayFast.packedGroup 6 0xf7c9bd8bf90136001409680311dc2319204dc04b0135031626b95d72c0d030e025806704762fe429682db0a2e142c977811b0b3a129c346403182be07c401840ab8472026e1d9827a80d70d2c0b240678096019c06381cb0389019e20b806725de1654b4a812c80cf062420b8505009603141a7812c80a70acc21882630b4900b60da843106da169415282b280534434016910b082e00b4014910a805b00b42249114805b112c82b8237222100a601484191fcd00a6889829121ba50dc888401b842206940148675237e006c0148211014200cc01687df1a5e0b9c626860306ea028462789d718920eb41d08037187a128c0ce8557034619fc2de82072c0900b6019801b005208440508d2f005a09741738c49189a1cc40e4402d806600a400a82110472006c16c80a105ce00b4624832902ee3104240806e8037006c0148675237e00cc697401b8a2e014c01482ff042219d40508067068e06f4365801a80cf05c400a802905ce0254033806b04220f4c014832b061605fca0a867c80d708441e9823d06520cac296806b0375014e01482e70cea08441e380530a2e026c0de405384220f4c033832d00a6084419583d280cf08440508137033100a610883a1014200a401b83ad042100a605581b7018e02ac10881a50142070c29e802900ce2df45688b6f0f7a2de2033c0a10156070c01482110fd20b640338afb160a0ebc58595a107c9019e033837500f6030c10887e905b21a6c0b786988187084429e8015016e3f6a033c211034a0284b7f4029842214f4033802901425c02033c3d3058e05bca1d402984220f4c3f48329047a14f4050815515ee2bec014819d0a2e028457b83bf042e0d8400a82d916020cac09b80c302fe06ec0ab947b00d6225c10985fb1606019c08385e682ab085c10883d306c20284172807b188230f406a83bb033a011c0aa81c986ee30ea0e1c0ab237d011e0238fc8815700cc00a8105014200140e18ca3015608441e980a1000a00cc5bd821718d606741dd823905b60334047815506ee31720e1c0a1000a31ac10882390af60c2c05581c305b6039404b41c38142001410e91a683670284b5341a5871200540d2812d036608041c2805c836706941c4801503660dfc57583252c65069616c873f034a1f949b081fb223500c6018957c834b0e140d241bd81425a7a0d2c1a5071200543f2967707a658cc1438613025106961c480152aee0e140d28239272a080401191be837704347f082731fc505fe1ec817e800f1f9c0028001000e1a5a0dac3592b9e32c20cdc4d90245023ea7d808e830f05bc07d4179816e2d820a4d24302870a648104125994653e463d411985fe122c3e7807b06ea0bf4aab410d851209f486b40fda9160052073c1bd04d9036e2e0811300750246109812c8007000c04840c38006544a057c0032b55029e001882e8147000c414408f800620aa036c00303e9011e00187f8807f494491384492481007e00f8629000a00fc21b80a70146061a01fc62907263e246da826d0259007e0f9862907263e2420f8005004201b4011400f8c520014000864b0f16007c16c866d0c7a10cc5c380a726d2279c00794172ab1007e3bb869b082e099a00dc3af161500461a5864e8007004420880030845004600d80110376128200dc5010006104c2114011866e0042001c08f0006011c008852708b6006c2cb85d108f2110c233890709a1006e0478527003e097c023801109a2006c23c803f0399006e000801a807f075c023401f8022000c22d84c90d66023c29383f5008e140420f81790e6a223caf2889b007e11e42218467013e1344299801f1d9d00fe008877b0ee607fc133824d08ce10b42524003811e149c00184bb015e030c01f40af8a56004419384a88007000c44087f1015d000e2b6856f0186126424b80030b1e0fb2061c8b50fe602be06d80af083a13b2023c49303360044227847909a211141fc8466807f1ab408c849e803f13dc3be82bc802306d4215849309a2004400f845b007e149c25f852b0073011c0e98038807f10ac0da849309a2004400f845b096e4bbca8a81c28073030c66a401f896e12e425e85270a56012c0e980c31621004626881b5092610ac00f85270096004422d8f83116e226c20181d7094a10b4b1a8466802313440da8493003e149c02585710ada15bc2b58011099a05242ce80391ada363c6c384ab01cd00e600f852709a206d424984cd0ae215bc01c850b1ad500e6266932f0a16046c9d481430a6a049411d826a803f1344215803908f206d424981c9094200fc22d801f03ae110c23389070b4e57a407e401f8886119c299937b003e0f7a01fc03f021a3e0a0e4c1b50926134401c81c908f10736221944f08cd072602484430a5e119a0e1c4a10b9a13b420c8dc083770a4427641b5807211e4227819b8a4e023e2688417083250dc27685010522128201cc42b011e06d429384930072108422d844508ce18a40cd852b09a214cc132801f086613a49e3823e833f545c1c986090fb60fa43478254833700e4210845b088a119c13f84bf11021fc40cf84ed083a10440cd419f8072067c211801f09a106d6215856d082e106420684ed0a02108c06d88911172552c295829103d21284405845a833f079c99c80da8337108c057c1790a01023e057819b0ca6059c29481b5015e) (ReplayFast.packedGroup 6 0x456169840106120b12089c50b0a2232a497b8ca2821700dc08a8cab021631ec0898c5d06ca0484b5a8c90824359ec2818ca28227044c654811502162b6c1da4113822a32ac01b801b021631eca69887b11c20e8c49981131945042e08583d302160454655803706ee0e1462e8ca90626044a085c115195600dc65187c9024232442838ca90746237440b885d121e042c1bb8122821704546558ca3006e0484648850719520e8c46c886511ba243c42e88170f92042c091cc5d2ad21bfc3388a768217042c9984121806e04546558217044604dc08dc8db26da4f940834115806e046c08a850d194604842838c908243006ca1190f106c20d94635970d18b9046e08d8ca3022632a401b83af0ee231ea08dcca9006e006c21288e510fa4bec08ac3af18f5044e2818c90821b1484651410b86060c34ac88c6a820f0e84635410185320a141a440fd8066059c58940f58f920ab4aa040f18062107a070c489001103267f982970516400a045c16b0685012e3ea804a808704349b9403581c2022c00d8043083a097c20c841304ea0054004818f0a461484042851b0a2600d417481710676054c25880f5019203c4000837101fa064a064c001019203f618782aa81eb054c699829f01e343ec9088ff1242d03860218275002a14f41c484e30f021ad4770801509c61ea4070826f05bd0386a4280fc811700542e885230a36022a066c0330715029e150964503ca1bbc46d404180820412051c65703d9022e3c3810a810703a4096407d8c12020a007c6290caa19443c0800e80df1124817406d8e6a22c201ec7d10f9a31ea01ccafd091231ea017c0cd00d9004e00d8009a48200240098039005e00f40098417041618a40cf403d80120cd4004802f082e00f4810801322be0c6c66a819101e1002601784172446002425b801321fe490425f8de5248d00be921803d005d0026037800921fe0cd4080406f80120cac87f4009807a40840048175242a0ca401e9021001205d490a807d0e7e004c20b922300de022c92380f5007a4084922800306324822045c5f10496132435988b103ba172c01283e9024101f601e9021001205d490a924306520a448af402f811608ba004c03d204200bc070880d001204fc089920906320bd2004c0e1101a00f4810802f00120c9409f81132411002601e9021005e491c08a81071112200444087f10116490c2e7888704921044917805b00fa0ca40099247244616bc90486bf007a4084208922f00b6170c1eb80e1101a23d4017848f1e1a485434f8281027a0024088810f236208642f885b10c2e028c1b193a710621f1438b871b279603ec08d83fb01aa02dc053411b891e13ac27883f70962145c461851b11b216145d940a380b6164435083ff07fa13c406a88c70145045601e8329082e052490a40e1822a221401e902122be046c14880e0823710249114115910a00f4810802f066e491c0838329242a0a64070410783ce488a07ac2332745007640180d88027041c87f80f5003a00f40098162820f0cac07a8101a2be00f40d040f591ee007407a8013882e004a07ac03d0116490a00ec03d01ea0ccc87f832902c6105c00e40f5807a0cdc17a40e1882e490a01ec2750832485416890ff24461074921803d24120384923871d2cad038620e8337057d00f620e82bf007a0c94923403da4460b4487f841d248616e401e92150e3a00540b883e10a36144c1be408b8652050c90a401d865a004e911923f0976045420e90210bfa00f492385c30d4a0384194915f0482004c2cb85c9082248bca9b904d035e15e413b82dd01160ac41cc92088027491c91f841d2042488c2e1801d01c20ca48af83610d4a12ec08a85fd00264134689827700f601bc16e93cb24120404002812306962c8a070d223247e12ec08a90210d3e485200ec7170e7e007490a40cb8b56167432840b9816e02e401b402d8066001401640c58cbe19846208ccb087a3372061c25f029e1004664409b83ee009c60b406b8a42364a02ac4871b25012e3e887cb1b71004603584d7098e103420b83f107de00449e38b0f0cda080c025815d0d2d012e6da8005000217cc39c81d11f124402008c40d098e135c0358417009601ac20b8697081a00c426e84c709ae006c03584170a2e146428d809b07de030c3ed9395000a000402a812d092a16a417780110d81030e79a8639000a2cf40008e810caa18f430b93950186531409340c3812e103c3e885e5079a4f1443d880701865c8406980b921020b2c07a90d32166433c85c82450b8a1a9402d85e10721030e59c8b5709f62d42055d091088248da04dc3ef0d2e379c3ed8017a8c6532c00b875701ce04b2035c40d011a145c094809b0062137426384df07e20fbc00082f101c22c64035847704060c7c130406b82520004035409b83b6450c238408d80621064082406b863e1502025c6970b5214fc2a18203278e1baa018c419009600c42ed80ca80c3018408440318062105c02e406780960ecc11d88408063019c018823b0096105c29682db065604b41258c6504f21a342ca944500d500c604684d70a72012c033808d17f202ac018875509ae00cc02f822b071614943898282811b0ca420b83e702be07c404684e48063030c06280670652105c20680310472019c20684170652030c06283df000a0f541e8815e8063)))) (q (q (ReplayFast.packedGroup 6 0x21e68d83790106365c0228d990f8a01b46148021168635344ce94d310f620940438e6d0302079409791d300aa01c408f408780da30a401080b7168501160418087075e35344ce8d9706e2011429091c71b25021e0108bbb001a0ebc6a640838a3e01e602a8d9900da30a40108b43009e364c03a8d4d01421f5c919887b104a0ea4b678d3880eb01541d78d98802f00845a18d4d035221ec403806d1852086416481e5002d01560368c29009e00845a18d9300aa029a036c06d00ea2eea036c3ad00da353203ac075075a353203ac5211b2600845a191930e0101b6010800c80ab008402a8b42808b00845a1848700d500866488021045a01b2010c03317760114010836f1a9900860278c29012a0ebc6cc84e7004201a2022c095185201d46c9804f00f234e402283a11a9901e614e8aa92d9e06743c7879a80eb01146a68033177630a410b8095077e2a7454f850b0a3e36246cb8157009e02ec041947702f601e403a8131074234e414e819d28a2023c410881d01ae231c432800b2b0a524445e8e670939020e40a936d28a201a61d08d38808b00cc5dd80451b120f1c6148217133a0f2443b887b121e23849f48d930a3e365c3e8825f00d25b9c1fa85fd01e20412022c50b2cf6364a010c29d2b12077c044400d804200346148b4300f60dbc17d8225076652b46cc4021968601ec1b781eb02ae3624010850b1b2500365a180b7001900862438230801b0dbc5a182fb044a028c5a182fb044a00340494017816e57ba006c0d305c1001e00b8045001a0084a8f84170ba6001a006c045002e008420b85d3001a001e3c58006801b011400b8021299a07e4290851f07161f9c28b8417092a16a43e380e7001a021a022c021006a105c00d8329266e057a00bc017002500ae15a815e802f07f400c8021002e19bc015811701e1005e00b80210ba6020c022800f076604b4074808a810700840088086802f00842e98019001e005c0418128802f006401085d3001e031c00d832901321eac3368271012e1e2c0968017249a02441064099892a003ca6282a91bce052c2b180aa811700840f9801b0ba60ca404b8de7041a022c0544091888247dc15c918a8117008400d82b90ba60024007844123c9021e9fa802080fb03745b0406d8066005400c804080d308840a28e8880cb009420b809101620c6c208806507be01a42a78519017e10740e38bf900121524296826b04720b1404f853701160b5c60c82a3055e0d72034c025082e024420e8065038e104404c8bf90a5a0b1402f856680cb105c05e8025882e009411a803e804b0094002841d020a002420b80190a924da45938065010d009620b8025266e01a4000807d0c5208dc10540258012105c2a4831b26d205f49bd85a7004a04a428b854b00da166407f40258012105c2a4882706362c9c12393690b4e165c9bd809f02fa176434c81cf0fd2062c60c819b080a00942cc40bf882e00cc05ec091016259c418d40b1830e4cda048c03f01b2061c9a9408b8bb2184c20880fb278e022c98d82090fd21f1c1c5408b8bf602fa010c0190041016e28d81e280a73f8425f9004805b134c04840198032001410d4019800a194c1b4805b0116001406580190db208fc329878b0fb24c040168629100a1f7c1b383351f7a06ac4ce94151d9500b600286530766097c00286531dbe032c00c805b0116096c06f85d5020a08fc07e83b70181006604580050ca61f7c11f878b04a600cc292805b0186006405e870b07662fc41108097041e1dc409c40198116001432987df0f16094c0168019047e00cc292805b01860ecc1538b67018a1c4c0299276805b0014329808b0fbe1e2c12980330a4a02841d982a70e2600b490c408b88a20f741b483dd0f16094c01982a701161c441c5408b87ba017c3bb822a80b70f7402f805b048e1ec4154405b800a065202bc0ed051e0a347ee404f809e147c00c404f81e6015c651808b009e2dec09b8217075e0e846558c6b26e24dbc9f2401981e6015c0278b7b026e085c00c8c99003632a42c68c7b00b6328c08d858080b732a40278b7b0036015c00c8c990b1a31ec37e80f3026e085c0ab805b02f6206c48a9775234d016e027977316f5015e0278b7b00ae594c1ba8ca880af324428b804f16f603cc10b80191932055c4ff89fb1946022c07a8cab086a1f24afd88dd11b2236c09a8131102e2194481947700b6041c1dd874703465644a67819d264e4d04ad980571201016e10b843511ba205ca3b88db113e2364466890f118e57ec09881350f921bf41f186c50d925614acd96e700b6178408586e3117a22d445c800b0fe622142c980b107fa0fb4214847b08a5042e9cd8849084e0e6a07acca3075e022a079c03701e603d4654801b278a3aba07ac037003232640278b7b003603d4651819918f6163493140f5aeee013c5bd801b0df2239443e92fb01e70eb463d408b98f6006c9e2404f821a013c01982f2809f148400d8125033200cc583801b0a42328c02780f51955013e1d7801b02490066bbc850b00320bc42858ca30a2232a400d84ef18f60eb408540198a22142c08583a704be044c079811501ca013c00c808a81e7317465480f31945045628580968227044c63d85111952142c651810b003605b409096a511b24dd408a8c8518961c1412e86048243042c285816d012e) (q (ReplayFast.packedGroup 6 0x6c007804080ab3064010c011000e0082027c055009d00e602a803880970154025407d80aa01f2055c055038102a602a81b2814f015426a40a580aa32d2033c05500cd028e02a8d5e813b01545e9409b80aa359a02dc0551b550046008800f008d004602d84170062004420c820c813319e402340119f7a0044004408d80aa5982045c055011a2eb200ec01b082e0264045801c8133010418d405b889a0022023c047204e0b4402d4047808e0cd402d4047813201c4023405b80b6026c010c0210635016e04d832900b6105c023409b80b6409c90e829924aa026620b809880b7005420c922b220e065c20e925505ee05cc02d8f8124b1016e00a81710b5e483c7f8805b2495026618d806d007d01be34a801b00de025e03a807b0629024606880f880a7014c011406f80de40ac0078031025501be0379035012240c204ad38f09e1023e3018083a64a5b043ce833c804f122c37e84f303d6009a01ac083006a025a01ec6750079007e00f808e80ff5bb4019402b83120de41948017005601fc134812c811b19045d4402789162d243784025804e07dc012808c808306c40114033804602541d9801b00c21e2c04c80330f160ecc030801b003e424405c8041090a0022019c3b30036007c04d803301c230e204dc78b0766018404a801b013302ec84840958036007c041800881274bf40f281d48123007c99b4035806a03ec00d84170042007c18d4025844a00ca010c01b00c200c40eb80248007000c010408f80061cb201cc00300710236001809a800300040d3408b80060d52044c0030299021e001811c8107000c178407d80060c4203cc00309c101d60018544804f000c013406d800659c2033c0032a99018600180c680bf000c580405180062c2a026c00315a101160018afc8087000c584404180062bc2019c00315dd00b60018b2c8033000c597400d80062d3a002c00316690006000800380c2000c00d80070616075c026400380c200cc006801906520e2c185825f00061d8c02f801b2aaa00141a8828328f600aa002c061065a0cac18c825f025a090c0a084170d4e0854102818c8007000c0028563011a0102002c00d076a000c00280190fda0184185814b0ec202740168b5d01dd00b600c830b00c200140168e648083006c0308025800e00fa00cc0610e7e0184185837b025a4bfc00c400d800608e403080070026097c03a400384be0414001825f00ce04ec03080070026071c9bd801b0a91000e12f823b001a018408480070082071c196832b00060c2c28b851f0a161fac002837700da0b0401283b704b1009612f8033000a013c08180a519260d34a298c56801b0034a2187a904761d3412f810901c62fe403080cd0f8e097c0288104801b097c006801308fa010c0e380450049010e12f830b01e20184019851f07160c6411d850b0212082407280e327de0d4a006c25f038e45a4002806104be145c196800d06560c2c001823b000e0d840188043035a060c09690ef004a14cc171407597f214b4020826b012d018600b806080db080c13c406180060d9a026c031007d01261b794008007000c12f8049272a1de4096404984be4dfc08240038006097c0828bf907660124194831f00be4cc41ab937f289a0bb49f7801984be03c2001c25f020a006c00c80610652000c19b8335063e4dfc096825f17f24e54026806d08ea1de2036c0130066001427e86950cf2190c882925724522b7436b40038652023418f801900360cdc19a8029243a14c412f801b243e481c80e80032421018600c825f04720184185406b994a0dc463c40698a42005202bc5a100f9015600b8035803e1a5a011c653003f004c0118007006a007c02a80111f7a017200fc01f0036009200fc0230cda2c3c0c3869b0fb6007a011c40d000e17ec209802280ab00d420f40538f1606e2021c04300a60154139827704ea407a02ac04304e614c2029c04304e609dc12e853104ea50c4121404380aa09d4029825d25da09d4029827d22ce09d4029825d097e010a02ad16b0051014e0298ff880a317eca3d80f0809b412c02683292439013602692550532409a026c29505264142023c0c92af900f63ea803d18f9011605097a2801f00c420c8047009a014420b8007008a05a40078441205a3fec1479042809b015420c800700223ef420b804c80ab011c20c9046808f4e5400380310832105c02281690062011c02a84170882003c14c918c801f174c0074055800e41848b8844122e645bc3c581f2808f105c00382510ac9011602b8340804308941148b04802f006c032400d80da30a40108b430106365c0228d990f8a01ac37f836b00aa36240ad80471a9a267400694d310ee21ec42e890f104a549464880b5002e2fec0c08077020239e4390404780aa36240418d97008a36640108b4300da30a454e80751776011c03440758a4201e202ac0451b32015403a850f177501d62858021001a01d46a6406b808a36640418d9700da30a40108b43153a346c0358bbb001a35341bb83a11a7206743a380471b124cc4181839510da23841d183d31b25011e0ce83bb06ea01ec3e282190dfa055ca3b950d08c6439c02388130bfe180436280d101aa2194057839b0c3e533a035c021168601b46148087192202d40368c29074234e40ce80831b2e00845a18219037e4db446d858100d5) (ReplayFast.packedGroup 5 0xcc490680db22c5000600d8147220a003c008804f007a002c2908003079e21ec019804702e206dc1dc8059065200ac8b180850102061401d80010222043c017400f802200b434a400b801e01f400880450082008c00583b3004a003c00d80270a4615fc46f865701f2006407b4027804601041d98025001e00440f2857f11b64db4ad28036803301ec0bc400f8082003a005c0410016003e0088c788017012c008800b00ca0464022400b80ca002c00880448017089c02582ff0c06003c00c806103de076444a88dd11b6237c31f863b0f3a1974463936d0cae00e401380b3016e02b401a871f005a304c4db89bb0d8e144c4198c1502b2002a016c031005900d6113804b05fe180c0308082804f012c30182ff044e0184041804b05fe3b94038800f00320184013802d8022058438a40278c060bfc38f87d3005a180c44a865d05fe584c11389b718261b1c289839b004e3052016c1d503ca5822007c04b0fa60064030804101122eac021898f015226442df85830c06237c992871f0cae196c32e86c70d961b3401c8833175a0ecc5b0800f168e02dc0678077012604cc005401980ca146c0258041005a00645d38ba30a0a3552016c0650082146c044804b00c200d4301837502322184282802c806b019402586030a36010c0ec85050a36022c025863b0c7e2644054898f0086010403280a50c0602240308ba50b06054401a871f0dfa237446f865d0766015c4638657001e2d1c05b803903d6033c03b809501250186020806100fa028a030c07d0082122400c40418012008e011801b008100d62458087011e2eaa009c0350025017e30180a680ab013c6568119194d0136026804a80a7190400d8046809b010c244801280870044026403980e60242007c0b703a90026008804f0766018401c800700fe003c02980090912148428f80788013084400440398a420ecc02a8555075e004401b8013009e00e4244805f009a1dc428f804280ab547c10883b300a901960088c7c80970044027403f8d020262018c01300d200d4008c04b0046004403680110062028401f405b9fca0a64882401181420042025c04b0766028402ac0610023004418d404b8766028400780610361010602380ab0119003600b8062800b147c02083b30046011c002800d014d001602083b3075a026c0708004801b019428583b300aa147c020804b04420dcc1e78877102e51dc00680e100b5019602083b30046011c290809d0c8a2dfa02ac0410022147c02083b30046011c2858009007e145c18d855d089215340e9809f087243f42d38ea5095a019491692252452078402a4041875a0ecc64e401f803e))) (q (ReplayFast.packedGroup 3 0x5601880330022013c00d801d002a00fc010805d06c20e1c30180ea804300440278033007e006c14c8096803f016c0144015802a458a00ecff5002b005c128800f00620172007c01b0041003600d833500620074010805c800b014403d8b7e8003004400d804f076600040068007008e00143208b7f00aa0142002c01b001a001c0238011009e1904002400d8002003c008800d003e0014029804e801b006c00a8011009e00cc006806e8003005c007801b0022013c01e800b0a42000c1e780330002006603185dd01d5000600d8011009e148401980470766017c00d85210066011c0a38171036e00448828001063a) (q (ReplayFast.packedGroup 2 0xc400080070652011c00e852100120044027864100090006001852100620034008804f0036007c28f80010d2a145c90d86030755000e00a8329001600440018033009e006c010802300323402011c0110016006c035837100ce53e2010c523002a0ca4018804d00660044027800b003601241b7806300e9) (ReplayFast.packedGroup 0 0x7800307a60002001c0110025000600b801b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36892 : (runProg 6 (evenMask 217) (s36892,get4 s36892 0) p36892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h46 h84 h86 h87 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z6761,(R u1 Z3 1)⟩,⟨(R u79 Z747 79),(R Z4304 u86 86),(R Z7484 u46 46),(R u79 Z747 79)⟩,⟨(R u100 Z1796 100),(R Z5101 u87 87),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u20 Z2662 20),Z6008,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u100 Z176 100),Z3632,(R Z6942 u46 46),(R u100 Z176 100)⟩,⟨(R u20 Z978 20),Z4552,(R Z7682 u46 46),(R u20 Z978 20)⟩,⟨Z2038,(R Z5390 u86 86),Z2038,Z2038⟩,⟨Z2878,Z6164,Z2878,Z2878⟩⟩,⟨⟨(R Z400 u88 88),Z3842,(R Z7089 u88 88),(R Z400 u88 88)⟩,⟨Z1202,(R Z4792 u86 86),Z1202,Z1202⟩,⟨Z2241,(R Z5505 u87 87),Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R Z6363 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4060 u86 86),(R Z7253 u46 46),(R Z591 u44 44)⟩,⟨Z1430,(R Z4953 u87 87),Z1430,Z1430⟩,⟨(R (R Z2477 u44 44) u46 46),Z5834,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u94 Z3218 94),Z6596,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R (R Z6799 u88 88) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R Z4348 u87 87),(R Z7523 u88 88),(R u15 Z764 15)⟩,⟨Z1871,Z5168,Z1871,Z1871⟩,⟨(R u49 Z2718 49),(R Z6048 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z6979,(R u65 Z232 65)⟩,⟨Z1031,Z4664,(R Z7753 u104 104),Z1031⟩,⟨Z2110,(R Z5410 u86 86),Z2110,Z2110⟩,⟨(R u49 Z2914 49),Z6199,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,Z7146,(R u65 Z441 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4812 u87 87),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5639,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3093,(R Z6395 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z631 15),Z4112,Z7291,(R u15 Z631 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z4995,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2531 113),Z5856,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3243 63),(R (R Z6640 u46 46) u104 104),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,(R Z6856 u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4444,(R (R (R Z7548 u46 46) u88 88) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1928 38),(R (R Z5319 u86 86) u87 87),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2767 38),Z6095,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3710,(R Z7016 u104 104),(R Z294 u86 86)⟩,⟨Z1089,Z4714,(R Z7800 u104 104),Z1089⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5447 u87 87),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2961,Z6228,Z2961,Z2961⟩⟩,⟨⟨(R Z484 u26 26),Z3931,(R Z7181 u104 104),(R Z484 u26 26)⟩,⟨Z1355,Z4885,Z1355,Z1355⟩,⟨Z2343,Z5725,Z2343,Z2343⟩,⟨Z3119,Z6456,Z3119,Z3119⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4161,Z7342,(R (R Z696 u30 30) u46 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5042,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z5887,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),(R Z6695 u46 46),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,Z6905,(R u65 Z116 65)⟩,⟨(R u20 Z924 20),Z4498,(R Z7629 u46 46),(R u20 Z924 20)⟩,⟨Z1996,(R Z5351 u86 86),Z1996,Z1996⟩,⟨(R u63 Z2815 63),Z6138,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,Z7047,(R u79 Z328 79)⟩,⟨Z1186,Z4749,(R Z7832 u104 104),Z1186⟩,⟨Z2179,(R Z5486 u87 87),Z2179,Z2179⟩,⟨(R u90 Z2998 90),Z6282,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z544 79),Z4004,(R (R Z7211 u46 46) u88 88),(R u79 Z544 79)⟩,⟨Z1394,Z4910,Z1394,Z1394⟩,⟨Z2397,Z5748,Z2397,Z2397⟩,⟨(R u127 Z3166 127),Z6548,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4268 u86 86),(R Z7399 u88 88),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z5963,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),Z6731,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3399,Z6767,(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R Z4312 u86 86),(R (R Z7494 u88 88) u104 104),(R u79 Z751 79)⟩,⟨Z1808,Z5125,Z1808,Z1808⟩,⟨(R u100 Z2679 100),Z6023,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z188 u84 84),Z3641,(R Z6947 u88 88),(R Z188 u84 84)⟩,⟨(R u20 Z982 20),Z4634,Z7733,(R u20 Z982 20)⟩,⟨(R u38 Z2046 38),(R Z5396 u86 86),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2883,Z6170,Z2883,Z2883⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3854,(R Z7094 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R Z4797 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2272 108),Z5591,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3051 127),(R Z6371 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4072,(R Z7265 u104 104),(R u108 Z601 108)⟩,⟨Z1439,(R Z4959 u87 87),Z1439,Z1439⟩,⟨(R u108 Z2493 108),Z5840,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u94 Z3222 94),(R Z6614 u46 46),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z6805 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R Z4356 u87 87),(R Z7528 u88 88),(R u15 Z768 15)⟩,⟨(R u38 Z1881 38),Z5175,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u113 Z2732 113),Z6064,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3686,(R Z6994 u104 104),(R u65 Z239 65)⟩,⟨Z1048,Z4678,(R Z7763 u46 46),Z1048⟩,⟨Z2121,(R Z5415 u86 86),Z2121,Z2121⟩,⟨(R u49 Z2926 49),Z6204,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R Z7156 u104 104),(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4851,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R Z2316 u46 46),Z5647,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3097 u44 44),Z6412,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4128 u86 86),(R Z7307 u88 88),(R u79 Z646 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5009,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2535 113),Z5860,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3249 127),(R Z6647 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,(R Z6866 u104 104),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4454,(R (R Z7553 u46 46) u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1936 38),(R (R Z5323 u86 86) u87 87),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2781,Z6102,Z2781,Z2781⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3722,(R Z7021 u104 104),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1100 u30 30),Z4724,Z7807,(R Z1100 u30 30)⟩,⟨(R u108 Z2165 108),(R Z5453 u87 87),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2976,Z6234,Z2976,Z2976⟩⟩,⟨⟨(R u90 Z499 90),Z3959,(R Z7188 u88 88),(R u90 Z499 90)⟩,⟨Z1366,Z4890,Z1366,Z1366⟩,⟨Z2375,Z5732,Z2375,Z2375⟩,⟨(R u63 Z3136 63),(R Z6478 u46 46),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4172,Z7359,(R u94 Z707 94)⟩,⟨(R Z1627 u30 30),Z5046,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2568 113),Z5915,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),Z6704,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R Z6913 u46 46),(R u65 Z127 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4512,Z7646,(R (R Z964 u84 84) u87 87)⟩,⟨Z2015,(R Z5359 u86 86),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R Z6143 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3767,Z7052,(R u79 Z344 79)⟩,⟨Z1190,Z4761,(R Z7851 u46 46),Z1190⟩,⟨Z2187,(R Z5490 u87 87),Z2187,Z2187⟩,⟨Z3005,(R Z6294 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z555 79),Z4024,Z7225,(R u79 Z555 79)⟩,⟨(R u20 Z1402 20),Z4919,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2401,Z5752,Z2401,Z2401⟩,⟨(R Z3198 u46 46),Z6559,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4284 u86 86),(R Z7408 u88 88),(R u15 Z734 15)⟩,⟨(R u38 Z1729 38),(R Z5086 u86 86),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2610 49),(R Z5974 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),Z6738,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,Z6776,(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z4324 u87 87),(R Z7502 u88 88),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5140,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 Z2687 100),Z6031,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3647,(R (R Z6955 u46 46) u88 88),(R u1 Z206 1)⟩,⟨(R u20 Z986 20),Z4648,(R Z7744 u46 46),(R u20 Z986 20)⟩,⟨Z2084,(R Z5400 u86 86),Z2084,Z2084⟩,⟨Z2896,(R Z6180 u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R Z7114 u46 46),(R u1 Z411 1)⟩,⟨(R u90 Z1265 90),(R Z4802 u87 87),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5605,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3062 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4079,(R Z7275 u104 104),(R u108 Z607 108)⟩,⟨Z1465,(R Z4964 u87 87),Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z5845,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),Z6620,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R Z6825 u46 46),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),(R Z4364 u87 87),(R Z7536 u88 88),(R u79 Z788 79)⟩,⟨Z1912,Z5180,Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R Z6075 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3696,Z7000,(R u38 Z256 38)⟩,⟨(R Z1075 u87 87),Z4692,Z7767,(R Z1075 u87 87)⟩,⟨Z2133,(R Z5432 u87 87),Z2133,Z2133⟩,⟨(R u113 Z2943 113),Z6211,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z460,Z3884,Z7170,Z460⟩,⟨(R u90 Z1329 90),Z4856,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2321,Z5659,Z2321,Z2321⟩,⟨(R u108 Z3107 108),Z6426,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4140,(R (R Z7313 u88 88) u104 104),(R u79 Z658 79)⟩,⟨(R u94 Z1542 94),Z5030,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2540 113),Z5864,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3253 127),Z6663,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3543,Z6881,(R u65 Z71 65)⟩,⟨Z864,Z4466,(R (R Z7562 u46 46) u88 88),Z864⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5340 u86 86),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6110,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3737,(R Z7032 u46 46),(R u15 Z305 15)⟩,⟨Z1150,(R Z4735 u86 86),Z7817,Z1150⟩,⟨Z2169,(R Z5459 u87 87),Z2169,Z2169⟩,⟨(R Z2987 u26 26),Z6254,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z512,Z3980,Z7199,Z512⟩,⟨Z1376,Z4894,Z1376,Z1376⟩,⟨Z2381,Z5737,Z2381,Z2381⟩,⟨(R u127 Z3151 127),Z6535,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4184,Z7374,(R u94 Z714 94)⟩,⟨(R u94 Z1644 94),Z5054,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2572 113),(R Z5939 u46 46),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),Z6712,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R Z6918 u88 88),Z141⟩,⟨(R Z969 u87 87),Z4530,Z7658,(R Z969 u87 87)⟩,⟨(R Z2024 u104 104),(R Z5365 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),Z6148,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z369,Z3793,Z7062,Z369⟩,⟨(R u20 Z1194 20),Z4765,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R Z2212 u44 44),(R Z5494 u87 87),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3009 90),(R Z6323 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z565,Z4034,(R Z7231 u104 104),Z565⟩,⟨(R u20 Z1412 20),(R Z4941 u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5821,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3203 u30 30) u46 46),Z6567,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4292 u86 86),(R Z7430 u46 46),(R u15 Z738 15)⟩,⟨(R u100 Z1753 100),(R Z5091 u87 87),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2624 113),Z5990,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,Z6748,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,Z6791,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R Z4340 u87 87),(R (R Z7508 u46 46) u88 88),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5145,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2701 49),Z6036,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3663,Z6972,(R u65 Z221 65)⟩,⟨(R u20 Z990 20),Z4658,(R Z7748 u104 104),(R u20 Z990 20)⟩,⟨Z2105,(R Z5405 u86 86),Z2105,Z2105⟩,⟨(R (R Z2909 u88 88) u104 104),Z6188,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,Z7129,(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4808 u87 87),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5634,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3073,(R (R Z6388 u46 46) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z612,Z4100,Z7282,Z612⟩,⟨(R u94 Z1478 94),Z4987,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2527 113),Z5851,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),(R Z6630 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R Z6841 u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4424,(R Z7543 u88 88),(R u79 Z792 79)⟩,⟨(R Z1922 u102 102),Z5187,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,(R Z6087 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u38 Z263 38),Z3703,(R Z7012 u46 46),(R u38 Z263 38)⟩,⟨Z1082,Z4704,(R Z7792 u46 46),Z1082⟩,⟨Z2144,(R Z5441 u87 87),Z2144,Z2144⟩,⟨(R u113 Z2953 113),(R Z6220 u46 46),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3902,(R Z7174 u88 88),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4879,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2330,Z5690,Z2330,Z2330⟩,⟨(R u108 Z3114 108),Z6443,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z692 u30 30),Z4146,(R Z7319 u88 88),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5038,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z5872,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),(R Z6690 u46 46),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,Z6891,(R u1 Z91 1)⟩,⟨(R u90 Z910 90),Z4484,(R Z7566 u88 88),(R u90 Z910 90)⟩,⟨Z1978,(R Z5346 u86 86),Z1978,Z1978⟩,⟨Z2806,Z6118,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),Z3758,Z7038,(R u15 Z315 15)⟩,⟨Z1155,Z4743,(R Z7822 u104 104),Z1155⟩,⟨(R u108 Z2174 108),(R Z5463 u87 87),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2992,(R Z6266 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z525 15),(R Z3992 u87 87),(R Z7203 u88 88),(R u15 Z525 15)⟩,⟨Z1389,Z4901,Z1389,Z1389⟩,⟨Z2390,Z5742,Z2390,Z2390⟩,⟨(R u127 Z3162 127),Z6540,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z719,(R (R Z4256 u86 86) u87 87),Z7387,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2576 113),Z5956,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3291 127),(R Z6717 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3617,Z6930,(R u20 Z155 20)⟩,⟨(R u20 Z974 20),Z4540,(R Z7670 u104 104),(R u20 Z974 20)⟩,⟨Z2029,(R Z5369 u86 86),Z2029,Z2029⟩,⟨Z2871,Z6158,Z2871,Z2871⟩⟩,⟨⟨Z378,Z3829,Z7081,Z378⟩,⟨Z1198,(R Z4786 u86 86),Z1198,Z1198⟩,⟨(R u108 Z2219 108),(R Z5499 u87 87),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3019 63),(R Z6350 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4046,Z7237,(R Z587 u44 44)⟩,⟨(R u90 Z1423 90),(R Z4948 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5827,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3213 94),(R Z6576 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4300 u86 86),Z7466,(R u79 Z743 79)⟩,⟨(R Z1786 u36 36),(R Z5097 u87 87),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),Z6000,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,Z6754,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3394,Z6762,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R Z4306 u86 86),(R Z7485 u46 46),(R u79 Z748 79)⟩,⟨(R u100 Z1797 100),Z5116,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u20 Z2665 20),(R Z6014 u46 46),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u100 Z180 100),Z3633,Z6943,(R u100 Z180 100)⟩,⟨(R u20 Z979 20),Z4624,(R Z7683 u46 46),(R u20 Z979 20)⟩,⟨Z2039,(R Z5393 u86 86),Z2039,Z2039⟩,⟨Z2880,Z6166,Z2880,Z2880⟩⟩,⟨⟨(R Z401 u104 104),Z3847,(R (R Z7091 u46 46) u88 88),(R Z401 u104 104)⟩,⟨Z1235,(R Z4793 u86 86),Z1235,Z1235⟩,⟨(R u108 Z2269 108),(R Z5506 u87 87),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3045 127),(R Z6364 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4062 u87 87),Z7254,(R u108 Z595 108)⟩,⟨(R u90 Z1432 90),(R Z4954 u87 87),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2478 u46 46),Z5835,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u94 Z3219 94),Z6599,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R (R Z6802 u46 46) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z4352 u87 87),(R (R Z7524 u88 88) u104 104),(R u15 Z765 15)⟩,⟨(R u38 Z1873 38),Z5169,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2719 49),Z6052,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,Z6980,(R u65 Z233 65)⟩,⟨Z1032,Z4668,(R Z7755 u46 46),Z1032⟩,⟨Z2112,(R Z5412 u86 86),Z2112,Z2112⟩,⟨(R u49 Z2917 49),Z6200,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7148 u46 46),(R u65 Z446 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4831,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5640,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3094 u44 44),(R Z6398 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4116,Z7292,(R u15 Z632 15)⟩,⟨(R u94 Z1529 94),Z5005,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2532 113),Z5857,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3244 63),(R Z6642 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,Z6860,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4448,(R (R Z7549 u88 88) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1930 38),(R (R Z5320 u86 86) u87 87),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2768,Z6096,Z2768,Z2768⟩⟩,⟨⟨(R Z295 u102 102),Z3716,(R (R Z7018 u46 46) u104 104),(R Z295 u102 102)⟩,⟨Z1092,Z4716,(R Z7801 u104 104),Z1092⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5450 u87 87),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2965,Z6230,Z2965,Z2965⟩⟩,⟨⟨(R Z485 u26 26),Z3950,Z7185,(R Z485 u26 26)⟩,⟨Z1356,Z4886,Z1356,Z1356⟩,⟨Z2344,Z5726,Z2344,Z2344⟩,⟨Z3124,Z6462,Z3124,Z3124⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4163,Z7354,(R (R Z697 u30 30) u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5043,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z5891,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,(R Z6696 u46 46),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z6907,(R u65 Z117 65)⟩,⟨(R u20 Z925 20),Z4500,Z7630,(R u20 Z925 20)⟩,⟨Z1998,(R Z5352 u86 86),Z1998,Z1998⟩,⟨(R u63 Z2820 63),Z6139,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R Z7049 u46 46),(R u79 Z331 79)⟩,⟨(R u20 Z1187 20),(R Z4752 u86 86),(R Z7838 u46 46),(R u20 Z1187 20)⟩,⟨Z2180,(R Z5487 u87 87),Z2180,Z2180⟩,⟨(R u90 Z3001 90),Z6286,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4006,(R Z7212 u88 88),(R u79 Z545 79)⟩,⟨(R u20 Z1399 20),Z4914,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2398 u102 102),Z5749,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3177,(R Z6555 u46 46),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R Z4270 u86 86),(R Z7401 u88 88),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5083 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z5964,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3296 127),Z6732,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z6769,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z4318 u87 87),(R (R Z7497 u46 46) u88 88),(R u79 Z752 79)⟩,⟨Z1817,Z5131,Z1817,Z1817⟩,⟨(R u100 Z2681 100),Z6024,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z194,Z3642,(R Z6949 u88 88),Z194⟩,⟨(R u20 Z983 20),Z4636,Z7740,(R u20 Z983 20)⟩,⟨Z2050,(R Z5397 u86 86),Z2050,Z2050⟩,⟨Z2884,Z6176,Z2884,Z2884⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3858,Z7108,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),(R Z4798 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5601,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3056 127),(R Z6372 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4074,(R Z7268 u46 46),(R u108 Z604 108)⟩,⟨(R Z1445 u84 84),(R Z4960 u87 87),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2504 u104 104),Z5841,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u94 Z3223 94),(R Z6615 u46 46),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z6819,Z35⟩,⟨(R u79 Z785 79),(R Z4358 u87 87),(R Z7529 u88 88),(R u79 Z785 79)⟩,⟨Z1886,Z5176,Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z6067,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3689,Z6995,Z247⟩,⟨(R (R Z1070 u86 86) u87 87),Z4680,(R Z7764 u46 46),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2122,(R Z5416 u86 86),Z2122,Z2122⟩,⟨(R u49 Z2929 49),(R Z6207 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R Z7157 u104 104),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4852,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2317 u46 46),Z5648,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u108 Z3100 108),(R Z6422 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4130 u87 87),(R Z7308 u88 88),(R u79 Z648 79)⟩,⟨(R u94 Z1536 94),Z5010,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2536 113),Z5861,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3250 127),(R Z6651 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3539,(R Z6867 u104 104),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4456,(R Z7555 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1937 38),(R (R Z5324 u86 86) u87 87),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2790,Z6103,Z2790,Z2790⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3724,(R Z7023 u46 46),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1102 u30 30),Z4728,(R Z7812 u46 46),(R Z1102 u30 30)⟩,⟨(R u108 Z2166 108),(R Z5456 u87 87),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2977,(R Z6238 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z501 90),Z3971,Z7190,(R u90 Z501 90)⟩,⟨Z1369,Z4891,Z1369,Z1369⟩,⟨Z2377,Z5734,Z2377,Z2377⟩,⟨(R u63 Z3137 63),Z6486,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4174,Z7360,(R u94 Z711 94)⟩,⟨(R Z1629 u30 30),Z5047,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2569 113),Z5923,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),Z6707,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,Z6914,(R u65 Z128 65)⟩,⟨(R (R Z965 u84 84) u87 87),Z4524,(R Z7648 u46 46),(R (R Z965 u84 84) u87 87)⟩,⟨Z2016,(R Z5360 u86 86),Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R Z6144 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3771,(R Z7054 u88 88),Z353⟩,⟨Z1191,Z4762,Z7852,Z1191⟩,⟨Z2189,(R Z5491 u87 87),Z2189,Z2189⟩,⟨(R u90 Z3006 90),Z6298,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4028,Z7228,(R u79 Z556 79)⟩,⟨(R u20 Z1403 20),(R (R Z4937 u86 86) u87 87),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5817,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3199 u30 30),Z6560,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4286 u86 86),(R Z7409 u88 88),(R u15 Z735 15)⟩,⟨(R u38 Z1730 38),(R Z5087 u86 86),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2621 113),(R Z5975 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3300 127),Z6742,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3432,Z6777,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z4326 u87 87),(R Z7504 u88 88),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5141,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2690 100),Z6032,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3649,(R Z6956 u88 88),(R u1 Z207 1)⟩,⟨(R u20 Z987 20),Z4650,Z7745,(R u20 Z987 20)⟩,⟨Z2087,(R Z5401 u86 86),Z2087,Z2087⟩,⟨(R Z2906 u104 104),Z6182,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3862,Z7115,(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),(R Z4805 u87 87),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5606,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3063 127),(R Z6380 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z608,Z4080,(R Z7276 u104 104),Z608⟩,⟨Z1467,(R Z4965 u87 87),Z1467,Z1467⟩,⟨(R u49 Z2524 49),Z5847,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),Z6623,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,Z6826,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),(R Z4366 u87 87),(R Z7537 u88 88),(R u79 Z789 79)⟩,⟨(R Z1918 u102 102),Z5181,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z6079,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3697,(R Z7005 u46 46),(R u38 Z260 38)⟩,⟨Z1077,Z4694,Z7768,Z1077⟩,⟨Z2134,(R Z5436 u87 87),Z2134,Z2134⟩,⟨(R u113 Z2946 113),Z6212,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z466,Z3885,Z7171,Z466⟩,⟨(R u90 Z1330 90),Z4857,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2326,Z5660,Z2326,Z2326⟩,⟨(R u108 Z3109 108),Z6428,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4142,(R (R Z7316 u46 46) u88 88),(R u79 Z659 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5032,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2541,Z5865,Z2541,Z2541⟩,⟨(R u127 Z3254 127),Z6667,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z87,Z3553,Z6886,Z87⟩,⟨(R u20 Z876 20),Z4468,(R (R Z7563 u46 46) u88 88),(R u20 Z876 20)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z5341 u86 86),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6114 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3738,(R Z7033 u46 46),(R u15 Z308 15)⟩,⟨Z1151,(R Z4736 u87 87),(R (R Z7819 u46 46) u104 104),Z1151⟩,⟨Z2170,(R Z5460 u87 87),Z2170,Z2170⟩,⟨(R Z2989 u26 26),Z6255,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z513 15),(R Z3986 u86 86),Z7200,(R u15 Z513 15)⟩,⟨Z1377,Z4898,Z1377,Z1377⟩,⟨Z2384,Z5738,Z2384,Z2384⟩,⟨(R u127 Z3152 127),Z6536,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,Z4188,Z7375,Z715⟩,⟨(R Z1657 u88 88),Z5055,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2573 113),Z5943,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),Z6714,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3614,Z6920,(R u20 Z147 20)⟩,⟨(R u20 Z971 20),Z4532,(R Z7660 u104 104),(R u20 Z971 20)⟩,⟨(R Z2025 u104 104),(R Z5366 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2855 u87 87),(R Z6154 u46 46),(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z372,Z3820,Z7067,Z372⟩,⟨(R u20 Z1195 20),Z4766,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2214 u44 44),(R Z5495 u87 87),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u90 Z3010 90),Z6342,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z576,Z4036,(R Z7234 u46 46),Z576⟩,⟨Z1413,(R Z4944 u86 86),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5823,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3208,Z6568,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z739 15),(R Z4294 u86 86),Z7432,(R u15 Z739 15)⟩,⟨(R Z1763 u102 102),(R Z5094 u87 87),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2632 113),Z5991,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,Z6749,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R Z6793 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R Z4342 u87 87),(R Z7509 u88 88),(R u15 Z761 15)⟩,⟨(R u100 Z1860 100),Z5146,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2706 49),Z6038,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3665,Z6974,(R u65 Z225 65)⟩,⟨Z1023,Z4660,(R (R Z7750 u46 46) u104 104),Z1023⟩,⟨Z2107,(R Z5406 u86 86),Z2107,Z2107⟩,⟨(R (R Z2910 u88 88) u104 104),Z6194,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R Z7133 u46 46),(R u65 Z434 65)⟩,⟨(R u90 Z1316 90),(R Z4809 u87 87),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5635,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3075,(R Z6390 u88 88),Z3075,Z3075⟩⟩,⟨⟨Z618,Z4104,(R Z7287 u46 46),Z618⟩,⟨(R u94 Z1480 94),Z4988,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2528 113),Z5853,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3239 63),(R Z6631 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z6842,(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4426,(R Z7544 u88 88),(R u79 Z793 79)⟩,⟨Z1923,(R (R Z5314 u86 86) u87 87),Z1923,Z1923⟩,⟨(R u38 Z2756 38),(R Z6088 u46 46),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u38 Z267 38),Z3704,Z7013,(R u38 Z267 38)⟩,⟨Z1083,Z4708,(R Z7793 u46 46),Z1083⟩,⟨Z2145,(R Z5442 u87 87),Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z6223,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z481,Z3903,Z7176,Z481⟩,⟨(R u90 Z1338 90),Z4880,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2338,Z5694,Z2338,Z2338⟩,⟨Z3115,Z6444,Z3115,Z3115⟩⟩,⟨⟨(R Z693 u46 46),Z4147,(R Z7336 u104 104),(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5039,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z5879,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3259 127),(R Z6691 u46 46),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z6901,(R u1 Z92 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4488,Z7576,(R (R Z913 u84 84) u86 86)⟩,⟨Z1984,(R Z5348 u86 86),Z1984,Z1984⟩,⟨(R u63 Z2808 63),Z6124,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3759,(R Z7039 u88 88),(R u15 Z317 15)⟩,⟨(R u20 Z1183 20),Z4744,(R (R Z7827 u46 46) u104 104),(R u20 Z1183 20)⟩,⟨(R u108 Z2175 108),(R Z5481 u87 87),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2994,(R Z6267 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z531 15),Z3998,(R Z7205 u88 88),(R u15 Z531 15)⟩,⟨Z1390,(R Z4905 u86 86),Z1390,Z1390⟩,⟨Z2393,Z5743,Z2393,Z2393⟩,⟨(R u127 Z3163 127),(R Z6543 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4262 u86 86),(R Z7394 u46 46),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2577 113),Z5959,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3292 127),Z6719,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3618,(R Z6932 u88 88),(R u20 Z158 20)⟩,⟨(R u20 Z975 20),Z4544,(R Z7671 u104 104),(R u20 Z975 20)⟩,⟨(R u38 Z2032 38),(R Z5370 u86 86),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2872,Z6159,Z2872,Z2872⟩⟩,⟨⟨Z379,Z3830,(R Z7083 u88 88),Z379⟩,⟨(R u20 Z1199 20),(R Z4787 u86 86),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u108 Z2223 108),(R Z5501 u87 87),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3023 63),(R Z6354 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4048,Z7249,(R Z588 u44 44)⟩,⟨(R u90 Z1424 90),(R Z4949 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,Z5828,Z2454,Z2454⟩,⟨Z3214,(R Z6587 u46 46),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z744 79),(R Z4301 u86 86),(R Z7471 u104 104),(R u79 Z744 79)⟩,⟨(R Z1787 u36 36),(R Z5098 u87 87),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6003 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3335,Z6756,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3395,Z6763,(R u1 Z6 1)⟩,⟨(R u79 Z749 79),(R Z4308 u86 86),Z7486,(R u79 Z749 79)⟩,⟨(R u100 Z1798 100),Z5120,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2668 u36 36),(R Z6016 u46 46),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z182 100),Z3637,Z6944,(R u100 Z182 100)⟩,⟨(R u20 Z980 20),Z4628,Z7685,(R u20 Z980 20)⟩,⟨(R u38 Z2044 38),(R Z5394 u86 86),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2881,Z6167,Z2881,Z2881⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3848,(R Z7092 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1247,(R Z4795 u86 86),Z1247,Z1247⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5507 u87 87),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3049 127),(R Z6368 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z599,(R Z4064 u87 87),Z7255,Z599⟩,⟨(R u90 Z1433 90),(R Z4955 u87 87),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2479 u44 44),Z5838,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3220,(R Z6603 u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R Z6803 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R Z4354 u87 87),(R Z7525 u88 88),(R u15 Z766 15)⟩,⟨(R u38 Z1874 38),Z5172,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2727 113),Z6056,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3683,Z6992,(R u65 Z237 65)⟩,⟨Z1038,Z4672,Z7757,Z1038⟩,⟨Z2115,(R Z5413 u86 86),Z2115,Z2115⟩,⟨(R u49 Z2920 49),Z6202,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,Z7151,(R u65 Z447 65)⟩,⟨(R u90 Z1323 90),Z4834,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2291 108),Z5642,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3095 u44 44),(R Z6400 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4120,(R Z7293 u88 88),(R u15 Z634 15)⟩,⟨(R u94 Z1530 94),Z5006,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2533 113),Z5858,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3247 63),(R Z6643 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,Z6861,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4450,(R (R Z7550 u88 88) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),(R (R Z5321 u86 86) u87 87),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2769 38),Z6099,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3718,(R Z7019 u104 104),(R (R Z296 u86 86) u102 102)⟩,⟨Z1095,Z4718,(R Z7802 u104 104),Z1095⟩,⟨(R u108 Z2163 108),(R Z5451 u87 87),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2966,Z6231,Z2966,Z2966⟩⟩,⟨⟨(R u90 Z488 90),Z3954,Z7186,(R u90 Z488 90)⟩,⟨Z1363,Z4887,Z1363,Z1363⟩,⟨Z2345,Z5728,Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z6466 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4164,(R Z7355 u104 104),Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5044,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z5903,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),(R Z6699 u46 46),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z6909,(R u65 Z118 65)⟩,⟨(R u20 Z926 20),Z4504,Z7644,(R u20 Z926 20)⟩,⟨Z2001,(R Z5355 u86 86),Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6140,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3764,Z7050,(R u79 Z335 79)⟩,⟨(R u20 Z1188 20),(R Z4753 u87 87),(R Z7839 u46 46),(R u20 Z1188 20)⟩,⟨Z2181,(R Z5488 u87 87),Z2181,Z2181⟩,⟨Z3002,Z6288,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z550 79),Z4008,(R Z7213 u88 88),(R u79 Z550 79)⟩,⟨Z1400,Z4915,Z1400,Z1400⟩,⟨(R Z2399 u102 102),Z5750,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3182,(R Z6556 u46 46),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),(R Z4272 u86 86),(R Z7403 u88 88),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5084 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2607 49),Z5966,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3297 127),(R Z6734 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,Z6771,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z4320 u87 87),(R Z7498 u88 88),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5132,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2684,Z6027,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R Z6951 u88 88),(R u1 Z200 1)⟩,⟨(R u20 Z984 20),Z4640,(R Z7741 u104 104),(R u20 Z984 20)⟩,⟨(R Z2055 u36 36),(R Z5398 u86 86),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2885,(R Z6178 u88 88),Z2885,Z2885⟩⟩,⟨⟨Z406,Z3859,(R Z7111 u104 104),Z406⟩,⟨(R u90 Z1262 90),(R Z4800 u87 87),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2274 108),Z5602,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3057 127),(R (R Z6373 u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z605,Z4076,Z7269,Z605⟩,⟨Z1447,(R Z4962 u87 87),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z5842,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3224,(R Z6616 u46 46),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z6821,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R Z4360 u87 87),(R Z7530 u88 88),(R u79 Z786 79)⟩,⟨Z1897,Z5178,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6071,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3690,(R Z6997 u46 46),(R u38 Z251 38)⟩,⟨(R (R Z1071 u86 86) u87 87),Z4684,(R Z7765 u46 46),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2130,(R Z5417 u86 86),Z2130,Z2130⟩,⟨(R u49 Z2932 49),(R Z6208 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,Z3882,(R Z7159 u46 46),Z455⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4853,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R Z2318 u46 46),Z5650,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u108 Z3105 108),(R Z6423 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4132 u87 87),(R Z7310 u88 88),(R u79 Z656 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5011,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2537 113),Z5862,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3251 127),(R Z6652 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,Z6873,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4460,(R Z7556 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1940 38),(R (R Z5325 u86 86) u87 87),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2800 u102 102),Z6104,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z300,Z3733,Z7026,Z300⟩,⟨Z1130,Z4732,(R Z7813 u46 46),Z1130⟩,⟨Z2167,(R Z5457 u87 87),Z2167,Z2167⟩,⟨Z2979,Z6242,Z2979,Z2979⟩⟩,⟨⟨(R u90 Z504 90),Z3976,(R Z7195 u104 104),(R u90 Z504 90)⟩,⟨Z1370,Z4892,Z1370,Z1370⟩,⟨Z2378,Z5735,Z2378,Z2378⟩,⟨(R u63 Z3138 63),Z6487,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z712,Z4176,Z7361,Z712⟩,⟨(R Z1630 u30 30),Z5051,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2570 113),(R Z5926 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),Z6710,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,Z6915,(R u65 Z130 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4527,Z7650,(R (R Z966 u84 84) u87 87)⟩,⟨Z2019,(R Z5361 u86 86),Z2019,Z2019⟩,⟨(R u127 Z2840 127),Z6146,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z365,Z3773,Z7056,Z365⟩,⟨Z1192,Z4763,Z1192,Z1192⟩,⟨Z2203,(R Z5492 u87 87),Z2203,Z2203⟩,⟨(R u90 Z3007 90),Z6302,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4030,Z7229,(R u79 Z557 79)⟩,⟨Z1404,(R Z4939 u86 86),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5819,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3200 u30 30) u46 46),Z6563,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4288 u86 86),(R Z7410 u88 88),(R u15 Z736 15)⟩,⟨(R Z1736 u36 36),(R Z5089 u87 87),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2622 113),Z5982,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3316,Z6745,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R Z6779 u88 88),(R u65 Z23 65)⟩,⟨Z758,(R Z4328 u87 87),(R (R Z7505 u88 88) u104 104),Z758⟩,⟨(R u100 Z1854 100),Z5142,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2695 u84 84),Z6034,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u1 Z211 1),Z3651,(R Z6957 u88 88),(R u1 Z211 1)⟩,⟨(R u20 Z988 20),Z4652,Z7746,(R u20 Z988 20)⟩,⟨Z2096,(R Z5402 u86 86),Z2096,Z2096⟩,⟨(R Z2907 u88 88),Z6184,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,Z7116,(R u1 Z415 1)⟩,⟨Z1273,(R Z4806 u87 87),Z1273,Z1273⟩,⟨(R u108 Z2278 108),Z5607,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3068,(R (R Z6386 u46 46) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z609 108),Z4092,(R Z7277 u104 104),(R u108 Z609 108)⟩,⟨(R Z1470 u30 30),Z4980,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2525 113),Z5848,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),Z6624,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z6827,(R u1 Z40 1)⟩,⟨(R u79 Z790 79),(R Z4368 u87 87),(R (R Z7539 u88 88) u104 104),(R u79 Z790 79)⟩,⟨(R Z1919 u102 102),Z5182,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z6080,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3699,(R Z7009 u104 104),Z261⟩,⟨Z1079,Z4696,(R Z7769 u104 104),Z1079⟩,⟨Z2135,(R Z5439 u87 87),Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6218 u46 46),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z470,Z3886,Z7172,Z470⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4858,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2328,Z5661,Z2328,Z2328⟩,⟨(R u108 Z3111 108),(R Z6434 u46 46),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4144,(R Z7317 u88 88),(R u79 Z660 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5033,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2542 49),Z5869,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),Z6668,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3559,(R Z6887 u88 88),Z88⟩,⟨(R u20 Z877 20),Z4470,(R Z7564 u88 88),(R u20 Z877 20)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5344 u86 86),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6115 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3739,Z7034,(R u15 Z309 15)⟩,⟨Z1153,Z4738,(R Z7820 u104 104),Z1153⟩,⟨Z2172,(R Z5461 u87 87),Z2172,Z2172⟩,⟨(R Z2990 u26 26),Z6258,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3988 u86 86),Z7201,(R u15 Z518 15)⟩,⟨Z1383,Z4899,Z1383,Z1383⟩,⟨Z2386,Z5739,Z2386,Z2386⟩,⟨(R u127 Z3153 127),Z6537,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4254 u86 86) u87 87),(R Z7380 u104 104),(R u94 Z716 94)⟩,⟨Z1659,(R (R Z5073 u86 86) u87 87),Z1659,Z1659⟩,⟨(R u113 Z2574 113),Z5947,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3273 63),Z6715,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3615,(R Z6925 u104 104),(R u20 Z149 20)⟩,⟨(R u20 Z972 20),Z4536,Z7665,(R u20 Z972 20)⟩,⟨(R Z2027 u104 104),(R Z5367 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,(R Z6155 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z374,Z3823,(R Z7068 u88 88),Z374⟩,⟨Z1196,Z4767,Z1196,Z1196⟩,⟨(R u108 Z2217 108),(R Z5496 u87 87),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3012,Z6344,Z3012,Z3012⟩⟩,⟨⟨Z579,Z4040,Z7235,Z579⟩,⟨(R u20 Z1414 20),(R Z4945 u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5824,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3211,Z6571,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z741 15),(R Z4296 u86 86),Z7433,(R u15 Z741 15)⟩,⟨Z1765,(R Z5095 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z5992,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,(R Z6750 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R Z6794 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R Z4344 u87 87),(R Z7510 u88 88),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5165,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2707 49),(R Z6046 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3666,(R Z6975 u104 104),(R u65 Z226 65)⟩,⟨Z1025,Z4661,(R Z7751 u104 104),Z1025⟩,⟨Z2108,(R Z5407 u86 86),Z2108,Z2108⟩,⟨(R (R Z2911 u88 88) u104 104),Z6195,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,Z7136,(R u65 Z437 65)⟩,⟨(R u90 Z1318 90),(R Z4810 u87 87),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2284 108),Z5636,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3086,(R Z6391 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),Z4106,(R Z7288 u46 46),(R u15 Z621 15)⟩,⟨(R u94 Z1482 94),Z4989,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2529 113),Z5854,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R Z6632 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,Z6846,(R u1 Z44 1)⟩,⟨(R u79 Z794 79),Z4428,(R Z7545 u88 88),(R u79 Z794 79)⟩,⟨(R u38 Z1925 38),(R (R Z5315 u86 86) u87 87),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u38 Z2761 38),Z6091,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨Z275,Z3706,Z7014,Z275⟩,⟨Z1086,Z4710,(R Z7797 u104 104),Z1086⟩,⟨Z2146,(R Z5443 u87 87),Z2146,Z2146⟩,⟨(R u113 Z2956 113),Z6226,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3922,Z7178,(R Z482 u26 26)⟩,⟨Z1341,Z4881,Z1341,Z1341⟩,⟨Z2340,Z5698,Z2340,Z2340⟩,⟨(R u108 Z3116 108),Z6446,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4148,Z7340,(R (R Z694 u30 30) u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5040,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z5883,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),(R Z6692 u46 46),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,Z6902,(R u1 Z101 1)⟩,⟨Z917,Z4492,Z7589,Z917⟩,⟨Z1989,(R Z5349 u86 86),Z1989,Z1989⟩,⟨(R u63 Z2811 63),Z6131,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3760,Z7041,(R u15 Z318 15)⟩,⟨Z1184,Z4745,(R (R Z7828 u46 46) u104 104),Z1184⟩,⟨(R u108 Z2176 108),(R Z5484 u87 87),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u90 Z2995 90),Z6270,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4000,(R Z7207 u88 88),(R u79 Z539 79)⟩,⟨Z1392,(R Z4906 u87 87),Z1392,Z1392⟩,⟨(R Z2395 u102 102),Z5745,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3164 127),(R Z6544 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4264 u86 86),Z7395,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5080 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2593,Z5960,Z2593,Z2593⟩,⟨(R u127 Z3293 127),Z6728,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3619,Z6934,(R Z163 u36 36)⟩,⟨(R u20 Z976 20),Z4548,Z7676,(R u20 Z976 20)⟩,⟨(R u38 Z2033 38),(R Z5371 u86 86),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2874,Z6162,Z2874,Z2874⟩⟩,⟨⟨Z380,Z3831,(R Z7085 u88 88),Z380⟩,⟨(R u20 Z1200 20),(R Z4788 u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u108 Z2224 108),(R Z5503 u87 87),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3024 63),(R Z6356 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4052,(R Z7250 u104 104),(R Z589 u44 44)⟩,⟨Z1426,(R Z4950 u86 86),Z1426,Z1426⟩,⟨(R (R Z2475 u44 44) u46 46),Z5832,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3215,Z6591,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z745 79),(R Z4302 u86 86),(R Z7472 u104 104),(R u79 Z745 79)⟩,⟨(R Z1788 u36 36),(R Z5099 u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,(R Z6004 u104 104),Z2647,Z2647⟩,⟨Z3341,(R Z6757 u104 104),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3397,(R Z6765 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R Z4310 u86 86),(R Z7489 u88 88),(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),Z5121,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2678,Z6019,Z2678,Z2678⟩⟩,⟨⟨(R u100 Z185 100),Z3639,Z6945,(R u100 Z185 100)⟩,⟨(R u20 Z981 20),Z4632,Z7687,(R u20 Z981 20)⟩,⟨(R u38 Z2045 38),(R Z5395 u86 86),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2882,Z6168,Z2882,Z2882⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3849,(R Z7093 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1248,(R Z4796 u86 86),Z1248,Z1248⟩,⟨(R u108 Z2271 108),(R Z5508 u87 87),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3050 127),(R Z6370 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4070,Z7256,(R u108 Z600 108)⟩,⟨(R u90 Z1436 90),(R Z4958 u87 87),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u108 Z2492 108),Z5839,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u94 Z3221 94),Z6607,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z6804 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R Z4355 u87 87),(R (R Z7527 u46 46) u88 88),(R u15 Z767 15)⟩,⟨(R u38 Z1879 38),Z5174,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2731 113),Z6063,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3684,Z6993,(R u65 Z238 65)⟩,⟨Z1046,Z4676,Z7758,Z1046⟩,⟨Z2116,(R Z5414 u86 86),Z2116,Z2116⟩,⟨(R u49 Z2921 49),Z6203,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R Z7155 u104 104),(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),Z4838,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,Z5643,Z2295,Z2295⟩,⟨(R Z3096 u44 44),Z6411,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4126 u86 86),Z7305,(R u79 Z645 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5008,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2534 113),Z5859,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),(R Z6644 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R (R Z6865 u46 46) u104 104),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4452,(R (R Z7551 u88 88) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1934 38),(R (R Z5322 u86 86) u87 87),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2773 38),Z6100,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3719,(R Z7020 u104 104),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1098 u30 30),Z4720,(R Z7804 u46 46),(R Z1098 u30 30)⟩,⟨(R u108 Z2164 108),(R Z5452 u87 87),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2968,Z6232,Z2968,Z2968⟩⟩,⟨⟨(R u90 Z497 90),Z3955,Z7187,(R u90 Z497 90)⟩,⟨Z1364,Z4889,Z1364,Z1364⟩,⟨Z2347,Z5729,Z2347,Z2347⟩,⟨(R u63 Z3128 63),Z6472,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4168,Z7356,(R u94 Z705 94)⟩,⟨Z1606,Z5045,Z1606,Z1606⟩,⟨(R u49 Z2551 49),Z5907,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),Z6703,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R Z6910 u104 104),(R u65 Z126 65)⟩,⟨Z935,Z4508,(R Z7645 u104 104),Z935⟩,⟨Z2002,(R Z5356 u86 86),Z2002,Z2002⟩,⟨Z2829,(R Z6142 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u79 Z341 79),Z3765,Z7051,(R u79 Z341 79)⟩,⟨(R u20 Z1189 20),Z4757,Z7842,(R u20 Z1189 20)⟩,⟨Z2182,(R Z5489 u87 87),Z2182,Z2182⟩,⟨(R u90 Z3004 90),Z6290,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4017,(R Z7214 u88 88),(R u79 Z551 79)⟩,⟨Z1401,Z4917,Z1401,Z1401⟩,⟨(R Z2400 u102 102),Z5751,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3188,Z6558,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z733 15),(R Z4282 u86 86),(R (R Z7404 u88 88) u104 104),(R u15 Z733 15)⟩,⟨Z1712,(R Z5085 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2609 49),Z5970,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3298 127),Z6736,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,(R Z6772 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z4322 u87 87),(R Z7499 u88 88),(R u79 Z754 79)⟩,⟨(R u100 Z1847 100),Z5134,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2685 100),Z6028,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3645,(R (R Z6952 u88 88) u104 104),(R u1 Z201 1)⟩,⟨(R u20 Z985 20),Z4644,Z7742,(R u20 Z985 20)⟩,⟨Z2083,(R Z5399 u86 86),Z2083,Z2083⟩,⟨Z2886,(R Z6179 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z408 1),Z3860,Z7112,(R u1 Z408 1)⟩,⟨(R u90 Z1264 90),(R Z4801 u87 87),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2275 108),Z5604,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3061 127),(R (R Z6374 u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4077,(R (R Z7274 u46 46) u104 104),(R u108 Z606 108)⟩,⟨Z1464,(R Z4963 u87 87),Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z5843,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),Z6619,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R Z6822 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),(R Z4362 u87 87),(R (R Z7532 u88 88) u104 104),(R u79 Z787 79)⟩,⟨Z1911,Z5179,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6072,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z255,Z3691,Z6999,Z255⟩,⟨(R (R Z1072 u86 86) u87 87),Z4688,Z7766,(R (R Z1072 u86 86) u87 87)⟩,⟨Z2131,(R Z5431 u87 87),Z2131,Z2131⟩,⟨(R u113 Z2940 113),Z6210,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,Z3883,(R Z7169 u46 46),Z459⟩,⟨(R u90 Z1328 90),Z4855,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2319 u46 46),Z5656,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3106,(R Z6424 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z657 79),Z4138,(R Z7311 u88 88),(R u79 Z657 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5029,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2538 113),Z5863,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3252 127),(R Z6659 u46 46),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R Z6878 u46 46),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4464,(R (R Z7561 u46 46) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1943 38),(R (R Z5326 u86 86) u87 87),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2801 u86 86),Z6106,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3735,(R Z7031 u46 46),(R u15 Z302 15)⟩,⟨Z1148,Z4733,(R Z7814 u46 46),Z1148⟩,⟨Z2168,(R Z5458 u87 87),Z2168,Z2168⟩,⟨Z2986,Z6246,Z2986,Z2986⟩⟩,⟨⟨Z507,Z3978,(R Z7198 u46 46),Z507⟩,⟨Z1375,Z4893,Z1375,Z1375⟩,⟨Z2380,Z5736,Z2380,Z2380⟩,⟨(R u63 Z3140 63),Z6492,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4180,(R Z7370 u104 104),(R u94 Z713 94)⟩,⟨Z1631,Z5052,Z1631,Z1631⟩,⟨(R u113 Z2571 113),Z5931,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3270 63),Z6711,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z139,Z3596,Z6916,Z139⟩,⟨(R Z967 u84 84),Z4528,Z7651,(R Z967 u84 84)⟩,⟨Z2022,(R Z5362 u86 86),Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z6147,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,Z3774,Z7058,Z366⟩,⟨(R u20 Z1193 20),Z4764,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2204,(R Z5493 u87 87),Z2204,Z2204⟩,⟨Z3008,Z6311,Z3008,Z3008⟩⟩,⟨⟨Z562,Z4032,Z7230,Z562⟩,⟨(R u20 Z1411 20),(R Z4940 u86 86),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5820,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3201 u30 30) u46 46),Z6564,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4290 u86 86),(R Z7427 u104 104),(R u15 Z737 15)⟩,⟨(R u100 Z1752 100),(R Z5090 u87 87),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2623 113),Z5984,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,Z6747,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R Z6789 u46 46),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z4338 u87 87),(R Z7506 u88 88),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5144,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2700,Z6035,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3661,(R Z6958 u88 88),(R u1 Z213 1)⟩,⟨(R u20 Z989 20),Z4656,Z7747,(R u20 Z989 20)⟩,⟨Z2104,(R Z5404 u86 86),Z2104,Z2104⟩,⟨(R (R Z2908 u88 88) u104 104),Z6186,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,Z7117,(R u1 Z424 1)⟩,⟨Z1287,(R Z4807 u87 87),Z1287,Z1287⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5628,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3071,(R (R Z6387 u46 46) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z611 108),Z4098,(R Z7279 u46 46),(R u108 Z611 108)⟩,⟨(R Z1471 u30 30),Z4984,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2526 113),Z5850,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),Z6627,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z6840,(R u1 Z41 1)⟩,⟨(R u79 Z791 79),Z4422,(R (R Z7542 u46 46) u88 88),(R u79 Z791 79)⟩,⟨(R Z1920 u102 102),Z5183,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,(R Z6086 u46 46),Z2750,Z2750⟩⟩,⟨⟨(R u38 Z262 38),Z3701,Z7010,(R u38 Z262 38)⟩,⟨Z1080,Z4700,(R Z7779 u104 104),Z1080⟩,⟨Z2136,(R Z5440 u87 87),Z2136,Z2136⟩,⟨(R u113 Z2952 113),(R Z6219 u46 46),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,Z3898,Z7173,Z472⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4876,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2329,Z5662,Z2329,Z2329⟩,⟨(R u108 Z3113 108),Z6442,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z671,Z4145,(R Z7318 u88 88),Z671⟩,⟨Z1553,Z5036,Z1553,Z1553⟩,⟨(R u49 Z2543 49),Z5870,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),Z6671,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,Z6889,(R u1 Z89 1)⟩,⟨(R Z889 u26 26),Z4472,(R Z7565 u88 88),(R Z889 u26 26)⟩,⟨Z1977,(R Z5345 u86 86),Z1977,Z1977⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6116 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3756,Z7037,(R u15 Z314 15)⟩,⟨Z1154,Z4740,(R Z7821 u104 104),Z1154⟩,⟨(R u108 Z2173 108),(R Z5462 u87 87),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2991 u26 26),Z6262,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),(R Z3990 u87 87),(R Z7202 u88 88),(R u15 Z519 15)⟩,⟨Z1388,Z4900,Z1388,Z1388⟩,⟨Z2387,Z5740,Z2387,Z2387⟩,⟨(R u127 Z3154 127),Z6539,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4255 u86 86) u87 87),(R Z7381 u104 104),(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z5955,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),Z6716,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3616,Z6929,(R u20 Z153 20)⟩,⟨(R u20 Z973 20),Z4538,(R (R Z7669 u46 46) u104 104),(R u20 Z973 20)⟩,⟨(R Z2028 u104 104),(R Z5368 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,(R Z6156 u46 46),Z2860,Z2860⟩⟩,⟨⟨Z377,Z3826,Z7080,Z377⟩,⟨Z1197,(R (R Z4784 u86 86) u87 87),Z1197,Z1197⟩,⟨(R u108 Z2218 108),(R Z5498 u87 87),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,Z6346,Z3018,Z3018⟩⟩,⟨⟨Z586,Z4044,Z7236,Z586⟩,⟨(R u90 Z1421 90),(R Z4946 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5826,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3212 94),(R Z6575 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4298 u86 86),(R Z7464 u46 46),(R u79 Z742 79)⟩,⟨Z1782,(R Z5096 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2634 113),Z5995,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z6752,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R Z6796 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z4346 u87 87),(R Z7511 u88 88),(R u15 Z763 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5166,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2713 49),(R Z6047 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R Z6978 u46 46),(R u65 Z227 65)⟩,⟨Z1027,Z4663,(R Z7752 u104 104),Z1027⟩,⟨Z2109,(R Z5408 u86 86),Z2109,Z2109⟩,⟨Z2912,Z6196,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7145 u104 104),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4811 u87 87),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5638,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6394 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4108,Z7290,(R u15 Z622 15)⟩,⟨Z1499,Z4991,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z5855,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),(R (R Z6639 u46 46) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z6847,(R u1 Z45 1)⟩,⟨Z811,Z4440,(R (R Z7546 u88 88) u104 104),Z811⟩,⟨(R u38 Z1927 38),(R (R Z5316 u86 86) u87 87),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2765 38),Z6092,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z284,Z3708,Z7015,Z284⟩,⟨Z1088,Z4712,(R (R Z7799 u46 46) u104 104),Z1088⟩,⟨Z2156,(R Z5446 u87 87),Z2156,Z2156⟩,⟨(R u113 Z2958 113),Z6227,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3927,Z7180,(R Z483 u26 26)⟩,⟨Z1343,Z4883,Z1343,Z1343⟩,⟨Z2342,Z5702,Z2342,Z2342⟩,⟨(R u108 Z3117 108),Z6455,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4160,Z7341,(R (R Z695 u30 30) u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5041,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z5886,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),(R Z6694 u46 46),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,(R Z6903 u88 88),(R u1 Z104 1)⟩,⟨(R u20 Z922 20),Z4496,(R Z7615 u104 104),(R u20 Z922 20)⟩,⟨Z1990,(R Z5350 u86 86),Z1990,Z1990⟩,⟨(R u63 Z2814 63),Z6132,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,Z7043,(R u15 Z320 15)⟩,⟨Z1185,Z4747,(R Z7831 u104 104),Z1185⟩,⟨(R u108 Z2177 108),(R Z5485 u87 87),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2997,(R Z6278 u46 46),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z543 79),Z4002,(R (R Z7208 u88 88) u104 104),(R u79 Z543 79)⟩,⟨Z1393,Z4908,Z1393,Z1393⟩,⟨(R Z2396 u102 102),Z5747,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3165 127),Z6547,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4266 u86 86),(R Z7398 u88 88),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5081 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),Z5962,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3294 127),Z6729,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3620,(R Z6939 u104 104),(R u100 Z174 100)⟩,⟨(R u20 Z977 20),Z4551,Z7677,(R u20 Z977 20)⟩,⟨(R u38 Z2034 38),(R Z5372 u86 86),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2875,Z6163,Z2875,Z2875⟩⟩,⟨⟨Z390,Z3832,(R (R Z7088 u88 88) u104 104),Z390⟩,⟨(R u20 Z1201 20),(R Z4791 u86 86),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2229,(R Z5504 u87 87),Z2229,Z2229⟩,⟨(R u63 Z3025 63),(R Z6362 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4058 u86 86),Z7251,(R Z590 u44 44)⟩,⟨Z1427,(R Z4951 u86 86),Z1427,Z1427⟩,⟨(R (R Z2476 u44 44) u46 46),Z5833,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3217,Z6595,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z746 79),(R Z4303 u86 86),(R Z7475 u46 46),(R u79 Z746 79)⟩,⟨(R Z1789 u36 36),(R Z5100 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u20 Z2656 20),Z6007,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3352,(R Z6760 u46 46),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36892 ok36892)
