import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s20613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 4362346521) (lf 7084369475098456277038) (lf 4362346521) (lf 4362346521)) (node (lf 11953940565911115702338) (lf 6936714439023520940044) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 15906726091)) (node (node (lf 9731907717) (lf 1008922875703066708) (lf 9731907717) (lf 9731907717)) (node (lf 3825541129) (lf 954876376337989708) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770998050958) (lf 6936741465019331723284) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 140754200477880)) (node (node (lf 87970662154376) (lf 8265069165716397735952) (lf 87970662154376) (lf 87970662154376)) (node (lf 92487031319406406267060242) (lf 846753702135431180) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8120885333) (lf 90167738957860) (lf 8120885333) (lf 8120885333)) (lf 3187075)) (node (node (lf 828750302635278484) (lf 9150341751067296202780) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136902151184553) (lf 1062960569982378058) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827023) (lf 882806689014251576) (lf 1827023) (lf 1827023)) (lf 3342661))) (node (node (node (lf 1204363) (lf 1008913528579162128) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 981880382318805038) (lf 303139) (lf 303139)) (node (lf 14430036103) (lf 7231889365801174908940) (lf 14430036103) (lf 14430036103)) (lf 1958119)) (node (node (lf 13624270987) (lf 6198808649475800924176) (lf 13624270987) (lf 13624270987)) (node (lf 7181131819) (lf 1135026961187029068) (lf 7181131819) (lf 7181131819)) (node (lf 102158438020455122562727954) (lf 6789149506826970382372) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727329366077)) (node (node (lf 1220629) (lf 702645109854011416) (lf 1220629) (lf 1220629)) (node (lf 12685090965) (lf 1062930883168428052) (lf 12685090965) (lf 12685090965)) (node (lf 121510733373595) (lf 882796793409601574) (lf 121510733373595) (lf 121510733373595)) (lf 3178773)) (node (node (lf 8043618171440365453450) (lf 1116978477548535836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 6272523563778688778248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 882808886426894396) (lf 942187) (lf 942187)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 1008898686447255592) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 9298276001523035996206) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 828739305035202572) (lf 120410416439435) (lf 120410416439435)) (lf 7852679219)) (node (node (lf 85771370446980) (lf 9297915697060171284496) (lf 85771370446980) (lf 85771370446980)) (node (lf 892965) (lf 9298167932724164952142) (lf 892965) (lf 892965)) (node (lf 6241820755) (lf 765702103586127908) (lf 6241820755) (lf 6241820755)) (lf 1007735)) (node (node (lf 117108257235077) (lf 783709903146827800) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 91267250511910) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 7231970447087142141994) (lf 68725987057749) (lf 68725987057749)) (lf 3309861)) (node (node (lf 103914654638221) (lf 9150368779262130241576) (lf 103914654638221) (lf 103914654638221)) (node (lf 16980091067) (lf 6936741458422261956616) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 1062952873401057340) (lf 7852597349) (lf 7852597349)) (lf 3277149))) (node (node (node (lf 11208302727) (lf 864793393975787578) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 981890277923455040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 76972793921548) (lf 44535388872717) (lf 44535388872717)) (lf 16577880279)) (node (node (lf 7600842263877932630150) (lf 8264979093723850162192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 385065) (lf 105014367084580) (lf 385065) (lf 385065)) (node (lf 64327135043605) (lf 882795692287361060) (lf 64327135043605) (lf 64327135043605)) (lf 8658067553)) (node (node (lf 14429905047) (lf 1116976278525280280) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023577) (lf 103360469008444) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890928797) (lf 93466273841194) (lf 123709890928797) (lf 123709890928797)) (lf 3277113)) (node (node (lf 1319067) (lf 963862685006004264) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 8117414143935113560072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040911015) (lf 3309929)))) (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 6510092321) (lf 8264979110216524578862) (lf 6510092321) (lf 6510092321)) (node (lf 97926681115943859833552900) (lf 738667310071709708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16846250187)) (node (node (lf 10268844169) (lf 5756068777307456864272) (lf 10268844169) (lf 10268844169)) (node (lf 101716168335525) (lf 1117005965339246668) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523155985) (lf 8707628896098669903892) (lf 44535523155985) (lf 44535523155985)) (lf 8255135803)) (node (node (lf 3422724115) (lf 8265096187314162008080) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 945832893937762316) (lf 12550824083) (lf 12550824083)) (node (lf 8120885273) (lf 765703203903062054) (lf 8120885273) (lf 8120885273)) (lf 3293443)) (node (node (lf 3959660571) (lf 783712102170083356) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 1062964968028889170) (lf 1531963) (lf 1531963)) (node (lf 6510223393) (lf 909828285167910968) (lf 6510223393) (lf 6510223393)) (lf 3260743))) (node (node (node (lf 1089541) (lf 783715955561054232) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 8043708253324154880046) (lf 1351843) (lf 1351843)) (node (lf 1622212) (lf 8117333081340843999244) (lf 1622212) (lf 1622212)) (lf 16040943791)) (node (node (lf 1155085) (lf 7895909104260166680592) (lf 1155085) (lf 1155085)) (node (lf 129205167022219) (lf 8043735292514105196622) (lf 129205167022219) (lf 129205167022219)) (node (lf 118211795902611) (lf 747687703466000420) (lf 118211795902611) (lf 118211795902611)) (lf 114852675792886373586534460)) (node (node (lf 10182981044251920580612) (lf 6420223625954293252120) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103366442500260) (lf 882795693293994020) (lf 103366442500260) (lf 103366442500260)) (node (lf 9224371956933029675162) (lf 990883184466690086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408153)) (node (node (lf 51129237020685) (lf 8043708243428550230044) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 6051198663690790535176) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 8707755018878469062716) (lf 1990885) (lf 1990885)) (lf 3195219))) (node (node (node (lf 11074117765) (lf 864786796906020910) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 9150449851752004452406) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053955576127045770) (lf 846753701128798220) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577880275)) (node (node (lf 5301739535) (lf 7600842263873569800208) (lf 5301739535) (lf 5301739535)) (node (lf 7315169293) (lf 8265123246295321624660) (lf 7315169293) (lf 7315169293)) (node (lf 51132995625029) (lf 6936804524210208047140) (lf 51132995625029) (lf 51132995625029)) (lf 2105591)) (node (node (lf 14295408773) (lf 8264925054926368129048) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 882803389875388466) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 8117414162626811232298) (lf 68725987057693) (lf 68725987057693)) (lf 3309863)) (node (node (lf 121506572181645) (lf 9150404808059149271080) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 765686710423339016) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 1062957271447568452) (lf 7315693637) (lf 7315693637)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 1008911880586788928) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 7896134310629814681664) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468997) (lf 76973599424524) (lf 59929625468997) (lf 59929625468997)) (lf 16577650871)) (node (node (lf 1140957193) (lf 7822284257551779889168) (lf 1140957193) (lf 1140957193)) (node (lf 532521) (lf 738665112055087112) (lf 532521) (lf 532521)) (node (lf 121510330671253) (lf 8707745998485074772004) (lf 121510330671253) (lf 121510330671253)) (lf 8657838145)) (node (node (lf 31337759285257) (lf 9150512885654113337368) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639145) (lf 945863680263340100) (lf 12416639145) (lf 12416639145)) (node (lf 1008927827197329564) (lf 846774593460338738) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3506491)) (node (node (lf 1826977) (lf 8265069178910537269288) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 74773770665992) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1108016365720617126) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 95668450910254) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 7822284274044454305838) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504854511682) (lf 6272640659568023879692) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8389501005)) (node (node (lf 1138699) (lf 6862873421732043227152) (lf 1138699) (lf 1138699)) (node (lf 828755251310133384) (lf 1008922871206674508) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12396644407632502292496) (lf 828743702276407316) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16980598971)) (node (node (lf 10403094675) (lf 9150548910053085855760) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 76973599350796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967193) (lf 7453313359374526644262) (lf 8120967193) (lf 8120967193)) (lf 3178761)) (node (node (lf 10537361547) (lf 9150368772665060474908) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 120954064461916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 101162855039032) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195211))) (node (node (node (lf 4630585349) (lf 878297595318222876) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 8265096203806836424750) (lf 1351717) (lf 1351717)) (node (lf 1605768) (lf 6936777489418304241676) (lf 1605768) (lf 1605768)) (lf 17181819116)) (node (node (lf 5167620109) (lf 6420223621556246741008) (lf 5167620109) (lf 5167620109)) (node (lf 1053944578863022218) (lf 8043744299713359953998) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 6567806592340562624548) (lf 120410953375891) (lf 120410953375891)) (lf 141304224653501)) (node (node (lf 10268876947) (lf 756688305382555672) (lf 10268876947) (lf 10268876947)) (node (lf 103366442385556) (lf 990882084351082532) (lf 103366442385556) (lf 103366442385556)) (node (lf 53332555817045) (lf 8707664936990316838954) (lf 53332555817045) (lf 53332555817045)) (lf 3440925)) (node (node (lf 85837127663781805736280084) (lf 9298140883638609985564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575901) (lf 738665111048454152) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 8707773033276978577468) (lf 1990887) (lf 1990887)) (lf 3211609))) (node (node (node (lf 13221798021) (lf 954858789453594670) (lf 13221798021) (lf 13221798021)) (node (lf 96218610196615) (lf 7600923351756606799930) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162635) (lf 8707709956493916209164) (lf 59928820162635) (lf 59928820162635)) (lf 68727597867093)) (node (node (lf 9731956871) (lf 9150368766067990708240) (lf 9731956871) (lf 9731956871)) (node (lf 3154436111) (lf 9298140915524447191126) (lf 3154436111) (lf 3154436111)) (node (lf 64327135158293) (lf 7231970443788607258660) (lf 64327135158293) (lf 64327135158293)) (lf 2056439)) (node (node (lf 10268893331) (lf 9150404799263056248856) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 97864320278578) (lf 35737953558569) (lf 35737953558569)) (node (lf 105181121531399715726983244) (lf 8707746001783609655338) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3326257)) (node (node (lf 8117288054694580748428) (lf 9150422822457658785832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516151) (lf 6936804508817045258248) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 120953259130960) (lf 15906676933) (lf 15906676933)) (lf 3162467))) (node (node (node (lf 9740061023700435124228) (lf 117658683621452) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 8265096213702441074752) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 738671708118220820) (lf 44535523139655) (lf 44535523139655)) (lf 66528306077753)) (node (node (lf 82209907356971112272592904) (lf 9150449830861283524624) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1369129474180055056) (lf 990866691188293640) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 120960574849172) (lf 8707773020082839044132) (lf 120960574849172) (lf 120960574849172)) (lf 17249050817)) (node (node (lf 3825410057) (lf 9150548914451132366872) (lf 3825410057) (lf 3825410057)) (node (lf 136902151184567) (lf 107759924928580) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 8117414170323392626744) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 1564815) (lf 8265096200508301541416) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 6789068428839538032652) (lf 581699) (lf 581699)) (lf 13282196222757368004648) (lf 3309941)))) (node (node (node (node (lf 1597573) (lf 878297594512916496) (lf 1597573) (lf 1597573)) (node (lf 12953329809) (lf 9150449847353957941294) (lf 12953329809) (lf 12953329809)) (node (lf 14430101703) (lf 8707610877302113878028) (lf 14430101703) (lf 14430101703)) (lf 138554371817700)) (node (node (lf 10403029131) (lf 7895891089861657165840) (lf 10403029131) (lf 10403029131)) (node (lf 101166412497032) (lf 1008923970718318668) (lf 101166412497032) (lf 101166412497032)) (node (lf 1728595) (lf 8707709960891962720276) (lf 1728595) (lf 1728595)) (lf 16846250171)) (node (node (lf 14161207443) (lf 9298275985030361579536) (lf 14161207443) (lf 14161207443)) (node (lf 12685041829) (lf 909808494965243924) (lf 12685041829) (lf 12685041829)) (node (lf 1794139) (lf 846767994779959334) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 14698111123) (lf 8265006121918684200988) (lf 14698111123) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 7785480287) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827459) (lf 1062950674377801784) (lf 827459) (lf 827459)) (lf 3457359))) (node (node (node (lf 2483200005) (lf 1008895937198424092) (lf 2483200005) (lf 2483200005)) (node (lf 11342749829) (lf 8265123225404600696878) (lf 11342749829) (lf 11342749829)) (node (lf 99739700883462732043010058) (lf 7305739392490930634764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2097390)) (node (node (lf 702640716170477700) (lf 7600815242275805528080) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 892971) (lf 8265123242996786741326) (lf 892971) (lf 892971)) (node (lf 8929188018558074372242) (lf 7305676355290286866468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1153060609606779068)) (node (node (lf 86321931657349) (lf 9150341748868272947224) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 1062939679261450276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 828755795293700138) (lf 68725718605909) (lf 68725718605909)) (lf 3440927)) (node (node (lf 103914386186389) (lf 7084333443002902364200) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559227) (lf 6567788562548890320904) (lf 12953559227) (lf 12953559227)) (node (lf 1990819) (lf 945859282820808764) (lf 1990819) (lf 1990819)) (lf 3359067))) (node (node (node (lf 2617434119) (lf 1008913530592428078) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 8265069188806141919290) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 8707745985290935238668) (lf 42336231399437) (lf 42336231399437)) (lf 16712130803)) (node (node (lf 13892706443) (lf 8264961079325340647440) (lf 13892706443) (lf 13892706443)) (node (lf 855780147877691534) (lf 9298167939321234718810) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704818709) (lf 8117414159328276348964) (lf 5704818709) (lf 5704818709)) (lf 1958079)) (node (node (lf 12282159251) (lf 7822284261949826400280) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 1062950674377728056) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 990885383489945642) (lf 139103053766869) (lf 139103053766869)) (lf 3359031)) (node (node (lf 778273) (lf 8265006128515753967656) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 7231970428395444469768) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 129750157590632) (lf 7047274567) (lf 7047274567)) (lf 3178857))) (node (node (node (lf 92918464454791) (lf 1008919577168183374) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046766629) (lf 9150566950839874437184) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929432590) (lf 8707601874500905631764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17181909238)) (node (node (lf 720655664502898824) (lf 1008885487811264528) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289668611578869858322) (lf 666609717040283660) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 999917328870719638) (lf 8117513238520078680100) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105569)) (node (node (lf 88520954912905) (lf 6420223628153316507676) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688377) (lf 108858631249990) (lf 16711688377) (lf 16711688377)) (node (lf 778319) (lf 7305793459875714990136) (lf 778319) (lf 778319)) (lf 3195205)) (node (node (lf 2214830097) (lf 9150548923247225389096) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 6125057699778824273932) (lf 1630403) (lf 1630403)) (lf 7315742795) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 6509830169) (lf 8264961095818015064110) (lf 6509830169) (lf 6509830169)) (node (lf 11953868503918561476612) (lf 7231862344203410636812) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15906726059)) (node (node (lf 10268778629) (lf 1008923975214694486) (lf 10268778629) (lf 10268778629)) (node (lf 7046897705) (lf 963883575726948428) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770998018190) (lf 7453250299084138692628) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17181909176)) (node (node (lf 1204243) (lf 9150512881256066826256) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 882782499154460684) (lf 12550856883) (lf 12550856883)) (node (lf 5839167513) (lf 6936741474914936373286) (lf 5839167513) (lf 5839167513)) (lf 3195139)) (node (node (lf 828746454143238280) (lf 9297915703657241051164) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184537) (lf 111058459811914) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 8707746009480191049784) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 1335435) (lf 1134996725959720976) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 1008901980485681198) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 7305676342096147333132) (lf 127008023109831) (lf 127008023109831)) (lf 1958095)) (node (node (lf 11476885643) (lf 6420169578360718196752) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532267569981440010) (lf 1117015860944044108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102158438020456222074355730) (lf 6936723459416915230756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 68727329235005)) (node (node (lf 15944596496389) (lf 8264843990133075312664) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416491669) (lf 81371645861908) (lf 12416491669) (lf 12416491669)) (node (lf 120410684874907) (lf 909818391173873702) (lf 120410684874907) (lf 120410684874907)) (lf 3277077)) (node (node (lf 1286173) (lf 1134992876326453276) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 6789032397843495747592) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 8117450201319434911804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293521))) (node (node (node (lf 11074084997) (lf 1116985077504344104) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546759) (lf 7600923349557583544374) (lf 30239321546759) (lf 30239321546759)) (node (lf 129206509461643) (lf 7231970430594467725324) (lf 129206509461643) (lf 129206509461643)) (lf 7986896947)) (node (node (lf 85771571798148) (lf 6862972500923845558288) (lf 85771571798148) (lf 85771571798148)) (node (lf 499725) (lf 9298276019115222040654) (lf 499725) (lf 499725)) (node (lf 5704933445) (lf 8707628904894762926116) (lf 5704933445) (lf 5704933445)) (lf 1007711)) (node (node (lf 14295441557) (lf 7600842268271616311320) (lf 14295441557) (lf 14295441557)) (node (lf 100617327796375) (lf 860290894329774122) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 7305757423382114566186) (lf 53332555767837) (lf 53332555767837)) (lf 3326245)) (node (node (lf 121506840682637) (lf 9297942731852075089960) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559197) (lf 7453250292487068925960) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 103361878491196) (lf 7047258181) (lf 7047258181)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 105564055633984) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 1008911876090331200) (lf 1384489) (lf 1384489)) (node (lf 59929625501773) (lf 76973599227916) (lf 59929625501773) (lf 59929625501773)) (lf 16577880247)) (node (node (lf 1187857) (lf 9150422809263519252496) (lf 1187857) (lf 1187857)) (node (lf 532527) (lf 129755190755423) (lf 532527) (lf 532527)) (node (lf 121510330785989) (lf 7748515306650433257508) (lf 121510330785989) (lf 121510330785989)) (lf 8658067521)) (node (node (lf 7896026202252887867526) (lf 1134990677303197720) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279021593) (lf 103361878417468) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218653) (lf 1062942978333311018) (lf 139103322218653) (lf 139103322218653)) (lf 3309881)) (node (node (lf 1319063) (lf 1008898681950797864) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 846751503716155400) (lf 141300197728441) (lf 141300197728441)) (lf 16577781959) (lf 3342697)))) (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 9150422825756193669166) (lf 10805813401) (lf 10805813401)) (node (lf 14295801989) (lf 738667311682322444) (lf 14295801989) (lf 14295801989)) (lf 16846250155)) (node (node (lf 11342585993) (lf 6198790635077291409424) (lf 11342585993) (lf 11342585993)) (node (lf 92919941079177) (lf 1135020364117164108) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412305) (lf 765693308298412052) (lf 53331750412305) (lf 53331750412305)) (lf 16980599027)) (node (node (lf 5570207763) (lf 9150539902853831098384) (lf 5570207763) (lf 5570207763)) (node (lf 16308986035) (lf 990868890211549196) (lf 16308986035) (lf 16308986035)) (node (lf 8120967253) (lf 6936777503711955402790) (lf 8120967253) (lf 8120967253)) (lf 3318163)) (node (node (lf 6107144219) (lf 7600842270470639566876) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 115456506323026) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 945857082321141816) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293511))) (node (node (node (lf 872488965) (lf 878297595049787416) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 8265069182209072152622) (lf 1368227) (lf 1368227)) (node (lf 13289160840) (lf 765688909446594572) (lf 13289160840) (lf 13289160840)) (lf 16040911055)) (node (node (lf 1946296333) (lf 8264843985735028801552) (lf 1946296333) (lf 1946296333)) (node (lf 837765199679471754) (lf 8265096221399022469198) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361361107) (lf 8117315080136474017828) (lf 133605361361107) (lf 133605361361107)) (lf 139105067180253)) (node (node (lf 10182981046450943836164) (lf 6715371531134182948888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103366442500244) (lf 891802892548751396) (lf 103366442500244) (lf 103366442500244)) (node (lf 9224371956933029609626) (lf 91267250585638) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424537)) (node (node (lf 51131384569877) (lf 9150512887853136592924) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124061) (lf 6272631650169745866760) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 909830484191166524) (lf 1876163) (lf 1876163)) (lf 3277139))) (node (node (node (lf 13221601413) (lf 878307492130979886) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 9298023804341949300790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 7748479264659274694668) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16846315731)) (node (node (lf 5301723147) (lf 7822203192758487072784) (lf 5301723147) (lf 5301723147)) (node (lf 11068532865973654683660) (lf 9150566961834990714964) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 51132995624981) (lf 828752498369429540) (lf 51132995624981) (lf 51132995624981)) (lf 2105583)) (node (node (lf 7822122132367603810436) (lf 9150368770466037219352) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 891810589130145842) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556749) (lf 846770195413827626) (lf 68725718556749) (lf 68725718556749)) (lf 3326247)) (node (node (lf 121508719730837) (lf 7084387486198430908456) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898730652) (lf 8707628889501600137224) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315693605) (lf 107759925002308) (lf 7315693605) (lf 7315693605)) (lf 3473761))) (node (node (node (lf 13356032135) (lf 1116998271643877440) (lf 13356032135) (lf 13356032135)) (node (lf 3825541159) (lf 8043708263219759530048) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 1062926485658894348) (lf 51132458639373) (lf 51132458639373)) (lf 2039929)) (node (node (lf 44531361882121) (lf 7896071233846752313360) (lf 44531361882121) (lf 44531361882121)) (node (lf 335889) (lf 846751503112175624) (lf 335889) (lf 335889)) (node (lf 120960574963908) (lf 8707755005684329529380) (lf 120960574963908) (lf 120960574963908)) (lf 17249050873)) (node (node (lf 1677893641) (lf 9298086838244058185752) (lf 1677893641) (lf 1677893641)) (node (lf 12416639129) (lf 990899676537126980) (lf 12416639129) (lf 12416639129)) (node (lf 9298167940976811344028) (lf 97864320352306) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3522875)) (node (node (lf 1269911) (lf 9150512894450206359592) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 1062924286098735112) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1621361843598311524) (lf 3178869)))) (node (node (node (node (lf 1138821) (lf 734172510832263184) (lf 1138821) (lf 1138821)) (node (lf 10805780625) (lf 7896071250339426730030) (lf 10805780625) (lf 10805780625)) (node (lf 12027664488512300269574) (lf 6789149493632830849036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13429788191944845590604)) (node (node (lf 5033271307) (lf 7084234350616960499728) (lf 5033271307) (lf 5033271307)) (node (lf 101166412513444) (lf 1117009263874179148) (lf 101166412513444) (lf 101166412513444)) (node (lf 1513254010252525584) (lf 8707691946493453205524) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 16846315739)) (node (node (lf 12013707411) (lf 9298122862643030704144) (lf 12013707411) (lf 12013707411)) (node (lf 12685090995) (lf 738671709124853780) (lf 12685090995) (lf 12685090995)) (node (lf 1549304248956272724) (lf 828753597881057318) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3211529)) (node (node (lf 12550643867) (lf 8264979100320919928860) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 129749620686943) (lf 103916399648939) (lf 103916399648939)) (node (lf 140752589668512) (lf 945857083797553208) (lf 140752589668512) (lf 140752589668512)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 819744752848519196) (lf 1409392645) (lf 1409392645)) (node (lf 2751766533) (lf 9150539919346505515054) (lf 2751766533) (lf 2751766533)) (node (lf 1663051) (lf 8707664920497642422284) (lf 1663051) (lf 1663051)) (lf 17181819116)) (node (node (lf 81000833945388945089052676) (lf 6862945479326081286160) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 352293) (lf 8265105228598277226574) (lf 352293) (lf 352293)) (node (lf 133605092909203) (lf 6789167521225479897124) (lf 133605092909203) (lf 133605092909203)) (lf 139104127525053)) (node (node (lf 10537312403) (lf 7822176175558769311768) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 90166933315620) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 6936804527508742930474) (lf 53332555817037) (lf 53332555817037)) (lf 3490077)) (node (node (lf 85837127663781805736280076) (lf 9150593952646429409308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389140541) (lf 738665112659066888) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 990895278289190972) (lf 1990891) (lf 1990891)) (lf 3227993))) (node (node (node (lf 1105927) (lf 981880387217866798) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 8265006138411358617658) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921869) (lf 846753703544717324) (lf 44535388921869) (lf 44535388921869)) (lf 13724918087124272316500)) (node (node (lf 11745239183) (lf 9297942718657935556624) (lf 11745239183) (lf 11745239183)) (node (lf 7449468967) (lf 9150593984532266614870) (lf 7449468967) (lf 7449468967)) (node (lf 6241820741) (lf 7305757420083579682852) (lf 6241820741) (lf 6241820741)) (lf 2056431)) (node (node (lf 10268893319) (lf 7084387477402337886232) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 882806688410271800) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890978005) (lf 909820588586516522) (lf 123709890978005) (lf 123709890978005)) (lf 3162419)) (node (node (lf 8117414157133615939732) (lf 864783492532666408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516143) (lf 7231952413996934955016) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 7785480272) (lf 15906676901) (lf 15906676901)) (lf 3195235))) (node (node (node (lf 9740061028098481635332) (lf 119857706909772) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 9150539929242110165056) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806795) (lf 7748371182666264117268) (lf 61028331806795) (lf 61028331806795)) (lf 8121131065)) (node (node (lf 79724190736521) (lf 9298023783451228373008) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 74773770788872) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 990882084149657636) (lf 135804116164807) (lf 135804116164807)) (lf 2105593)) (node (node (lf 84626873552489231146975240) (lf 9150566928849641881624) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 909835982755938374) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 846777891995222072) (lf 794719) (lf 794719)) (lf 3506497)) (node (node (lf 8191210140627507527822) (lf 9150539916047970631720) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 6936642381429482881036) (lf 614467) (lf 614467)) (lf 1621361843598311464) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 864780748316999696) (lf 1138823) (lf 1138823)) (node (lf 15100813457) (lf 9298023799943902789678) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 6567806579146423091212) (lf 15503843527) (lf 15503843527)) (lf 1957999)) (node (node (lf 11476770955) (lf 8264825971336519286800) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 1135024762163740748) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 846758101591228436) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846119099)) (node (node (lf 14161240211) (lf 6198808653873847435288) (lf 14161240211) (lf 14161240211)) (node (lf 12685041813) (lf 945837291984273428) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357895706) (lf 846767996390572070) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326221)) (node (node (lf 12550627467) (lf 9150449837458353291292) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 129750157590623) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 101162855235640) (lf 876647) (lf 876647)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 1116982328255512604) (lf 4630683653) (lf 4630683653)) (node (lf 15369314469) (lf 9150566940944269787182) (lf 15369314469) (lf 15369314469)) (node (lf 99740291179273090748661770) (lf 7453313345080875483148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2097388)) (node (node (lf 702640716170477700) (lf 8043537100045640073232) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4093992997) (lf 9150566958536455831630) (lf 4093992997) (lf 4093992997)) (node (lf 8929206032956583854226) (lf 7453250307880231714852) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1139548160517701820)) (node (node (lf 10537345173) (lf 9297915701458217795608) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730988573316399126) (lf 90167738884132) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398229021) (lf 8117396148228301717546) (lf 51133398229021) (lf 51133398229021)) (lf 3490079)) (node (node (lf 103914386186381) (lf 783718699239850024) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 6936723444023752441864) (lf 106115557187741) (lf 106115557187741)) (node (lf 8929278100447367282850) (lf 8707809062073997606972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 1116988376039227438) (lf 4765048839) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 8265105217603160948794) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625469003) (lf 909804097522712588) (lf 59929625469003) (lf 59929625469003)) (lf 16712130791)) (node (node (lf 11745222791) (lf 9150404794865009737744) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260774) (lf 9298276025712291807322) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852433429) (lf 846766896878944292) (lf 7852433429) (lf 7852433429)) (lf 9445859000902036996286)) (node (node (lf 14429642899) (lf 8265006119719660945432) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136281) (lf 105015709433912) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 8707854088174666743850) (lf 121510733455517) (lf 121510733455517)) (lf 3424567)) (node (node (lf 221207) (lf 9150449844055423057960) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 7453331357280361742344) (lf 1564847) (lf 1564847)) (lf 7047274535) (lf 3211625))) (node (node (node (lf 9731907719) (lf 1008919579315667022) (lf 9731907719) (lf 9731907719)) (node (lf 31338833158153) (lf 9150593972437638709312) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 6936723450620822208532) (lf 113813078204559) (lf 113813078204559)) (lf 140754200477880)) (node (node (lf 79724123619464) (lf 1116971880478769168) (lf 79724123619464) (lf 79724123619464)) (node (lf 11289920815357227327522) (lf 738667311078342668) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108007568553951382) (lf 990882084955062308) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105537)) (node (node (lf 101715631349897) (lf 7084306414808068325404) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 1062958370959122502) (lf 12416524441) (lf 12416524441)) (node (lf 1843423) (lf 7453367412465659838520) (lf 1843423) (lf 1843423)) (lf 3227973)) (node (node (lf 4362346525) (lf 9150593959243499175976) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 6272631652368769122316) (lf 1663171) (lf 1663171)) (lf 7181262891) (lf 3375485))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 7084387489496965791790) (lf 4362346513) (lf 4362346513)) (node (lf 11953940561512599404548) (lf 7305649320498383061004) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040943819)) (node (node (lf 11342520453) (lf 1117010366271782998) (lf 11342520453) (lf 11342520453)) (node (lf 7046766601) (lf 981897974504865868) (lf 7046766601) (lf 7046766601)) (node (lf 8781650092016033906830) (lf 8117333085738890510356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389615707)) (node (node (lf 1543675923) (lf 9298086833846011674640) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 891789698409218060) (lf 12282388627) (lf 12282388627)) (node (lf 8120967255) (lf 765703203097755686) (lf 8120967255) (lf 8120967255)) (lf 3219847)) (node (node (lf 828750302635278472) (lf 6862972507520915324956) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614182553) (lf 990907373118521426) (lf 136901614182553) (lf 136901614182553)) (node (lf 6510321745) (lf 882806689819557944) (lf 6510321745) (lf 6510321745)) (lf 3211591))) (node (node (node (lf 1597579) (lf 734172511369134104) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 1116988373153185838) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 7453250294686092181516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1958063)) (node (node (lf 13624369291) (lf 7084252365015470014480) (lf 13624369291) (lf 13624369291)) (node (lf 102816082649227) (lf 1135043453861691468) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 7231871364596804927524) (lf 120410953392339) (lf 120410953392339)) (lf 68726792364093)) (node (node (lf 46731190542357) (lf 9150287705672744402968) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684927125) (lf 860280998322323492) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956933029675210) (lf 91266445082662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326229)) (node (node (lf 15944730714125) (lf 7822347314543632957468) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362575931) (lf 6936606350433440595976) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 8707746011679214305340) (lf 1892581) (lf 1892581)) (lf 3342673))) (node (node (node (lf 13221568645) (lf 819750800632234030) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 7822284278442500816950) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768011) (lf 7305757406889440149516) (lf 129207314768011) (lf 129207314768011)) (lf 8255332403)) (node (node (lf 1171471) (lf 7084333429808762830864) (lf 1171471) (lf 1171471)) (node (lf 892989) (lf 8043744303011894837332) (lf 892989) (lf 892989)) (node (lf 7852433491) (lf 765702104391434276) (lf 7852433491) (lf 7852433491)) (lf 115457138689183988937637950)) (node (node (lf 10537312389) (lf 7822203197156533583896) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 882798991828877354) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 7453331375972059414570) (lf 68725987057741) (lf 68725987057741)) (lf 3162407)) (node (node (lf 121508719763613) (lf 7084369471799921393704) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980123837) (lf 765686708812726280) (lf 16980123837) (lf 16980123837)) (node (lf 7047258149) (lf 1062952873937961020) (lf 7047258149) (lf 7047258149)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 927847087293972544) (lf 11208351879) (lf 11208351879)) (node (lf 2751782949) (lf 1116998268757835840) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 990868890815528972) (lf 51132727140365) (lf 51132727140365)) (lf 16577781975)) (node (node (lf 1140973581) (lf 864770298393133072) (lf 1140973581) (lf 1140973581)) (node (lf 385041) (lf 630578720997998600) (lf 385041) (lf 385041)) (node (lf 121510330785941) (lf 8117450188125295378468) (lf 121510330785941) (lf 121510330785941)) (lf 8658034785)) (node (node (lf 1253401) (lf 7896134288639582126104) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617518104) (lf 891820484734795844) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 139103053717661) (lf 6936804531906789441586) (lf 139103053717661) (lf 139103053717661)) (lf 3359035)) (node (node (lf 1319055) (lf 1116985074618302504) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 8707709954294892953608) (lf 869299194305118368) (lf 869299194305118368)) (lf 16577781927) (lf 3195245)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 864786791067549742) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 8707601870102859120652) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15772246187)) (node (node (lf 11342651529) (lf 6420151563962208682000) (lf 11342651529) (lf 11342651529)) (node (lf 101716168335497) (lf 963886874261880908) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750395921) (lf 6936777493816350752788) (lf 53331750395921) (lf 53331750395921)) (lf 16980599019)) (node (node (lf 5570453523) (lf 8043744265628499492880) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 76972794044428) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510256153) (lf 801732000116785190) (lf 6510256153) (lf 6510256153)) (lf 3326211)) (node (node (lf 6107389979) (lf 8043564128240474112028) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487963) (lf 120953259155548) (lf 33539064487963) (lf 33539064487963)) (node (lf 140752589668572) (lf 990893079265935416) (lf 140752589668572) (lf 140752589668572)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 756694358065217564) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 9150512897748741242926) (lf 1400995) (lf 1400995)) (node (lf 13289160840) (lf 8707628891700623392780) (lf 13289160840) (lf 13289160840)) (lf 16040911023)) (node (node (lf 42333143965709) (lf 9150287701274697891856) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944579064422562) (lf 9150539936938691559502) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410819158163) (lf 747687705076613156) (lf 120410819158163) (lf 120410819158163)) (lf 139105067180221)) (node (node (lf 10182981046451145187332) (lf 6862945483724127797272) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 101167016476820) (lf 909817291058266148) (lf 101167016476820) (lf 101167016476820)) (node (lf 9224371956382669815962) (lf 6936777505910978658346) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375389)) (node (node (lf 51131384569869) (lf 8043744272225569259548) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389107771) (lf 6789140484234552836104) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 8117477222917199183932) (lf 1876131) (lf 1876131)) (lf 3293523))) (node (node (node (lf 11074183301) (lf 95668450983982) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 9150512902146787754038) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 8117414146134136815628) (lf 44535388921925) (lf 44535388921925)) (lf 16309182643)) (node (node (lf 5301985295) (lf 8043564121643404345360) (lf 5301985295) (lf 5301985295)) (node (lf 1433647) (lf 9298276022413756923988) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 8707691955289546227748) (lf 64327135158341) (lf 64327135158341)) (lf 2105567)) (node (node (lf 3691192343) (lf 9297942723055982067736) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 909824987639660594) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995575837) (lf 8707709972986590625834) (lf 51132995575837) (lf 51132995575837)) (lf 3162411)) (node (node (lf 121508719730829) (lf 7600896320263237877800) (lf 121508719730829) (lf 121508719730829)) (node (lf 532543) (lf 765686711228645384) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 990902974870585418) (lf 7852564549) (lf 7852564549)) (lf 3490145))) (node (node (node (lf 1122313) (lf 1116999922857476160) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 9150512907644345892928) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939107644646129676) (lf 6272631656766815633428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121147449)) (node (node (lf 5435957261) (lf 8043645186436697161744) (lf 5435957261) (lf 5435957261)) (node (lf 532497) (lf 882780300131205128) (lf 532497) (lf 532497)) (node (lf 120960574963860) (lf 8117477209723059650596) (lf 120960574963860) (lf 120960574963860)) (lf 2105597)) (node (node (lf 3825410069) (lf 8043744270026546003992) (lf 3825410069) (lf 3825410069)) (node (lf 16711622839) (lf 107759119622212) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 7231970454783723536440) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3350935)) (node (node (lf 1269903) (lf 9298086847040151207976) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 6051198665889813790732) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13282196222757368004648) (lf 3195253)))) (node (node (node (node (lf 1204357) (lf 756694357259911184) (lf 1204357) (lf 1204357)) (node (lf 12953329817) (lf 8043645202929371578414) (lf 12953329817) (lf 12953329817)) (node (lf 12027736546106338197510) (lf 6936723446222775697420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980484331)) (node (node (lf 5033517067) (lf 684626313297985552) (lf 5033517067) (lf 5033517067)) (node (lf 92919873962120) (lf 1135023662652096588) (lf 92919873962120) (lf 92919873962120)) (node (lf 1513262256791076880) (lf 7231970434992514236436) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16846315707)) (node (node (lf 14161191059) (lf 9150593946049359642640) (lf 14161191059) (lf 14161191059)) (node (lf 12416606373) (lf 882786897200971796) (lf 12416606373) (lf 12416606373)) (node (lf 1549291054145634328) (lf 828753598686363686) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3260681)) (node (node (lf 14698127515) (lf 9150422815860589019164) (lf 14698127515) (lf 14698127515)) (node (lf 103916399583387) (lf 7785480255) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 945857084602859576) (lf 843877) (lf 843877)) (lf 3359055))) (node (node (node (lf 2483134469) (lf 837759151358033948) (lf 2483134469) (lf 2483134469)) (node (lf 6778331173) (lf 8265105211006091182126) (lf 6778331173) (lf 6778331173)) (node (lf 50033081294923) (lf 6936804511016068513804) (lf 50033081294923) (lf 50033081294923)) (lf 1949932)) (node (node (lf 86321394720907) (lf 7084306408210998558736) (lf 86321394720907) (lf 86321394720907)) (node (lf 499755) (lf 9150548944137946316878) (lf 499755) (lf 499755)) (node (lf 8929206034056162730178) (lf 6936741473815424745508) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1153060609606910172)) (node (node (lf 117108525670547) (lf 7895963151853741735960) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 90166933577764) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 7231952432688632627242) (lf 68725987057755) (lf 68725987057755)) (lf 3522845)) (node (node (lf 85837127663781805736230924) (lf 9298167905236374257692) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 8707601867903835865096) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 103361072988220) (lf 1925283) (lf 1925283)) (lf 3277145))) (node (node (node (lf 2617319431) (lf 1008901984982138926) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 9150449853951027707962) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132458688581) (lf 7453367388276404027404) (lf 51132458688581) (lf 51132458688581)) (lf 13724936101522781798484)) (node (node (lf 13892722831) (lf 7084369458605781860368) (lf 13892722831) (lf 13892722831)) (node (lf 96218744414351) (lf 9298167937122211463254) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852499029) (lf 7453331372673524531236) (lf 7852499029) (lf 7852499029)) (lf 2023663)) (node (node (lf 12282175639) (lf 864774696439644184) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 105015709335608) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 909820590197129258) (lf 139103322218715) (lf 139103322218715)) (lf 3195187)) (node (node (lf 8117414155484147122316) (lf 7600923341861002149928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581247) (lf 828737105206640648) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 115456506396754) (lf 15369543845) (lf 15369543845)) (lf 3309923))) (node (node (node (lf 9740061028098951421958) (lf 123156241842252) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3825541157) (lf 8043744292016778559552) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139599) (lf 8117306064141126238228) (lf 44535523139599) (lf 44535523139599)) (lf 8658034745)) (node (node (lf 88520417976457) (lf 954842291477512208) (lf 88520417976457) (lf 88520417976457)) (node (lf 32439284424723) (lf 1062924286098661384) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 90166933454884) (lf 118211661586583) (lf 118211661586583)) (lf 17249018081)) (node (node (lf 84122774184073) (lf 9150593950447406153752) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526441) (lf 945864779774967878) (lf 12953526441) (lf 12953526441)) (node (lf 778331) (lf 8707709980683172020280) (lf 778331) (lf 778331)) (lf 3547567)) (node (node (lf 1318945) (lf 9298113868637915480104) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 666609717644263436) (lf 680003) (lf 680003)) (lf 1621361843598295080) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 878307490117713936) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 927837185985052718) (lf 15101075617) (lf 15101075617)) (node (lf 13893165191) (lf 6789167508031340363788) (lf 13893165191) (lf 13893165191)) (lf 7449731119)) (node (node (lf 13624254603) (lf 9150269686876188377104) (lf 13624254603) (lf 13624254603)) (node (lf 3959808043) (lf 1008926169741606988) (lf 3959808043) (lf 3959808043)) (node (lf 102157552558725185994768402) (lf 81371645935636) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2072701)) (node (node (lf 14161436819) (lf 6420169582758764707864) (lf 14161436819) (lf 14161436819)) (node (lf 12013838485) (lf 990873288258060308) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825607806998102042) (lf 8707709970787567370278) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457297)) (node (node (lf 14698111115) (lf 963856087936237596) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 5460866824533992112136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 1062950674914705464) (lf 942183) (lf 942183)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 783718705078321192) (lf 4630814725) (lf 4630814725)) (node (lf 1026913085091496068) (lf 9150593962542034059310) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291233317385788735498) (lf 828739302619283468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1990771)) (node (node (lf 79174300680324) (lf 8264898028930557345808) (lf 79174300680324) (lf 79174300680324)) (node (lf 499749) (lf 9298140911126400680014) (lf 499749) (lf 499749)) (node (lf 8929206034056095482002) (lf 765702101975515172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1153060608667254972)) (node (node (lf 117108525703317) (lf 6862972505321892069400) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957927) (lf 882796792805621798) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 828755796904312874) (lf 68725718605853) (lf 68725718605853)) (lf 3195173)) (node (node (lf 88521223348365) (lf 7600842277067709333544) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472891) (lf 6567806576947399835656) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 990895279094595644) (lf 1876069) (lf 1876069)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 1116999921649516590) (lf 9597689991) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 9298167921729048674362) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140421) (lf 8707773006888699510796) (lf 51132727140421) (lf 51132727140421)) (lf 16712130775)) (node (node (lf 13892706439) (lf 7084387473004291375120) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260750) (lf 9298276029010826690656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 8707709969688055742500) (lf 51132995510293) (lf 51132995510293)) (lf 2105473)) (node (node (lf 12282159239) (lf 9150449835259330035736) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 101162855161912) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 990885384295252010) (lf 139103053766813) (lf 139103053766813)) (lf 3178809)) (node (node (lf 778267) (lf 9298023796645367906344) (lf 778267) (lf 778267)) (node (lf 1581121) (lf 846751502105542664) (lf 1581121) (lf 1581121)) (lf 6912794663) (lf 3228009))) (node (node (node (lf 11342520455) (lf 1117005968225271886) (lf 11342520455) (lf 11342520455)) (node (lf 57728185999397) (lf 9298167925027583557696) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998051014) (lf 6567806583544469602324) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 140754200477880)) (node (node (lf 87970662170764) (lf 7822347307946563190800) (lf 87970662170764) (lf 87970662170764)) (node (lf 11289920813158002606098) (lf 765688908842614796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553853078) (lf 8707854084876131860516) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17248821441)) (node (node (lf 6789122479188201341064) (lf 8043537106642709839900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 108859436556358) (lf 16711622825) (lf 16711622825)) (node (lf 1827035) (lf 882806687403638840) (lf 1827035) (lf 1827035)) (lf 3260741)) (node (node (lf 6509830173) (lf 9298167911833444024360) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 6567779557548658819084) (lf 1728707) (lf 1728707)) (lf 16040960235) (lf 3391869))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 6509830161) (lf 7600896323561772761134) (lf 6509830161) (lf 6509830161)) (node (lf 11953940565910645915652) (lf 7453223273088327909388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040943787)) (node (node (lf 92919001391241) (lf 1008926174237950042) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 1008919572671742028) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412365) (lf 765693307493105684) (lf 53331750412365) (lf 53331750412365)) (lf 8389615675)) (node (node (lf 1812111379) (lf 7896161305839299887120) (lf 1812111379) (lf 1812111379)) (node (lf 16308953267) (lf 909804096918732812) (lf 16308953267) (lf 16308953267)) (node (lf 6510272537) (lf 8707628905994274553894) (lf 6510272537) (lf 6510272537)) (lf 3285391)) (node (node (lf 828750302635262088) (lf 7084333436405832597532) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9150449853405433495704) (lf 115455701016658) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 8657838161) (lf 8707755016679445807160) (lf 8657838161) (lf 8657838161)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 756694357796782104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 1135002771931103278) (lf 417827) (lf 417827)) (node (lf 13356277897) (lf 765688907835981836) (lf 13356277897) (lf 13356277897)) (lf 16040943823)) (node (node (lf 13624500363) (lf 7600761199080276983824) (lf 13624500363) (lf 13624500363)) (node (lf 129205167055019) (lf 7896161339924160348238) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092925651) (lf 7453232293481722200100) (lf 133605092925651) (lf 133605092925651)) (lf 114852675792889672121417788)) (node (node (lf 10182981046451145187346) (lf 9297861658262689251352) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 846777896962130068) (lf 860290893927120932) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8191345281055680184474) (lf 945847188192903206) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375385)) (node (node (lf 33537050976269) (lf 7896134290838605381660) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 8707493781512778776584) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 882808888842813500) (lf 1925349) (lf 1925349)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 837765199141748782) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 8265006136212335362102) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173398212802) (lf 7453331359479384997900) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7718199347)) (node (node (lf 1140973575) (lf 783705505100316688) (lf 1140973575) (lf 1140973575)) (node (lf 892941) (lf 8265105231896812109908) (lf 892941) (lf 892941)) (node (lf 5704933397) (lf 801730900605157412) (lf 5704933397) (lf 5704933397)) (lf 2105595)) (node (node (lf 14295474325) (lf 7895990173451506008088) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 93464864358442) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555702301) (lf 846770193803214890) (lf 53332555702301) (lf 53332555702301)) (lf 3211559)) (node (node (lf 103914386137229) (lf 8264961092519480180776) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472861) (lf 8117333079141820743688) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 8707854102468317904964) (lf 7852630117) (lf 7852630117)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 981890282822516800) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 7822347334334842257472) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 1062926485121990668) (lf 59928820162573) (lf 59928820162573)) (lf 16577781943)) (node (node (lf 1140973577) (lf 7600923328666862616592) (lf 1140973577) (lf 1140973577)) (node (lf 4362461201) (lf 666607518017028104) (lf 4362461201) (lf 4362461201)) (node (lf 117112149942421) (lf 882795693897973796) (lf 117112149942421) (lf 117112149942421)) (lf 8658034753)) (node (node (lf 3825410071) (lf 8043708241229526974488) (lf 3825410071) (lf 3825410071)) (node (lf 12953526455) (lf 909834883244310596) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520916) (lf 828760194950823986) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3391803)) (node (node (lf 1564833) (lf 1134999473396219944) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 846751504521461768) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15503777959) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 7600923345159537033262) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 738667312487628812) (lf 1630279) (lf 1630279)) (lf 1941613)) (node (node (lf 6198790635083801870468) (lf 6715299469142098378768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 981901273039798348) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513262256791076940) (lf 6936804515414115024916) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 16980599003)) (node (node (lf 10134659219) (lf 8265105194513416765456) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 1062926485121916940) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120868889) (lf 6936804525309719674918) (lf 8120868889) (lf 8120868889)) (lf 3350935)) (node (node (lf 10537361555) (lf 8264925057125391384604) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 1062970465587028060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958095008) (lf 101162049732664) (lf 123709958095008) (lf 123709958095008)) (lf 3162443))) (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 9298086850338686091310) (lf 1466531) (lf 1466531)) (node (lf 1622152) (lf 765688910251900940) (lf 1622152) (lf 1622152)) (lf 16040714415)) (node (node (lf 5167521805) (lf 9297861653864642740240) (lf 5167521805) (lf 5167521805)) (node (lf 1053937981793255562) (lf 9298113889528636407886) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361377491) (lf 747687705881919524) (lf 133605361377491) (lf 133605361377491)) (lf 141304224653533)) (node (node (lf 86321931657363) (lf 7084306412609045069848) (lf 86321931657363) (lf 86321931657363)) (node (lf 103366039732372) (lf 945846088077295652) (lf 103366039732372) (lf 103366039732372)) (node (lf 1810525) (lf 801734199140040746) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 85835946946058649289785356) (lf 8265105201110486532124) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 6936714436824497684488) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 909830485801779260) (lf 1925351) (lf 1925351)) (lf 3178841))) (node (node (node (lf 13221666949) (lf 927837191689322542) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 864793388137316410) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132727140427) (lf 846753702739410956) (lf 51132727140427) (lf 51132727140427)) (lf 1126035163082014898)) (node (node (lf 9731956875) (lf 8264925050528321617936) (lf 9731956875) (lf 9731956875)) (node (lf 3154468903) (lf 8265123247394833252438) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 828752499174735908) (lf 46734814781461) (lf 46734814781461)) (lf 2105535)) (node (node (lf 5838675991) (lf 7084369463003828371480) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 1062947375842844722) (lf 1515577) (lf 1515577)) (node (lf 68725718491165) (lf 846770196219133994) (lf 68725718491165) (lf 68725718491165)) (lf 3391789)) (node (node (lf 6936696433977169445004) (lf 8264979106917989695528) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 6936777487219280986120) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 111058459885642) (lf 6778560549) (lf 6778560549)) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 1135012670153392192) (lf 22541666230281) (lf 22541666230281)) (node (lf 7046766631) (lf 9298086860234290741312) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 7231862348601457147924) (lf 1695823) (lf 1695823)) (lf 8121131113)) (node (node (lf 5435957257) (lf 8265006115321614434320) (lf 5435957257) (lf 5435957257)) (node (lf 4362412049) (lf 945830694914506760) (lf 4362412049) (lf 4362412049)) (node (lf 117112082825364) (lf 909817291662245924) (lf 117112082825364) (lf 117112082825364)) (lf 17249050849)) (node (node (lf 3825475609) (lf 8265105198911463276568) (lf 3825475609) (lf 3825475609)) (node (lf 106115288719529) (lf 1062957271447494724) (lf 106115288719529) (lf 106115288719529)) (node (lf 1135030266232471708) (lf 846777890384609336) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3375425)) (node (node (lf 1237135) (lf 8043735271623384268840) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 6272559594774731063308) (lf 565315) (lf 565315)) (lf 1621353597059760168) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 783715955024183312) (lf 1335429) (lf 1335429)) (node (lf 15100813465) (lf 8265006131814288850990) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504384708614) (lf 747674510937079820) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16980484325)) (node (node (lf 9597722763) (lf 7822104113566684741648) (lf 9597722763) (lf 9597722763)) (node (lf 101166412513416) (lf 981902372551442508) (lf 101166412513416) (lf 101166412513416)) (node (lf 1513262256791060496) (lf 846758100785922068) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 16846250203)) (node (node (lf 12013723795) (lf 9298167898639304491024) (lf 12013723795) (lf 12013723795)) (node (lf 12416606357) (lf 891794096455729172) (lf 12416606357) (lf 12416606357)) (node (lf 1549304248956272664) (lf 7231970444888118886438) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3293449)) (node (node (lf 12550627475) (lf 7600923335263932383260) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 12818743400) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 990893080071340088) (lf 942181) (lf 942181)) (lf 3408207))) (node (node (node (lf 4630618117) (lf 864780749122306076) (lf 4630618117) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 9150548926545760272430) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385855918146) (lf 7231952416195958210572) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 17181819116)) (node (node (lf 86321394720901) (lf 756683907336044560) (lf 86321394720901) (lf 86321394720901)) (node (lf 352269) (lf 9298122896727891165262) (lf 352269) (lf 352269)) (node (lf 8043744303020015894674) (lf 7231889378995314442276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153060609606910140)) (node (node (lf 14295408787) (lf 8264898033328603856920) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 1062954526426628132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 7453313361573549899818) (lf 53332555816989) (lf 53332555816989)) (lf 3359007)) (node (node (lf 86322065875085) (lf 6862972514117985091624) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107741) (lf 6272640657369000624136) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 1062952873400860732) (lf 1990851) (lf 1990851)) (lf 3342681))) (node (node (node (lf 4764803079) (lf 1008901980485607470) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 1116994970222952506) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 882782498147827724) (lf 59928551710789) (lf 59928551710789)) (lf 8121147447)) (node (node (lf 11745222795) (lf 819734302119346192) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 9150593986731289870426) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433477) (lf 846766895268331556) (lf 7852433477) (lf 7852433477)) (lf 1958111)) (node (node (lf 14429659287) (lf 7600923333064909127704) (lf 14429659287) (lf 14429659287)) (node (lf 31339772715033) (lf 101162049855544) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890977949) (lf 1062942977796210730) (lf 123709890977949) (lf 123709890977949)) (lf 3309875)) (node (node (lf 8117414157133615890572) (lf 8043645199630836695080) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564859) (lf 8707691939896383438856) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 120954064535644) (lf 1892455) (lf 1892455)) (lf 3342691))) (node (node (node (lf 9740061028098951421956) (lf 981897979403911246) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 2751766537) (lf 8265123235300205346880) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929465358) (lf 738671709728833556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121032761)) (node (node (lf 720655664502898824) (lf 963849490866470928) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 63225878470707) (lf 74774576095240) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951430) (lf 1062939679261327396) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249018049)) (node (node (lf 101715094462601) (lf 9298275989428408090648) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 990900776048754758) (lf 12953526425) (lf 12953526425)) (node (lf 778327) (lf 846777892800528440) (lf 778327) (lf 778327)) (lf 3178821)) (node (node (lf 2214830105) (lf 8265105207707556298792) (lf 2214830105) (lf 2214830105)) (node (lf 1614019) (lf 8707529812508821061644) (lf 1614019) (lf 1614019)) (lf 1925227) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1008895936393117712) (lf 1335431) (lf 1335431)) (node (lf 8265006124671490523280) (lf 954858784151928878) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15503909063) (lf 6936741460621285212172) (lf 15503909063) (lf 15503909063)) (lf 1958123)) (node (node (lf 11476787339) (lf 9297843639466133225488) (lf 11476787339) (lf 11476787339)) (node (lf 3959775243) (lf 1117012562409111628) (lf 3959775243) (lf 3959775243)) (node (lf 102158438002440724053245970) (lf 6272640672762163413028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727329366109)) (node (node (lf 7748434236364146507923) (lf 7084252369413516525592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685090981) (lf 81370840555540) (lf 12685090981) (lf 12685090981)) (node (lf 121510733439179) (lf 846767997195878438) (lf 121510733439179) (lf 121510733439179)) (lf 3490065)) (node (node (lf 14698373275) (lf 981870486714155036) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 6051162634893771505672) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843843) (lf 7453367414664683094076) (lf 843843) (lf 843843)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 864783498371137576) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 9298167915131978907694) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 828739304229896204) (lf 129207314800843) (lf 129207314800843)) (lf 7852679251)) (node (node (lf 85771571798154) (lf 9150341744470226436112) (lf 85771571798154) (lf 85771571798154)) (node (lf 303117) (lf 9150593980134220103758) (lf 303117) (lf 303117)) (node (lf 1744981) (lf 8117333094534983532580) (lf 1744981) (lf 1744981)) (lf 1056863)) (node (node (lf 10268876933) (lf 7084333434206809341976) (lf 10268876933) (lf 10268876933)) (node (lf 101717107859607) (lf 91266445205542) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767885) (lf 8707691958588081111082) (lf 53332555767885) (lf 53332555767885)) (lf 3260709)) (node (node (lf 103914654638229) (lf 8264925063722461151272) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107357) (lf 6789167505832317108232) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 8707854098070271393852) (lf 7315726437) (lf 7315726437)) (lf 3539291))) (node (node (node (lf 10134560903) (lf 1135002774548742190) (lf 10134560903) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 927847081589702720) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 990868890010124300) (lf 59928820162629) (lf 59928820162629)) (lf 16712130743)) (node (node (lf 13892968591) (lf 7600896307069098344464) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664227982) (lf 105012756471820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 7453367401470543560740) (lf 64327672045589) (lf 64327672045589)) (lf 8658067577)) (node (node (lf 14429642887) (lf 9298023787849274884120) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 882808887433527356) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218709) (lf 1062942977796407338) (lf 139103322218709) (lf 139103322218709)) (lf 3211577)) (node (node (lf 86441664369572614215221262) (lf 927833887450169384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575929) (lf 7748479262460251439112) (lf 4362575929) (lf 4362575929)) (lf 16040911047) (lf 3260777))) (node (node (node (lf 92918464454789) (lf 1135020366734786638) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 9298276011418640646208) (lf 57727112224777) (lf 57727112224777)) (node (lf 999912930287337614) (lf 6789167512429386874900) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712122552)) (node (node (lf 87970662170760) (lf 8043708236831480463376) (lf 87970662170760) (lf 87970662170760)) (node (lf 11289920815357025861650) (lf 801717705861644300) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510272597) (lf 1062939679261524004) (lf 6510272597) (lf 6510272597)) (lf 3162371)) (node (node (lf 720660063086346376) (lf 8264898035527627112476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288604825) (lf 111057654505546) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827031) (lf 7748515317645549535288) (lf 1827031) (lf 1827031)) (lf 3293509)) (node (node (lf 2214797329) (lf 9298275998224501112872) (lf 2214797329) (lf 2214797329)) (node (lf 1613893) (lf 6789140486433576091660) (lf 1613893) (lf 1613893)) (lf 16846266603) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p20613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77e39d81de8e6f1ce40ef470d8e6e077a007c70d001d1c26384800e8e071c0c00746ff8dfe003a720c04f09d2398a1c7c3cf071d0e461e783908a3b15d428e44798af211e221cc3f3087110de1f9843689430fd42504c6f87ee393a0cec57d0339164e1458c6e89970f5c265457b8af6164a71dc28b1c810fb610e83ec8eff08ac71d403587ee00d2028c3f700a115fe2bf877e9c8708b472144dd87ae137271fc3fd1c7d0fa61bb83e89c33179c70c4e2584323892708c3fb1c21382e1e78e0a9c2b0fec70a441787e2105a707c57d1c1d37be1ed8dee9bcf15746f342db87b60b6a242c58109090aae11682aa855f08b415742ad845a0ab2292c57d0a49398e1fb840c888f0fec223447f8b0211fa23ec58108f9120e2c08482868f0f641a3434b87b20d2a1a6c3d9069912d61fe84b487430f5c1d0439b87ae0e6a1ccc3d70731097e115825e84c308ac13042b1845a0ac225ec3fd097912de1fe84b684b708ac12d44fd8afe13f227dc57f09f50d161ec834486930f641a44de387ae378a188c22f062110961fc842488930fec224444b87f6112a25dc3fd097513de2bf84f689f315fc27c43e787aa0f9a1f2c3d507c914b62be852c8a5315f429445278afa149a295c57d0a55163e2bd858e8b1b15ec2c645918af61642726c3f91c9939862e98e169c6f08b471b43c7841e0f1a6f8c57f1be137d61ec8df49cbf189431c4e5d81fe1fd6032825c8e571fd439542dd84b6097c2f082dc9cb704543d5877f00cd396671684068eb71fd43ad4e57842603fa72ac653080e10243f84e5382122922728c20f07d5393e2e8840c9bdb185430b85ba833b06746f64e4d80d6179c21240db81b6035c013440787de101a725c68f0aba1ae2724c3db01a637ba671c1571c8931be11480431c76169406149c5831206c239ac7750e6925be109817c89971a441cd44c98992338c63784cb19c91406285850113ed253e287850b0a0225ba495c6210c3e16ea1acc359129e24bc1aa892a929f0d841ad89c486b30d8c1ac835f129d391e0308041011d38ae2ea8e2a98e71b2436886b494930fbc01d81291c5a101a1a8ca4906a12656639899b074a2652722c57f0cca107c27e41d78dda075c67c85ba9c870fec30685ba873b0f5c1ce4e41808601840474a4994920d741a989c89493276c1ab8a4880a30144206435192a224e41a8895c9c7f045425d4e3d99f238ee030825e99f317942f086da85fb089c17e4c75841605f2639c3ab0762295226ec6910739132626e8c73099231d226ec4dd099e33e20ebc6ed03ad12e61fe84b89c73174c06147178fc21f0c38b43e987aa08541e283e8873f0f5c1cf4e378c1a029c15842df87b60b7a71ac3d5041e0f92616cc2d183e0ae46284c2d858a0ad46164971858625c2719c62d0c5216ea201c3ef0805164e37c859287db1bf41f64e318b86101a63fc22905120d241304bbf977e05ac63f4e2f8da21b1c340477f82ae13ea204c7c30efd06a61f7846b035210247048e2d8f021c963b687249c5701440614de58bce3792714c3d50dfa08741f44e278dfa08741f54e2581a603f21e3c3c71c471bc41f54e218dc60f8270fc21907d51c8608087209c3b0fe42c0857f08491d4e37e8e1c82031fdc3a940fb8202079407d4e1d8af608742c9418781aa03e20c1c18303c6061a19bc3d1066d1c4e38987789c3700c4202406787f2019c06f84249c330cf46f24e178092030a397c57f02b2009c0c781f28d1b1f1c345c7ff0e5d08f6346868b0b75030e114823c817f02fc00980c284bb08ac12e4e15813a11226f2c22b1bc90dc61ea86f706e20fb2709c3d507d937a62c080df1bd1384604e844a89030fe416f848100d61092707c693095614a23e6c7730f9e1f32706c0470f56009a705c689031a0e3a0ebc61f0db507560ea81e103ad38262708109025508de2e28236882f177402d8416830b084c0c24e0780e21cf4389c7f90e25381631286368d071a4436d467f8d061b2433f4e03839a0302700c221046d37fe0e680c29bfb082c0c04dfb817206dc0de81f29bf303d405c4df78d4219526fac66902c20d226f9c17902ea07ca204c5cd007613842044df18cd2058427d473f82561c8e39f87e70e4537be31282de9bdb1a3c2944deb813602e20f4c1e903c613ec36d84a70c1616ea385c57b0b2518ee1fd870a8c6b18d4365863a8e17183405384488e0b170438987170e0a1c2c3f687e10ca616742f847ab8222043c0f947458f561d126f4c62f09011e3e1ed862f05bd1af61ed82dc8d771aec36386bc8f1705541b5817c8e971604240470f8e1e1d2a3a4c7490f861e2a3c1c7f70f1d1c063808782800f001c00085db04951eae3fb87d88e9b1fdc3a647078e0e1eaa004c0090002176420a47db8e0a1f6a3c2c7050f091d1e3fc874685b30f6c16c471d8fee1d120afc7cb0fd21c720acc15b02be009a0a9c15d02b2009a0a8c15302a2009a1f5c3d507d5379e34781950a513796035825e9bc70eec10783ea9bc31d9440387fa80ff01e403f80269bbf0b0415f82b3185925c616382b71a9913fe286850b09fe25c26eec90b121214144834bed8d9e1b1c0c9839c97531b3c3668b9d80ca01a40f9403580961032019c3ef09b2100a015c033006a00ac0178bec806b00cc5d48035173900ce016803300722e7a6edc20907c1) (ReplayFast.packedGroup 6 0x10ea796c27f04413c7e2e08f1e9e571c1c3c44f29805e0882793c5090a22243a792c911113a141c48a4f238af203340ef488f911e0d544494f2182d601ca78fc6410db12e5e1ec83db16b7179c035826096ab2d5433b8673172d2d565aa866f16b53c763008e109e37011c78cc1c91c413c5e2ec84109e2b147c7084f138a3e159a36cc66f09b6194a367c6d90d9e18e2788c8f105ca2862391c03902521c8c7004f0f87b20f6c030825a8fa70f3c34387d28eb31d643b74f0d845a08ac16d4f0b8de618ca784c6870d4d07e605681f90365382637c8e089e0f07943a54f058daa18ca781c51114a93c0610a83e48d37067c34d85289ddb1bac33e46fd819e0344013438f83121a1c1c7421d843a1bf26e6c533086a121c6e64e9b876e0a7474d4ee984320f540698e251dda1af416c86cb07d6384c1e183751dd13bfe3648ef69dfb153c73b4beb97d609dc67f4efb8b9e101a77cc3790dee384a73bc3af1ced2f56141827519fd2eb65d6828504ee332a5d6cbd504f22eb2776ce2501363bb277bc153004e0c141a44ef586120e72706c09b045a383219dc32d05e60cea19cc35b029a195c19c439183120ebc34383909de71a14405418f831e073a08cc11b023207ca4d8c6871cd9258e2a285470a6626c2493c4a509ed248649385450a922482493c9630a8e249a09bc137004d3bc60a381ce9cfb39f40aa831b03013bbe058891a9ddb1bec70f83b90562180c7024eeb878a388a774c36705ba1586008801b0181084610885610b1d2afe55f8915090e240a55fc48d09122afa773c3d7032607ca758c0dd0c463ac2772c193073d3b8e36386388c5f122c536413d827a05fa06fc62f01be120a770c1bf0f553b7e04d8eda9dbb022c07f4edb8c060aba398c6ed0fee0f1c3768e5f1bb61cc476d8a7b05c628f276dc487145a0b8c5364731944a0b8c53243918eca0e42395c03f0171039e25284fa81cb06241e781f901ce06bc07280e90e6e1cac0b940e78e621cb4395870d01ce05ca76cc05504993b4e3178ed29d931a1435349b39d9206c23e5c7cb1366153c55147cb8a9215144d047998f321f2a76bc16109f9202e370880a9dab036c16f4ed381be0b7a768cde91c6e203a37ec6fd0b213b3e36386cb0a563b360f6874a9d97200c0d94ec98e661da273bc1890d0e39dc0d94ec78b861012679cc5f057e33ca762c1ed0a55168e3ed85a2901f037c4074ec38fb61de2760c2110b1d3afe05382ae9d7b08442bd4ebb809631ba02ec04100ba009a75cc05d011d3ade0f680fe9d6b086c2bd4eb384361bbc3854eb1883a120a3ddc7bb0f8d3abe39987729d5b3a34203425784ae0c340134e1f8df6387a6edc6ef1bb51cbe05b872e9d33062474c4eab831e06440134ea9832e07ca74cc3af1d31388e10c8e228f2f1eec3cb4ea7886a187423b4ea5841e3a8e37d83ea9d4306241d381b29d3f1524370858a9d3b1b4c1cf4e9b83123a6634383909d2f180c1564e95857e309a749c6fb0c713a463f787709d1f04e409780268c530b6416f862905613a363a187809d1707bc0be4e898d1210d428d4e87811603ea742c0cd08f13a0e34d852c86ff08541bf8e129d0314b429584a50add39fe10980f69cfb05541a44e7b98120acc6134e79808e02ea73bc6a710071cd44014e7581aa03fa739c18d0d120e42738c155069539be030825c9cdb1b842a286111017202c2c54e6b84221c2a734c1950a5503e60f680f89ccf1a1428d471f8e3e1dca732c0d30d79376e2b18dda9cb7034c63f47cd8f9a162a727c155030138f60c481b29c6300fc710c09d0181386e10b870a9c13086c2c847298d161ca26fdc21b0e15376e108859098ff189435e480f8c5e1af2406c7070ef9202e35387ef0f8d0fb61ea83ec80bf083c709405d80ba017c0f947398e121ce2404c2151c25201e0ef87d68fff188c24147fd8b9a39523fcc41909f91fde31186388fe7189416d47e98fde1aa20f4c22d03d11f3e1ed8e5a83af08ac0eb448187b612023e1c0471bf51ef663f825c85bb08ac16e4775845638f2206c0311c610d661fd840c86a30d641a843cd879a388211bc3ef1c3506a601d81a88443088411b42f980763822151c22705f1089611282a2887b0fcc21e458b8ae6162a208c3f108210ce61e88338849b088c126424984460922125c2230495091e111824688770fcc21d433b87a20cea180c22706010bfe11382fe85f7089c17d449f879a376a1f0c3cd07c110161f78404806700ec019440187de10021fac3f5093d104e1f88412882b0fc420a449b87ea126a251c3f5094512761fa849c8a3715d428d44778af211da3b5c7750ed5077e3e781de8e671f3c39947938f9e1e4a3b6c7cf0f791c7e3e7871e801f1db400747518eda1d423a1c76d0e851c6e3b6871a8e331db438c47098f861c223d1c7c30f451eb63e187ac8f331fa43cc47ef8ffe1ff23ddc7ff0f751d9e3ff87668e9f1ffc3a747d3900e1f4a386c8070e191ee640387b88f2b201c3ca4765900e1d923acc8070eb11f9e3f387ee8f831f9c3e047b58fce1ed23b0c7e70ec11e7e3f9879e8f631fe43d8479d8ff21e723afc7f90ebd1f463fb87d08dff1fdc37f47a78fee1e9a362c80f0d89201640486c48faf203436247d590161b123e9c8050d89168e3e985a28fa31f442d1473b8fae168a39cc7d50b45)) (q (ReplayFast.packedGroup 6 0xdf433e455d8aba39a2453c8a11cf622b431a860f0c2e3f743a986230d9626c47e988e30dbe0dd41f38e13077207d446f8fe1114e02c477e48df91c2121c46f4fd391f2144444a49b1957e23ea48cc8c9090e233a471c905090e245a453c8ab090e229a456ce7b11421b2c7ee8919113a23ec7f08375115a0f9c1f681f707460ee41e288e3122924667f088a1017e18942d386cb04760dd41f383b9055a3f4c7e747298e5205ca471c8e3136224627f1c393055939ee45086230c4a169c36582e504763f841ba83e707da0ee41568a1d017e3f8c73d4a1d943a288c2448a2a943b122c2468a1c9bc73a946f183c7074624f44d8894c9fc702bc05589889fbb1b2c36a83810d01228631288a11fb725e445889b985d20b8446248b192f222c417188b492f30bac17682e5137122ce1818df4914318d431186250b4a183c2e985d10c2e3f6c7eb8fe1017e228417582e1111a231c46988d11146153c36f83b703ee02c473b88c3077230041328c1491433f744bc888b117222dc45f88a10a9e1b7c1db81f7016239dc45983b91c4e312424388bc92f30b9449489bd137627044bc81ff091202bc2a786df076e39dc62489b7877226da7f0c3c31d493f7e24389b09fbb270c17288c093c7160c24689e29fb739bc7d5842c90130ddc4044fd9857e2fd27ebc6cb0daa0de433d4fd5998a0adc60749f98a0e27e27e9cfd1057e0adc65e4fd198c219c46314fcf9f9e2ffc1598c1c9f9f0afc15b8cb29f9b07842944fcb8abe163271ec15b09752fa6127836905252ec61818f4e84ef174c13b828504f22ec23e6c1fd075638f213bccf504ee2fa224fc6e90f9a127a7e4c5630d713a461e68e911d913f1e2e884309f8b0dd466f46a98e2e3cd22a5c54b0d511fa63f487709f87067c0cb84ba869705841a54fc186ea0fb27a4c1ff1de5057e0b58c8881e3057c07845dd8bba3d227dfc3b507993b2e0c58ecb1d913ef636986cb0d6d3eee1e18e509f73062434388068d1b1d6c19b41b58a923a7c34681b485b3393403382d880ff065c03f4d9d98820b1c6ce4faf80d2097a606cfaf18193ede04e80bc9f6b080c7794fb392ba29ec2868a7288af115c6788ce908aa33f27d5c06b04b91c4e3898076998701a47d54c0d99860adc6064fb1817a339606b8ce48e8b176c7b287450bdd3ebe16382b917f51d6637382010eb13eb667b82b91979201e32b814d100d3eae19f825e99db02640dd80c08eb30ce43ac83e08cfb1b2c36a867c99cb026c16c47178e2e01c266fc2191c2511a60e680be88b71b2c36a867888af115c672845b19bd115e22b846919d93ea606982d89f4f034c10680fe9f4b026c05e4f6b806201547b28f6b00e13e8e01f80bc9f4308340e740078bb617bc3ec87e10e3a102400384049f3f3e7c16282c318193e7e60082c719b93e764ee83b712f503de10680f69ef304247bc4f9b82f6023a240c06709013c3e3698ee284af08bc12b4ead8b823ab2110c5c304413bce29a8ef29cfb0dac73e47759e1e1dd240ac2e5102913fe4a784fe8d0700e470043d787ae1a0a791c3d31e453a9e0668ea69d1306347444f978b9e3e5a7c5c6fb1c2505760ae8f8a9db309cc76c438f875e0e3a74fc1fd1d3d10361f7840c893f1ba424f4de781aa1ffa1f4c6f107d115f62be8de69f330dd41e54f97807a10127cac1e103da03f238fc2bd0566351a102c489019208141e6871f01e120fe17182e1107d205617088149f27005c00c892a9767170c11b4bad975a09d41418bb293c7277c24589e29f2317342034f8f8a3e112a76bc6691dad0cde32b83368f33026c04b86bc88f3162c3cc8478827b082c09e4f8d8daa1b4c327892a9f1709541a54f8985022eb27c3c20d01a207ca7c2c5db04952b4e2c080d503e5140e104820112e913fe27f897509fe140c5694f838c720a547c0c62104c13dfe31385ba9efb026c15846eb8dd619e21c1c6f707053dee0fe81b29d4307ec7504f798c820bf239fc0390e7e38027bbc28b01853dd673184309ee7071c73c4f718516010c0614f4b8202089c3e882ff0bee3d2a7b7c6bd04c1395633785950b3a3952110c03d0441395601e8e549edb0a343bf4f6b8e3a1c427b4c09b055d3d562e282790bdd168e2d185ee8bdb194c7aa85ec9ecf1f642f54adb8a662b6a2eac4d7080d01462ea8050882b11c420a4a9b8cde2a6c3bc4f658bb60154139824a9ec7180c1584f61934214dc5514f5f881e10a27aec04f18dd2a6e3ed85ea8d4b1a9454d441580b6177420a4f378b4a3cda7adc5d11c811ae61e486b89eb31ec43bc46d78dae1b3431c4f578b6618627aac7e70fbd3d4e3bc87db1e690e0e10a83831c253d46115822905253d3e1e084dc9e9b1bcc34046838dda1a0a761cec30bdd03e60f080f89e4b3c9c79246d98b821b627a5c38905613d2602d824a9e0b3c1433c4f47867a0e727a2c66f0a253d0e30186189e8318042244f3f8c1a112a794c27f1e513b662ed8ed88e071d1c3814f3d8042030277dc51f1c7d1ce6204803d1df509161118243048a1ce2250c10d0c8e1282390c109007604a439082fc9e77008400a80bc9bef134431f8df69d5b19c432942219d5a088279cc0710e2e17ba797cf2f1c013cc601e8f309e6f16bc30c4f358bb217ba799c6011c29394e2708e529e633ab47004f2f8e821024202443b8bf6) (q (ReplayFast.packedGroup 6 0x27f232bc62305ca0b841e980cb0d96186c36a89171042207c48088bd0dbe24ac2bc8fbb06ea355c4558e1311c2078c74d868713861d9c46c8657100928d62438e6c804b189436580251dd60f141f383750a223e4a403c80718d9280e2248524900f0ae463c40258d96009410c83eb19be189406583130a22215442c892b0a1e28c432783d18a1228d2012c625004a0d3c1ad86cb1c26078c06583d10a22280a1e8c6d5175a270c495851110b1009631280250a223f844c74025804a032c30d81f70c46355c28888cf147e28ac5018a090dbe1a1c2bc80c907a2201a7c9c8cf05d626fa012cfe101961b2c36a8d5706ce3ee470983e7175a078c1a489c306323e4c495802501723f3a7dcc60705593afe3038ebe9f5b143c5384f899f82226a7c1c3c51c4d3dfe7bf82c5056a34fa7bfcd33057235d2616c2b9196925c64b88c2c9ebf0b041598c889dfb0c4c18c829893cf02344f34141842609dc0448e5703de033c09e814102fd3a162188ebb0c69382e098817c8a3b032c30f8ea689330f0430f86d306163a12179c435031a1a24705851d09320bcc7c6457d895e15f2777ce170186010c07d4ea78c3218d2631c193077e318a742cc6307361cde0cd82ae8d1b1a3439b4e5d83de03fa71ec1ef01f9377e25384fa9aaf1b2c1dc8c631a4b07841f54c638c3e1b4c1ce839f045e0c2c15780251255279e1bd89e698c3064c1df8c5586060e725d6c22b045e0d1a4d9c6071ed10e3e1c783af031226ca517c41912f1281e3158f7e93db0c2c1ce401980320094060464f8da61b54253864e93cf050c0c14141828203024e6c375078a0f9a4e1c30706910c3e187839c93730bcc32749b7894e15fa4bcc4a709ed22c67c48bac9147228c17688571cf5228e42b86b482e705cc7d64857842e15ea35ace7b05ca285a065c8a30c4a215c065826312f21ad44dc48a381961ad442b80cb0c4a22c41bd823b011a0a62070c0e103e5215e06586cb1011200e75a8a3c8fa71f4c17582e111a11f4e4e082e5117d1ad631a80891f8d09de04480fa819718d413b80cb0d6a189436585d30c2e253417182e112be1f4c49d47e989fa38f427b47c58a2229fa13bc27701961ad431286350ba2185c46f876b8ed60b8c17089dc8ed7286c17489c284ef1ad475a86cb0daa19e43b586cb0d6a032c31186250c6a174c30b87d30f8a09dc17089fd090e27b213bc27713fa1f5628889fe8fa7337c1b7808b0d891f1617089e68f2f3a243cb8ea682e70b040b9476b8d961ad466f80cb1d6a188c31286350c2e28bc5138a3f090e0dd431a86170c4a09dc4e140cb8d6a3ad406541b1900606c2136c6df076608043f4826c82e7355c1598cf681971894065817318ae18d42e888df0d6905ce36586b519be0dd4065862502e61c9e49b82e1129105ce37086b51c3e032c31a860f02e60b8449885451fc20ee4777891b125a07f473b41738c461894494894102e6250a065c6cb0daa19e406546c581f63e0c50383398022006c19bc20d0181032e06586b50c4a0cdc19c847988f20b8462a4479942e0ba44df433781961ad419c8336879b121c23c43398c6a174446f43378c4a1444469426d87660d841e640cb8d961b5433c80ca82e7121c13b40cb8d961ad466f8e1f0c46186c3e280cb05c20dd4091c3d313d227ec2bc86df1fc20d9c1dc897f138e228c4e740cb8d96337c1a78e1f0c4618942de861b147a28ac42b86df0af23f841b383750772263c50189bf141207dc0c483d1029a195c34387d30faa1f5c36287270eb6077c3b58339066e032c74c826d05ee0bd41508173024609123e2c6cb0d6a337c4db8c6106ea0b84311861b1c3e273424386350ba21f124e6c51113d51f162a282030dc20e8c736858b0d0e1f143ca89cd1ebe3a124e6c3b91399318617086b50d96337c1ba851113c9281e07f80d11f0526de35a8c610c4a188c70f86e10406151450384870c6a174446f89b6940f18447f083b91316281c0588e76936f0e8c3128e6d04ee1a1c4db4c618c4a14445124c5b92920b8c4ad4c5798ae0ba4170893e98af24a4171892e98ab0b8c4ec48d391a60ba41708a1891a7270417189da84ef18d42e986250b4a228473782769143228446948df811610c2469ccf504ca3492453ce6f1cb9228e06681f71f71201e0c48806914309e41378ca88d6b228c31286b51142229c17188ad11a1229e45186b51142229c45688f091471ad431288a311be0b8c63088d291bf228c35a88a718c223ca451c625114e1ad447188a111be1b7c13186250d9618d43078c5504020b8c1b083b3118e0f843b887ef0a96232c10888a30b1a153c2a98ec91199152e36f86510a95315631a85d10ba6188c2d386cb11ce239462b84bf042202fc452858d0162154c4768447086a301c62d822118a9315e28788e88d6b228446f88a704c618942d386d30d960bb4172823b115a286462b8a1b0c2e3ef41e086b508d20ab4606cddf1819315e3128a0d015e188c50784890c6a174463186511422084405f8c5698c73af405f8c6298c3185c31a4205815a0ed41024c579812315c1108c6091bf229c31288df1cf6189445388df11c6228477e82e3115a14444684efd8c4a229c46f88e3114222b428888f09cf723bc4d8c2e3119d238e44682e31125237e45388a10c4a0bb4172893f142e22b42888a18915b) (ReplayFast.packedGroup 6 0x8e401344999f660bce179871e83fb07f424c472d802e008c0604727863e0a5a38fc95b0a162562386c3b1074a264a1d4c4cb0e6e1372100c20108ba113c6cf42019b5a11346d141fb83fa08040fd8922874f0e9c1d483b513250e9e52e83a7136906c60d886a68b0706642c146e78ada13c222cc4591b111b961838df4835f06bc74c46df85320cfc14a40f181e2162a362c11d0975186e757861a8d731ae4447836106b6235235cc8f1113a0d4c46d464f8daa28bc50343d18a220f422efc1651e4901fe0cd807e87230e443b745b78b6e177a30dc6e707c118164cc8a53075e29f22efc7cb15b916de3e58aa50f962b6a0a5c115029516462ef84248b0714b429584ad0add07f610481fc8a9b042437f41fd83fa080c48f415d82ba3bda29dc56d09c614b228ec1e31cb912664ad81f713310dfe30284488283026404b81f2804b278c1bf88b8803318940a0802500321b2c4048fda86ff121c45b42778c0e0aba0a0c019028209dc0448e84833b05447058026810f0c641d040258032021c01286250d960dfc2c188a2830b10942174025804a0062064c2c11a99021e365801906fe18940128657010e03244f3819d05da06120cec50b1421061628588ca8193233c17686b4810f189417186b505ca0b8c31080cb0c3e206c40e85bb0daa142c47489b70a0a23aa012c08706f6395c0f781848033032475a8625004a006424c80c90e4e14743728c571c3e3f841dc8eeb033a142c4a2451d8d96315c66f8e1f07723bac1898c571fc2032c372819d105220ac495864f0a0a251a24cc94b05c224e20cec2e1123624b40ff893a8033189406480cb0c3e1b2c04586350b6e186411c8f750da61b2c29d80188313078475b40258312009430f8623033a0b8c31280cb0d963f846318a6d14aa3ee414e8ea70e620f247258a65088e1d9c53c4189804a188c0ce80c90c4a1b2c0c484990192189406580188933009430f8623033a0b8c064862501961b2c0c48fc5133621b44358a7301160494495863501f63da4283849914aa26545328591053a153464086b31909141e30f861883130b84469898113d6337c70f8eeb077207dc1b389ff13a2272474d8189029a3c8c3b440258da61b2c28e80250a0e14ee2b286b8804b1474064862501960094283853b0b72006631086230d961b5404580fb003216dc11482391256030400d809701fe078c2178ddf084916e628884788b6f0a641b486c48b23011c060857d8042052a2b1c71f19ae0ad465e4025804a0322283c0c9004a141a2a3c1ed0741141e0648eb5033a0b8c179c5111f590676064819d1dd60bcc0ce86250a0e3f844c8450785e6189452080cb0192067451286111c3e0e8c36580b10a0e37ec51e45078a9e07dc37085911cee282a179c0c9033a009675a8024833b032431280cb0a3a067450c8803144a217442d892b0c4628b430f82f31322141c2868a37146615f42b28a3b088e3732179c623145a121c374820110ba216c49585470162162c3e3868b1d421264505419d8a3a032431280cb033a158c28882f3074a16dc2af8c63141116de36f861a85e71c341b082010dce032c1f087730ede1db43b2872d0abe215442c892b0b7216dc3118a2b0d96126450483c91c960bcc51c472d8e1a188c065898b131e186c704852f0aaa263474486de8e1b26242af8a228dbf12644c24563833a261c2888a170abf158c704419d819607dc36f86e706c20ec41f087730e661444386853b10aa21640ce892a8a77157c704419d8c3e188c3698a2301620674750849914110676511852f0a7628e4255819d14051c3675a850f14611b7e2888eb5142d186e41788311255164642e885b1256188c51684871de606d451d8125061628cc2558f8c88ef078c71e40c98c4a1b2c06483cf08ee0b94170888b139a11dc06482e505c2222c31283cf113e3f844448f89019211dc172889d019618941e78591112907fe2a48e9b03fe1da416387330f9916462a486df0c2207fc6ab889088ef189406483cf111a0bac49484771f82252223bc88d079e032c175892908ee1b2c4e64477840e188c4a1848b0d96253423b891d1bc6250223bc6231286122c05585491d3e1f1c34587cd1aae24f21e7c8e305ca0bb449f41ff876e3a6c0d7cde11e110326064851c8247144432b40c98c4a032c0918657100a206417680c9029f144435a40c98c46283c06481ff0da61b2c5068489015e053c7e48986829f2124425892b093228141e78a0d0c46283c2bc86d30c36068c1d58189017e16445088125035e1cb43b287950f721c341798477029e28542198a130aaa12bc2924591941a1b2c2af859118be078429d8e0f1429206640286250246195c06588c51032144473d481986c21b9c1008817103224ac31188c90d96126446188c7074a0f843b9876f0eda1d9417988cd0aaa1632402c6250246195c06586d30d960b94171881b103a24ac28888ef093223747dc829d100a3f2445248058196206c40e892b11ca1b2c0d183ab017e02c460f880511d2157c614853b0b2223b40f08e0e900b02c4092854d17de30a419286b318191d9e21a8d528caf195c46882ed1431195e17282e311e1048e31286cb024627343e941239f0600960918eeb0246009417282e10d9614444e688bc8247009417086250d96186c28886230cae337c70f83750246)))) (q (q (ReplayFast.packedGroup 6 0x16863d387ae898306b426085a70ba22e6c233846308a22c445c88f151705130613e8af707ee06b40018b230aee15cc2608b110096398c25f84e3172205ac231844f0a2a2e6c5c187b30c023c7470a809d0f3e1682260c1ad08ce114c2328b9b17062e4430084e31f1e004c731427d97320fdc0d68003164601142608e63084e09f45be8b8b0872138c3c38b910f3e1194231844f16222e6c5c1809d0c023c7470a85a1895a12942bc85770ae6125407180bb1d82220c46844c1973206b40018b230b4e17445cd846708c611445888b9117063c545c5827d884e2df426384391e5600320d6cb99035a09f457b42818f6a1e220d6c5790ae613040d68b5d00062c8c0b487a50e3203bc14080748947025c04e874a835b128c57b8b99035a1e6c2d0870108722df414285790aee277c20c89e08bf315e42ba85f9086d16861318b9909462bdc3d287430b422d041448f29167516863d2871900062c8c2518af7005a015479044c181de1242251cb9904fb06b43cd870104fa2dc421c842716f910e62bc85771e2d09f60018b230af215cc3bd8032826b09f4341400d8aea15dc085849c8007000c5b88713026a2e0c006879b035b15e42b9848e801b15e42ba85770f061e9c21b84390b4217e400680931736128c5888b8b09ce3aea09ac00316e2013c09a84e900a22cec15f8f19162104d6389800316e2013c1fb8575172204d473185a90b5a06b45478e3f09822e2a0d6cb910af215cc0d68a91150e130475884411716108e08a8026835b16344a18ec10b1e1b1c0a58fcc826b000c5b884e7026a1a6c38985750ae62a7437c858c826b04d40018b7109ce2e2c25f87130aea15dc21187a9093618f40d644238e2615e42b98874835b2e2c25f8b9b172215d42bb849d0942040c5a8831b06222d8c35d8df10d4904d65c8871300062dc402783f70aea15dc2e886011cc612fc2738b8b026a2c444be849b094218f45a8822f0b76108c34d81470359108e2ba8577088e2a5c211866509ed06b625f8575171612845a88577093618f424e810306360c445b18df1035a26724bec5790ae61ea443ac79d091d04d60018b71009e174473186010e260fdc2b9809d1c2a030409a821110ea234675880268e2723443898b8291a3000c5b88451089e25f2389c9851622000c5b8804f07ee15dc2b9809d0e2626245c8846317363d747a08419083a030409a821111a126264c28b1100062dc40278f18930b000c5b8846708ca25f65cd8f5b17211c4e0018b71009e0fdc2bb8573013a1c4c0e481b71722118c5cd8f5d1e3a3d0409a84e70a5208443688eb109ee234644180268fbb1e7c3ee471380062dc402780c08007000c59d871315ee234407786f691a3118422e844d16222e4478d8b828def15e42b986f68e27000c59d85790ae61c4c588846101da1bde7cb86f709211c4e0018b3b001211742268b911706072471840098af215cc46840038af215d42bb8573045201344c28b110e262e642e1897d15ee123c3cd879d0e021e0c3d38779080a000c002800908722df45c183f900c60274013811502262e2c5a886470945261601b84610af215cc07684910f3a1de47638b9892fb15e42b980ef130a2c44230897c930b03bc2bc85730e2625f6248879d0ef22ecc5cc4713809a11742268b911e322e0a346c0ef0e25127e32382fc820f082424f4105820e0414084868c92f31894096494b814e3cfa4a3cf070b1d250e10b858e927f07942414935819618e2498cfd5057e0acc6174923802e008c05e48e3973a0982470c66509f9236e1fe84a901b50ac63128def05620b6a46ac63b11aa1122325c64b0c921b6a46ccf410c76235606b86bc8563035c15848d19f2e1dee24786f78f3e1dea0a2c133028a036a32cc65b0cb216ea02fc6f706f2017a466c6f31bda196433d48cb8cba19e2462c65d08321fe4461c1ef090522ae37c863891471064217489f8c462246376863880ef197427e407580ee000403a41398dea1632097c139025e0f6c06d81f303223a3a447cf0d004e036c03082de911b099413a8d12911305540be486d842e21ae37a870a825b1bcc31c4127825a0014093485d80ae16fc14286a88c0b265c52883af14dd17864bd89dd075e272a13dc27b13ea14d44f743a7874e18122a1c2d70bc109ee2a1827a8b8f171c6fb47cd8b9e1f323e5c1c90f9519863308dde90b319844bc48058dea37ea2aec68f0ab90d2e334834a86c7179c7d541e983ce07a21afc6b306610d76402835f06ba29921afc35f06c625521aec35d12c1212e0218e3882ef05dc0f9483193f627dc28489368bc301842f0482b8b9e00f4797482198121134603481f889a309a40ec21b030d206640c89390a0a24d240cc51113f11c3627f893313e614444f841fd8e1a07f221dc095087509ee298897c84cf09ec1338d148dd71b54375801890130b3c1394805926227941b089d290070cc419e832e8f9b17242e18cfe8b9717142e585cf1b9117862f0825c84e709cc7b5471384ce1c4a3e5c04709ca052a3cac0151e791db63b68be3175e09a45dd476d8eda336c1398ca28edb099c13f8d1a8ed30b8c4de476781320302389c055005e381c7004237846e00c438946c58c9a1b1239bc5cb1c011cc65f28dc119ba36940188bb31d1a3cb20fec731133107ee0fd81fc8e630eac529471f8452) (ReplayFast.packedGroup 6 0x12ac76786010b7509f62bc857508321294542410f84fa2e3c04a80030aee15cc33784d50a261ebc380843916f6043c2138af4821f000c2bb857304fa2e3c26a866f0a261ec43f680950f5e1e9c24d8b8900121edc3a1870108722dec08784e716423c7c5a7871902d63ca459c82bb050e0c545ac42bb81de01d213ec0950012000c2bb85731c822c8433784db0a261ebc3db87010f4e1d0c21c827d16f6043e7318051084e00a459c8f2d15e9025600185c1012a043c04a82bb00062c3c20984cd09361ea43d8851688271704209877b1701104e2e0869f08662e242e08b8f0d06147c2d986bb164200ec20943fb89361ea43d886f68577000c2e08009087a118422e844d05760fec26b85c1088e104c01e803b165a0c7458c44478b822d34320866f0dee194c3d887ec87f7180424a8618857715c45838adf1616180430c86ed0d3a1acc3558b0107f60aec22386db0c4a3afc15a8afc888f18f43248b09099a126c32a87ad0fe10fee3768adf0ae215dc2b986210db6178c33283fb090602842258f8f0aaa156458484cd158d0fee2bc85770ae6111c2aa8ab285770fec72185bb15fa08a415d8afa892b227c70a443d8006170435240958012000c5b7809516060afc09a8b290f421f0424a82c3056e2d7c5a2843d1e851256229846516ce2dac30086190d660b0c5af443d8d3a15d42b983250d662c545b584df0aa104d62bc857301da125204ac009026a130430c86ed012a1fdc2bc85750ae638542ae8ab8812b15e42b980bf01c612543cd87a50f061d0c72f8edf168a02545b38e21007e01245768f29165102562bc8575012a17ec21e44c18af215d42b985f70bfe18043018b67168a025421e87910f0a1e7421c8b6509821e1c5b3855d0e791e1e2bc85750aee15cc567841915711cf62bc8573091e125422780e316d611a45af8ee50e7a106456083ad14b11cf62bb857314b60eb456a4135801215e42ba81350bee18043018b67168a025421e87910f3a3af42bc8573098302fc0718494826b186437c8ddb1bf602fa01cc5c109b600e437b87af0f6e1ec438087430fda10e409a8e011e3e2d945a9826304d213022fcc5790ae6123c3d287431e5111462bc857308a217e4247879d0f211cde37988ca8e271bd446540098012174431a47078af215cc0778285092a1f742fa45178cde15dc2b986f70a2e135426284db02ca2e3c5c487cb16411bde2bb85731e89131e2638afa8b5715dc2b987af1e89131e2638ae5005e09fc39e8736898f109c58284378bb210e433787011ecd09f625f84e309362e22004c5a7000615e42b980090b5610dc37b8b6f08ce11445818b671e2a2da413e87a90f4e1e743f584c709291bde2e98b290e26174c5948b6d0b7a15e42b9870716be11a407184950f461f8413c86f68e7b1cf43ed86f78cde17d221bc5ab0012000c21b86f68e0f174c15e8b28886f174c59485790ae610dc5b3848f0f361e9c3838713857e2c0a383c5a70e0d10de2e98b29086e2db237bc5ab0012000c2bc857316de1bdc389879b091d131e07185a71e2a2da426380be8e27169c3c187a70bf22d9c383cf1504fa2da237bc009160600245b780030ae615e407684910f361e0c2fc8b670f421ed42d585a916da1a6e2bb85730cde144c25f84db098a2c5477d8b688b5700245b6800916d6000c2d5846316de174c59485bd0aee15cc33784d50a261ed43ef82790be916ae5b585790aee15cc25dc66f09aa144c3d9879f091d10de2bc85750ae6123c3cd87a30f061f8421b859b1ea9002600185bd0d36002425d85ab0d3f117435245d58f4e126a2d5c5bd171e145622f86a4897716f42e986f708ba2cc401e84138aee15cc26b866f0baa101a004c69b000616f4004810f88c21a92004c0090d36000c2d685ab0b4e16f42b884bb0e26133434f849b005200c401d87a90e0e1e143be84390802117c22685150ba62c845bd8ae315ea2e040e48413021d14562d685ab0b4e15c45708ae916262cac59680630392043e04e8e15004e043c28a471380061a6c00484bb0b4e16f438985d3165e3c54596877b889a1a92389c0030d3614bc2d386f708be113434146f78b7a1a962bb857309ae19bc20085d59eb2144a25dc5bd0af215cc57d85d3161e117c247879d0ef21a92004c69b00061bdc004844d0b7a00f434f85a70baa12ec05f81c90e2600f4270877a897716f401e869f0b52169c5848b071f1e147c01084bb097e1dee2038e55153517562de803d0af215cc07184950f3a1de42ea46f788c203b437b471396323c5458d469b800616f434d84d708be15e42b9877b08011aee2728e3e8d4b135c200410b8aea15cc085469b8b7a1a9401e869f0d360022209c5790aee014c031841316f51a6e22e869a8d3f133434f46a59726174c59a469b88c2113434d469f880e203424d469b8b4e2c345c68b7f1e2a2e1a341cb8f161e2e0478a8b88893715d42bb863f0935171e07a8ad28a2b00fc708847b013a14846fc81f2898f07240e68b150b8e2d7a13ec63f0aea15dc13e44c19692386459e449d813a009a13ec4c5093506b604d802682171a7c2a84003835a000c59185750aee09f45b8803b08c2117422f844d16222e445cd8b830c023c545c5810b099e1274383877d080e170c5cc427d84fa2bdc0018b2309822e2c006c5770ae605ac2638515001a)) (q (ReplayFast.packedGroup 6 0x15d453a86c30d7e16346fd8e6b0a5e24344d683b503d208f639988010d4e183c31a41e98aea15dc0ee81f9152d00e605080030826106427981e9047a00e437a8678847b15d42bc8003001202841648413083221dc3a98a6b09e60ff42b886ef047a37ec38588ff03ce1b6c31282e7145110de3778fca83d315e4001800901420b2420984190aea1d4c535857b043623fc0f284a710ee13cc1fe86f912560b9c0f48c7f1451104e1ac84130b1e138c214441384221d4c2bc857503ba07640f181e50436085c27e80770d921b542c68fcb090614bc55e8a8514d62aec4b389a911fe0ed41b0861b03f10d662bc857506b2078c0f2821709fa01dc36a848307f72aa455d850f12cd0d66435870b0d921b2c37784fd118600e2164c5b105921c2c3648359096a107c3f4435985921c2c365858f09c60d6420f842886b316c42d785790aea15dc55884bd08360084225847c859315e42ba857703c607947228ab1083618ac24140398af215d401c8aa8850f135c5b640a18ae615d44438579157215dc56783fd00121e1c1438ac90c9e11f424181ef01421fe422586c90c0218c2143c003097e1e1c2bc85750ae62ae42bb8acf0c461ffc23e88c503de02842258ad70ff2182430086510d922b6463986b7079215a2140c47d08fe1b4c762427f8a4a149c3698ecc833f067c741410f8af215dc087427d96fe11345b640398af215d401c41878d261a5c2dd41398c461d2a087caa7156a194455b410b802615f204ac6ed0c6d01ce5458651151100e655d8651157900d60018073012a1704004803508a200e4085810f086e2d945b984e306b20114217410b8af215cc231848f0f421f0426a810a821f170421b8b76807300d40018073012a061c09c810f007104e626a84c0806b000c03980950af215dc2b98035030e04e401c84630975061e2bb857316d219bc26282870a2504e601a810f8012000c087813589b613147208b1a821f000c33785c10dee1ed43d887df0fda03ae2f5859d0ca500e65c284c507f500d60018073012a17042bc85730cde114401c848f0f421e743d187b50fca1f8437b85eb0bea13542cd85db04c6184c35080eb084e38ac01a8af10bf22cc201ac0030b8201cc2bc85730072123c3ce87e50cde1e8c3f085eb0b3617d4131809508a21e843da85db0c261a840758e2b0dee135425f8009006a043c59682c9160d043e2ba85770a3e2a5c720841281d71bdc26d84d5097e2d9c5b58b15167a2d7c34d851f022a379419086e5096d00e60398451000619bc04a85c108c6119c0758b6716d62c0c28f8f150b661a6c35d87b50f622c543ef87ed09b600e42f58f1f165216745a48ead062a2d4a075c07308ce118c00185c101d62c2c2718051098d03ae0398463000619bc2e080090096398c2138707087902562e0851480e7000c2e08009012a043c07581351cc6014475d8f5d0052011457d8af915ca09fc33784db02d61c14039800b0e4504d600185c1001212fc09a852f1c82138c260866f0dee1ebc3da87b10f4e1f7c3f6849b16122c6c213843d088e398413185f10b3a1b6209ac003097e04d40048427030e01141fb85790aea19bc37b87af0f621c0424887ed0872139c5828b171e3e2d2c117811d0c9a09f409c84a51e3a2a142278b7284fb281c23e8483013a037606e8026826b12fc1fb8009000619bc37b87af0f4e126c13e84ed161212440278465092a0a0420e8419083604d42dd86931c1e149408880a5004d0a0609c8e150a4a149c36881eb09f509f600184bf0dee1ebc38084390f621fb433783f70012139c1408b0b15f22c1478f827d15fe113c117864d160e18042dd841f083604e2140c3f7009610bc1408465095a12ac2528139083a281c2518026827315e42bb8573156a04e455944658af215d478e87870b1a1b2c37a894715750a062bc8575026a10642528876826b15dc2b9888302722212075c09500060a040758051097e1bdc3d9879f02690a061fb8009000601147318427097e0a04232818709c613062d584918e021e9c21c849b16e9061e0c38b7688cb00242bc85750aee15cc297846509da12444398a85152e2a74327893f0b1d12462bc85770ae612ac252887115322a0c2c78a07127d0a0600480451cc612fc21380031c82139c1fd846512fa126c5ba818788720a0437b40eb812a043c00480030af215cc0c38e411eba12fc27383fb08ca25f424d8aef01d61bdc248879f0f6512562ff86010a490fee1fd8b84850f168424d4187812a043c2178003050e061c25f843d0dee111e25f87af0f6e1e9c3a1849b088e138c7948b30888f3ca4597443d897e2bc437b84e30f5e17545774187812a043c2178287015200240018e63087a061c05785770ae6111c20c8ac7103a241a223c5790ae62aac47e88050cde2ab20c3c4530026111c07581871e82136c58c4187857602a42bb8573083212544878187041a02c44d744958aea15dc40e875311d624342bb85570aaa22a448986c303ba076435f85770ca2244443683b5113204940d8444789b62b9a21ec0a9000615e42bb857308262a64541881d01da23da209c5790aea15cc20c8a8715022a1415d8555151619443898a888577136c58e428787ee002400185790aee14bc232827d09aa2a344518a8084fb15e42ba85770ae613b413e887115322a0c54b858d0836) (q (ReplayFast.packedGroup 6 0x100c2cb800505f906660cc895887eb130c323810d093e1d5c3aa87ad0ebe0fd4284836488171b2436a863887fb0e8c19543b5884e0ff41da8d8087fb109c33b866f1b090fee7b182ad013e0b7a1f3c4430e950ed63398dca871f1e64447437384ea0d662e78f30867709d441542e785163792165c0ed18d1069e1b18de5101e37d47264127863a32746348dcb1b86136401d81a708c2100c71681268593118441542bb86ce085473e8f00850f188c2c8413981a60b7a06ac0d502710a063018f7c84ff05547d740738c8201ca13ece59024d076e1d182bd1f3d037606e8e4c836b0e241e5418b8a7a3b2a08ac3610229041e00c889104e2257408382ed1139041e0838925041a09fa083c27f12ee09c44ae81b312ea00642818281020e062c4b4848712c1041e4ae83b5011603ec054801901a60b7c12789510a921af414d823f0dc2041c74f81b5069e1f243e381210eb61a2c3a787ef1ef6076c13e86a705961b04118833a850309c44ae82e9127109fe138895d01a60ba476e893884fb18444b0427180323a4a0d9c0191155062e10d8975041a24942a4821912ba0ec437481f501aa1d2c219827112e6062c3428e670f7e1ee439a87fb03660b1c35342718d3a08644ae820d124a07d421f82710ee63efc174834f127218d404586190ba60a62138c9610c22083449280b10866086c4ba8549043225743c9846d07fe0ba446f8938847b13c47c784ee842f08340e941f98082108a0f4c533086a162c3dd851a8333066444b82e5128a07763128e9283b31bec1f341b18d2a27b20cfc6fb19bd066637d8ee91f8a2514170893282ff034c7d486bd03e618b47d741598cbe1a020abcdaf08a636d20a4c6d1073904de40f8c20826b16d42d68618824b049461b8c3d089a30ea092c1251afa114c6bd412588c2116208ac35b148a1944525410f8b92170c2e68dd881bb37c46f240bb87b61be431286da815b1bcc1b98680814b02340c140a18e06092a03bc6430fad01ce2ed833504e217c43ec871d0202093400582fc80bb03a442e404f8df618ca022c1e31c2500e64958638806b00fc24e401582ae082c0bf400d84320f92004c3671c51000e001800d006a1c2c0f2803908321ffa001c00d002a00d42c685530aaa14bc7358dfb0ea61b0c2bc81dd0d7e000c5338aaf134a23f454083b5047a07e2001c00d006a1c2c10b81e3002a16342aa852f1cd637ec01c8753000615e40048ed700ee0114039804f1586143c4b5404f8af207740ec86bf0ca229b44d58969149a0ed41a980a08013000c0048015001a00d42c6804f0e16079c0f181e10aaa00e42bc857107f2029472280ad030e14b425784f300b902b643e865110fd029639b803880bb24ac36d404f8a3e04d408a4045920a19444814039801a1be40068753002a000c361857903ba076435f85770b1a39ac385852f0aaa154c10b87f7154e043c5348ab7134e25941da81250362183c78240358df2003601a8003001a0a1c0068045002a00242bb8573009e01741fc8419083a106c4418ac7030e13ac27780390a5e15642ad812115aa26bc0528441029204da052c5770ae6220c0ec819f0e96296c36a8a0713720e3a02ec00d0851013e0068045002a00242b885770ae60ff4052842b009e220c56384ad0956281c23e84830882148c28f81e503e2017427840a587fa00340228015006a00242bb85730832106c4418ac7095616ec21f827d153100360228015001215dc2b983f7014a00340568419083a220c56384ad0956102c0138a07088203643a540ad87ee15dc2b9804f11062b1c25684ab0816138c50382810906110406e404f895e129444080ac801b01140048035002a029400180bb07ee15dc2b9842f15e62e1c0068419083a106c58f8883158e061c274804f04fe14a42208198817715e42bb8573084e037c5bc8b8709361ea43c287b10822105c28985d7167e19cc737828d16ad02960018009006a07a2022c5790ae6002401a80150aee2acc43c887b008a056405280bb1556000c0f4c4d509b62e347208b1e8177129420580bb083e061c5798b870a4a00342748b1e814b056402285790ae621ec43c85771566005401a800903d22aac252840b0176108420f818715e62e1c0068b1f1c8214a405281998332009a0f4c159008a15e42b9887b10f215dc5598015006a0024001842f098a108420f8b87096212bc28f85bb088a009c02784d5057505660228430822b135c26a84c516d6147c5b440458af215cc00a8035001201145438b6d04fa117c2308b931e662c32022c5790ae621ec43c85771566109c0228e630177129442c892709f21b4433281eb02b216ec222852c815b281c23e8483087e07bc47085ba807307b423d852c802b15e42ba85770ae6005401c8acf15721e1c27c84f703de1b542414039807202b42bb857503d22b42056c015015a13ec0f1857a815b0054364870b03c613e410b858d0a5e39ac6fd865d00721d4c20c85790aea07740ec86bf14d626a447f8a8512ce2aec55e8361076a02860fc8eaf07c100e63a98015000610dc3778dfb0e16078c10b803906b213ec32e84190af215d41fd40398aea15dc53a82ed121900562ba8577014200e41648ad1086e376c3778ac5096e26b46fd8e1b002a008408a890d12da02ec54b8125015a2be2164c039014207a637c87530aee) (ReplayFast.packedGroup 6 0xafc15e8497182e346c2c2803f013634a401381cd0f29043630183fa807b109c09588a104c6018c1fc846108ba113409481250b0211ec300810d0b9e00f413c8265024e101c69486cf182e1ddc78a803f013a38443d38d270a3214842508d0d045e009c08b85c71f3607ca086c8a1084e04ac2268125025211ec3c7845d021a00fc04e8edf02b632ac7018c9f056a328a0adc8a1084e04ac2268125021a04a423d878f1dbe027401f845d04de330467d82b50182073466d412b825632941378ce6825709e41328d2082532284230844d024a3ccc086827904ca305a092c12504f20994691412599de09bc65341118b9a394a086c8a108c22fe41378c0a8017079416f40018cd60ed4000800b011a022404182710c6a0fe400c8fdb109604440944005876a0004005808301120234213866b0c6a09c442b801910963f6c31c86ed024a043400241119e1a1e643958151027637f2086c10d03820442092cccb105607040ca4111844220ac269817502490436110882b0a16140445e8419091227a2063c3c31c69002e31a80c71096092431a80c70ba608a40b3860f0cd609c40888001076a109c03183f904c6022c00c828b0c721b24376800b004e04340da812b02b613ec25884a91442289c4a08a23141a287c298865104d906d633581b502b613ec25482e3093106d61e782e51e4d05e61fc841f02b605e2095c3d1079d043605e86190c020492005c5d3001618643018601024a04346c48d371a220b3c09580970e9504ae50e8918821b113422a8d391b1a37fc15a8d6e8017002c287850b18b5002e11884010eee1e043be877902021c943f387db001604ac6b38d9b0c8219540da83251ae61a8c6cb83ad05fe04346c987cb058630fa0dacd9b1ace19041958c9102120be417f81a3036904ae12685ee801708c418c831d001604ac126c5db0cde3452095cd73058630fc04d82b51a79002e20087790fb61ddc38e812b0bde002c6898d7304960b0c1678c3f013634f2095c4010f021de439287db0bde35cc648803b02560b0c0d180bf187d092631a80c70ba6059c312824901ae3ddc16f42498c4a18e43648635018e174c11481670cd6018c1fc8ef705ce0b6c3018136846317342e18d9a838b190417f40078b86001a0d9c62507f237bc16d81ef00ce180c0bcc4fb096616ea063c1670cd609c40888001076a05e40d9808b0032031c0e0c7990179031e31c86cd0d920a4c2f38b971ea2022c131863500c60fe45ad8edf02ba027404b874b084a37c46fa84f50282087c0e080c7097e0d6465982b5199106ce0bc81670c6a044400083b500c6023c0e28e4902963b7c0d98ca119660b3c4948511137d07161fc822b06c637943128e5f0f323bfa0d9c03d0b9e38043a08409080e143c2858936832b363c2308c3e82f3000409483b482eb12fc6c684c30ace147c6c5416f91f2142c47a416780020ed401f80430251058645e81578a22222a0a5c127194209bc66541378c6a0064448861882530014094866f04f231041648d9082530afc61f412784f22232088c66b036500ce3cc80c0800b332c3378cce8003001400083b506760dcc118866b00c60fe4019808d010a022c7a88293172e179c70e80190c721be43768111024e02fc79d80bd038200d43cc809702822d6c3a581610849049e1b984bf024e15bc0e5867709b23f62093c6770a16143c2698c65113603b46e841118c721bb437c84bf0222049c33b84c309a636f47898db882230ca4063c06307f218e43638f3b017a031c01a80970e963932063c0630bce38745cb83f91e7602fc05e80350f322d6c1a18df102821b140e18e68806719ac1388635097e09d4213806307f200cc1ec80c70456179c1b18e1d0c4a18e436486c70df21bb428084191bea22cc6f8816111b21b140888127007e1e6477b41278cee055c62741118796065473481cd038a07cc16a82bf056604dc61240c786960a1c31c86c90df239c44a740338cd60d4442b850b13b20d544e34005857a000633b80010ce6001418e8d00800b19cc64e80010ce6031c11783b5084e00ec26c816d0222010c6e98dc3024e00cc002844d04fa373c0d18e208067136401d806307f200cc3c087250252040c013809b056a3582088c331018f0c646804005866208bc213806307f2374c087844d024e39846e7803501163cea000c0010ce635aa000c3b500020014339814b1a0219cc64e828b02220cd4063414b800a32740888333066a37940634111821213640b68a490b2e1c82002c6731a020c946e140018dae018c1fc83a307be0ff4020832904520004002826b018e179c1b181a71bca150c6fa8e4d09023b4405380271dee04440a440c78ce634aa002c32904522d5402086d70cd6018c1fc8005011e3c04098817502f219cc45a802702820b2c6e940058112003400286351cc211da002c3510c6a0d142e98f7080030e8c19483fd00820ed4131808d01160a2c1d183df0cea19b43398dd31a560cd41fa8dd50002052c71a8ebd05e5000619a8b9517320f7c25f84e5028e375c2c2845d08220d940b78167000200142cb859d0c8a10043bb87790e3a1e741268249092e002c06382d305461f5c1c681de800b0bf417d80050716100c6b087791bd61e7463480ed092d00063ab875508121d1c20084030b2a000412644118eba1d8c08084090802))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc37c80b0825304bc6f2822b00c60fe4041836b025104be03185e71c3a37941b18001172e08ac31a83f90026035c047827f10960dac09781af035a0a9463f41af86d60aec10a86c91c2506b606b86250c721bb463f83cb014637cc40141959c6616ec30186bc8317180411e4107820e0d8a0b7c2eb05da276a083c1dd0932042c08382e9025622f2085c2ed093102c603180011c8e0d8c2f38e1d03ba02c420c84ff0932049c1778ddc81bb23c417488be81630d8c312863901ba393427a8de50d8e077410f86ed172e200c058810b0b6616a409b4107820e2454286890a829725fc4f4820513f904ae2858194823b05bc47d410b87963f0c0f982d5074102c618183ca80030fe4031822b172e179c70e8081011637941b180d301d602c4000821919be38943658e211cca37a409580dc81d73aac10681f301fa02d40a9400181160d8c0698001100a086c00c80fd1cca1e5407540018162022c6f280810112018c11583f9023a0004085812988163bda000c11d0162022c6f28363010208ac31a842700c60fe4094818b0032399400080a71c6e38840fc82570d223e541ce86b309d5000604583631bca02c4094818b0032399408e808900c6179c70e822b084e0fe46f4848101ba37d433484f50952039c0fc84e501d60a94000831b132a052c1ae8a9f1ec235c20a5c2011b6636842358c48825302c433f80190c72022c1b180b1010219fc00c8e651bca08ac1fc86c90252029c71b815304ae0d22094c0b100c618d4045867f0d920d8c00c8e65097e04744258de50bce3874115842707f2035424080dd1bea13d407381f909ca0a94000831b132a16dc6de8da319b235c41418220823b02c431a808b10960d8c0698de50102018c2f38e1d172e08ac21383f90252052c33f84ef0032399409581e30c721b2408e83488297046c0c580191cca052c0d686db0cd21204053823c835b1aac278414b8d5e13c2094c0b10c6a022c4258de50102018c094814b0317197c776414b80c618d4040808b109602c409483631bca179c70e822b07f20064732814b004e3d8c0cb8bb0829737941b185e7054a029c0518ed1090203746fa86c50d1e0d7c29541299bca0d8c11583f90cfe006473281291bea37c408ec11d004e0a941e58330825339942f38e1d07f239342408ed1014e095c19640b18c6a022c1b1811b01a6379404480630bce38745cb842719860d040a58021025239947b1819703e6086410d80b10902062c11e836d09320ba4386418b80420d8c6f28341025239947b181971c320c84787839c8163018c2f38e1d0116330c1b180d3172e052c31a80211bca0d040948e651ec6065c0f9820d043608640fa80890161046e2fe86031cc902c60108de51be212c408d84a9068238641b1860f025239947b18bb11cbe25e478786dd073a0e8c0d680b105d224dc4fd850f13e102c653e899914ee298c058818a835b12641748195034b14342858106832b24cc28889f28297022c6f2834106c6020403185e71c3a08ac1fc8027025239943cc80a7090238940458de51be20d8c1fc8063010208ac01385e7069e18d406980891c3a2e5c732829b054a029c051812b03ea086c1068e5f12f21b7436386ed034a0ba40a583a712fe27f40ca89ce82970ba40a583b107c21dbc3b281ad0faa24ea0d6ce99125a14444e841a58c1e06b40d2895f123e254c2a483b7035d06b61d38a7d1332294c0d7852f0a9e14f42958a60834b0694288899a834b1f143078549076e06bc781419587220f820c3ced306fe061a01dcc711952338467a84d90076176c7618406830f18ec16d417589b20d6206cc0d907cd059e2e587cd19d216fc673412f841604bc0c0415b82b6325426b8c9a82b7136426d8da682972604288891a8257046407580fc82531b2c33c8018824f206441841259afe13146c2403788c200dc20240eb845a018c1fc803f035902ce33e8018807b00f431a40938cde342201ec263084e00f4425812b09ae024c0598279195d02ce695809384de0994680403d84c6212c01e40778de600e2020c6f308b618e201ec26300c60fe4450803d024e03ac135826f0296010401f807719820b3c04982eb05d21fcc059808f01ea049435981cd1c4221346768f37141a15ec06a842507c615b449a81871d01049667d858f0b0a288a059c03f011237fc67d89430b0a233a049c0eb024e09bc020807719820ad466d4077807e018c1fc822d1dbe026c01381291bdd01661df8dea808303ac1378127084e04ac01e8c0b006e100c3bb82c319b60adc660822d0202016400980411ec631dc1c48393198e04240e28d0080b303ac13781271142109c095803d181600dc20187770f021c6c1618cdb0ef21e74076826b02960fbc001806307f2024c013809101660adc24984971982161c2c48603014e027c092847508e637bc02c832118ed01667f18cc702022ccc11181a502121bfc02c824303be2ccc7f182ad198e0e24180864500ed024e075826f024e109c095803d181600dc20187770f020b0c66d87790f3a04041f7810300422284076826f04460adc2498cc108de3d8c1c48393198e0a8c121800f012618ec092412981a63cea075c127007a109c0958cad0b8632bc200877d0fce19bc3bc87db01d5049e01e84270256228403183f904f209947cb87790f3a0acc682822d05d6) (ReplayFast.packedGroup 6 0x132c0bc401780be376c004c18d0012008c00b8172801304ac0048eb300bd0026117822d00be132c0a18009019220da004c143102608bc116805f099620d40958045045638a400483e906ea007c419882500de20b20c6c05f1d6604aa0a1c05f0e5a0634117822d099607dc43080c90285007e02f812b0dde007c00b8e1b011d0636713812a80df0904037818d07162ee20c6c045045608b4120806f176d04ae09582b5056606320a6c83f008904ae117822d00be132c0bc822d045204ac1d58cb50e5a041a095c12b008a387c17188368257017c0118017017207a40fb883710720fa40a6812a83ef0eac0a141e985c601120b7c04505c60b9440d405f808a05bc14e805f045a04d40f48d4c82df05bc0bcc179008a0b8c43041e9845a08a402f8045053a0b0465a416f82de08bc116839903261cb20b7c14300bf07a40bc822f045a0ecc1db805f02de20da0f4c04502f20b8c437418d808a08a4115822d196a0b3c651418b80062d820bcce1f02f208a4117832882f30dd440a804482e702e40a1414d845e08a41bc832882572094288883a81cb08a4011822d002e04aa022c045045608b43f940c9874a0ec441a405f90de0eb44304045808a032402f8229045a1cb41e4813502e50326426805f045208b4022872d039a3b0442a8487109e227c42f81350c2215146ad82b319f90116022884905da0ba440b8e871079017e072822d0286017c0a682b301910536114822d185a33720a1c229045a041c090cc01056e32d2083c2b3057e307a072c04510920e941d988470442217a02fc045109208bc01185b500be20bc426813512460ea42af889f108e215442784490dd20824243855d10a6063434481e880bf068c3964045842a20a4022883d00be216c1ba851107da215202fc229045601140fc883c808b08544148045108a05340a180e5020e211c408822b06ae07dc1188179078a017c42f882f046608f41338121043a062a119c0e50452333a118c37903ed05e61178229045608b46648d651a6605e468741f7842a07dc414404586ce08bc1158347068a1b24022421586ee08547c5417985420a7c17b82f5046a08cc12240e581ca050e0838847075a0eac42f83c7105d0396072882f045e08a402f83c310b60cbc0a388510ca20f1c42f40e5845e08a40a1885f02f220a41e28329065e0d3c1ba8367024221140a68e23107a20a40838847003e005c40b808f00de2bac072417982860fa442f4143834608bc00f8229004608ac00b8143046220a41bc8179108a07e40cf883d102e02e40478357015601bc5d1421d8a5e152410e8854847b08bc114832c84630e0c0a1c22f0452216c328885103ee20a40a18377065907de42d85110ea621520c5c1f70e52062a083c22f045a0ee41cc81e1020e0e6a110c22f045a0f04265421b873a0e643058f68818f0dd406342058bb6171413485f083f30e0414941df8de619e20dac783087505862438160836717043a2418b875e2712092c12509ae130c6ca40a5870a02920bcc65f068d05be0c98398815b197c05641618a661e5a0a5c3f707f210a2041c3bb010504ae05c8c0c82530d0412f41078d8e0faa066c6f1077a349426e408397da3942033c179117900f617582e911c900ee35786ab0db5009666d826f1945000602086350002185430b8136800300940008e49011200f401d806701963a4c62b8eb50b7100f60128eb50002022401e8843108214444134067804a3ad40008e49025211dc044803d0076019c49b83f9024e143c4f8866112563a4c23c40678076009475a80011c9204a423b8089007a0fe40338127025619844958e9318ad019e288803b804a3ad40008e49011200f420789fb127227fc4f289c104061b842a2803b13d61064093403b819a18741e64025800200f40128083003218e474986f902de058401d851102f100ee176892e804b018c04788570252000401e8635084e01b41fc884b003218e474986dd0d921b343768fdb1e6e04d47698def1daa019c0d988d9018a07b40f281ef0afe12c42de87cf11b606042b3834f03a2041c0d6802502962762012c207004a09ec01d82bf01e1041e45e88b9020e22da0bcc2ed13b105be45f87d303ba05ba070c14101c104a601f8129000200647498fb11fb504a600080f3025202241388eb508f2234c097c51118ad04a600c82de8017002c1f541079b9a22ea073c1790b2102ee312889081630b547548f62800304a41b181dd00c60004047803f1c8e02c409783630c6a189431c86ed0176062c7b180e718fe0e8c0f681e5039e0bac17685e081cf0bac1b18de51be213d420c86250c721be436486ed0c1e041c07382ed13aa275c49789dd13b2122c7a441ad85da274a0c5cde506c6189431c86ed0002391c71d80b103160f2c40141a7876222ba0c5cde5017637c427a841906c6189431c86f90d921bcc37680630002023c01f80b1025e18d4307810701ce3d8c63f81ed03ca3bc41d1818b01ba0ba40b0418b91de224c47688f311ca239c2438fb4820f0d8c31286390df21bcc08340bb86c602c47688e4c8163379405883670682179c661806300020c0c0948e471c7638741b186251e1e02ec630821f0316151c35e418b972e0b540f98395100502c60008de5060604a47238e3b025e0d8c31a84271166069c1938e4d0a860efc6f4818b0c72)) (q (ReplayFast.packedGroup 6 0x28c156818101f62e947ed8231052a0584622863916b61b1c7a34181857a0afc08380a7188e171413c81811fb60a3460a85db0bde06de3ec87e10e02102420a8c45084e310c0dac44d1f2d02b601f8fa480ff19dc627407980f202b40da807e80f302b40538079036e335403f800d04ea022c00080d519a6335c0f1c471022506de03c8275015a01fc0068181036b03ec76f863483030afc16080a70116000406a811303023b7c6d88da908e236da0c0cc47188a11c462441138ed2275203fc1d900fe01e466d8181022501fe0678299019e01f404280ad052601fc0ec81b480ff3da404d85af00fe0aaa0dac2bf00f2044c62781818cfe078a0a1ccd31bce06d47998cd4815b06dc0c0814300f206dc66d8299052601f40ec807902862c9c05681b6836b11342e18f3508e206d43ec414380f2041c0db82990116050c0db829901160acc03c829300c2352c5a180ad822602b40f1c6770cad075e226882a836f075c0db41db9e1e0e7a0dbc07919b619fc0db41d7856601e46a582c11a9a00240db86f3126a18e4310861f041218620dbc0cf001a044c33b88d280f301e40c081b680f319fc15a82bd00f233040db800d11a60af415a8079022619c466241b7856a0af403c8b25019e06dc14c829300c202b63798e2f015a09ec13041b782260f7c0ec8f11056a0af403c86771981050e71a80be80f319fc03c40958de61a4430b81ff045e188410440798286003403c8edf022602540c0c08b0531025616182bd012a234a0a1c67f0285058600486d3019605841878f808287076403c8edf0586044c1ef82bd1e2202566058671181d01e6162811303b62f544d98079019e3c2c04a407983b6026c1558f690b5e26cc08982bd058a2f5405383df1e16050c071800d00f20a445da81810022011c1308c79066605a41694181858a0af467881db07be01fc068825500d601a42428ceb030209fc0604181842633dc2388a6d14860d6c4ab407f8012009c1308197061a086a03cc09b0556002401f807900fe060410d414383b6026c7d1814283030c240134143846a076c04d82ab1ed216bc16282bd166e044c0048291176a06040a183cf02d231e473c8047036e086c16c82f70541050e0f180b90286064c63a82d903ad078e0088047111209820c0c1db01360aac7b485af058a0af459b81e103c6079410d827d18f205a41e7820b1bd600440c0423583b6026c1558f690b5e38d41f28deb0e5607840088291043606061818260819f07647ed409582260f7c00680cf012a3e72089c2f9057a0ad416282c31966333476f8bfe819f00340c0823500120f6410680cf016e02d40a88345022603fc03d80ea82270c140fb40cf841a002423b80fb1f2a03f41a2807b0102073c0678113004d08d610688a70b4a16bc09b4181841a00241a8813b046a060213ac2f904ea0a0c66d42f999920acc16082bf1a6635d476f8c3485ef0c34154802685e7045c0b142e185d20b8450742ef8dd60f2a173c6711d5a0a0c3f687db0455066e14f8560827f08ec30c413183ca3a2a037c131027e01ba050c2a503363a7435e400f844e02840078709059a1cec3ab85f705fe0e2415642d980d201940f942d380ea0b4c1b240738b8201ca169c7610e290b2e2138da51b8a135c0008263051e0b2c66e87390fc10b2e6e08dc50cde08aa164c4e105f238b47c842bb8d5a18620aec36902b908f636b823c855f1b5c75c408f8dae023a058c6d70161038636b80e080771b5c01d40eb8dae03aa0bfc6d702fd050636b814085471b5c32542a18dae238a14fc6d71f0d0a7636b83d6850f1b5c770427f8dae3b9a0c6c6d70319046636b811884fb1b5c3e141538dae054a13dc6d719f109be36b877484db1b5c3d5422f8dae1b6a0f9c6d703e5027604e822f1e8109ae3768eed0da2196c10486b684d317042f6417792c605da133cc1505162e92132c39306063dba12ec3ff0851095e0d8812a849b226c44c8505113909261ba8f8a848b3cdc12f417b82f615042988aa082f72a5429a8a8e82ef05dc4d18535133d05de29b85491541023e009801b0146023c0bd8176848713446e2416f914e0ce412e412d915a04b2072c00901ca090c41183c502dd090e172804481cb002407283c302dd039634e813501c9029e053860d055d09061b58e4e847b0e840f982d50fe908d610581eb039e02d405b814284671b8c30883b31d2108c613c85c5005e015e02b80ef0d5108be2e88601113e18620aac6cd0d961b3c0f98ba902aa050c3cc8260845b03bc03a87190fc608ae2fa85950be5052e3a485dc80ef052c03b419582960652075c14b01d508a60a58ed4806b052c01a4039829600e2110c14b111d08760a5872e842b052c7554209829623320ffc14b0cb105160a5814483f3052c38f407f829601fa0aec14b02b906760a5819c83ef052c37e41e982963bda0ebc14b1d1d06360a58e0c82f3052c7194173829637b20b0c14b1255054e0a581d682a3052c0a9414382960542013c14b004d04ae0a585ba81e303c41598e9481e332f415b8c0881b7052c040838f01f9036632e8f4c8193189c06c400380062d1a037c14b059a011406d405f840e03c2011c6e103fd007e1a98758802f203c16c4009808a007c004805f004616d417183c7002e21a444f8863089221942ae816110cd007e117822d00be) (q (ReplayFast.packedGroup 6 0x335c047807880a7011c070800718023e7c301805300f22ebc66d8cd7015b170c074828508c200dc11b87790fb61e741158511092d014e0238f9f01c2180c003805300f33344030c5d100b702ec30c4053808e336c07080071802335c2e182cd01da118401b87810ef21d443ed879d0926014c79a822b05e2334c33583dd0002093c146808d0d723322029c46f04c6000431d8112808f0b0415e82b300f2353415f8c510136001c1668dc104f2011c7698d1d00b6034c16f80cb0032181c33580530e3a1f6410240538daa00247b28f850bba2f940298da9007e039c013405b85820af403c8007059a011c68e82bd058237042e282790566353415f8c510e8a02b45f2404780b60b0415e82b300f2353400382d5057e314404d8061008e3694025833701fd011e03082d51b8209e404d8db701fe083408c844d08ba03046d88dbf008e183478a8c99028236ea08cc3ff0e61018616b82d51b82171413c809b07b600fc030822101ea040c0c68119193236ec06081a304861cfa0a0c4cf06b1016e16082bd00f20afc62882b31a9a016c6d2800705aa370413c83db017e04840ba8c988243026c13e81bd00d20632079c16303e501e603c81210136001c30182bd059a02ec0a08e49010618647d285bd007e1db40a580f31a2e1d145ec414b97c6346c3468db48283001c3128639017601e409082810c060f6c00482d500ee18642e88141086103ce7d2804701e5050e0d688b6820f080408341418136002401f80611f4a009c06080f5032e08740758bed04fe05541794121800e02ec15e82bf189e09e403c8603189218642e88c531886075c4158359188e1174266894b189a147c62541079b6611546d540f382b60d6206ac3e503ca37ba03cc2bd020e001c4078f330566189472d87990106350415982bd00f2158a041c04b017901e66a5827903ae351202dc04b1f4900be2dc88d2800f18d40038e1f01e601e406a80831dbe00bc02d82b5198203cc5d58285000e0624004807702de327c0158cb70ba2010409b85ff0c2a0e7c3b583ad0766272a03bc5a50b5e16c403b813680b703cc03c805b01ab0a54105842e80b700bc66d80f3175e0a140418edf196a158c003812119a217440208019026e18e42d786010df205bc06a84791946016c1678487137504861428edf196a038c404814306c6328a079c0831dbe001c04580f30002158c70f8edf005e1ffc799805b02260ad465c84711975044e66a847119a5020e003808301f5038609082b505862fea041ce1f011600040178de700b6020c15a82c317f6302460280a7012f11c46034083805e335c6008cd3056e11c465a80a719a9016e170811280af336c1618c0a805701542ed82850062170c0414007841e3f6c13180e105860ad40178079000e0a54367802b1dbe2eac65e80ef041232dc0258ebb1f6e02f405f81b7197602642278cbf0aca070c79b81410dbe0a82015cc0b17f630245cf8edb0c06006c05182ad02c218e4363839d067a0c5c5ad802b181e30142e08056800f3f6c13180e1056a00bc03c808d010a0a341e7814b1dbe3edc6608cbd193e32ec0038cb7084e3aec65c80bf017a084402d8471082a025c3c6870108fe1c3c3ec8f8504560b942888900800f3f6c131844d000e0b940db414b9fb602341e78079051a098c07082c3056a00bc6058bfb18122fe40538edb180e027c0a58c03084e301423f805b08e210543c6870f1f0a0b9417188e68297176c60488210b86001c2f782e50fc210243d184010a1a125a070c1b503c63f6c01781b51dbe32d466d8b2700f2335c0a58baf052a03bc11a8cd100963edc05f80bd036e335404b844f01c233645ad81c3067e050211ac02f19ae01e466d81b51dbe32d47ed82090297098c01f828d1f6e328c66a82cf046233442138cd302961052118c44d000d06d60da820f80f23a4c1bc8018836b00bc60082b7196a180c1568edb0146027c0da41b791ca0b8c46341b59fb600bc15b8cb5014e336c03c8cd701da03840da829516b63c3c7a341b584c60a342138ca319a2176c04740e1805e335c66a8cd308fe11c447382e31191023e2e18ec3006d020e3a285ef05ca1c5a017c02f05820af403c808f06de06dc041829516b6038476f8be51b6e37041188da881c30acc15e85631a962f041188d42810706dc03c802f011e0e0400c83d505820af4004803f01160a3403e81b5014e3b7c04d8deb05960aac0138083041e085423e811701c106d601f82b3057a158c6a58d031f6e176c6a281b51ea906de0178079011e0dbc15f82bd020e312462780a7188e06dc14a8ba516b608c462241b7851a30542ed81b71ea9023e0178079011e387c0f1cea5017d023e1ea82bf05820af40838c511892313c76d801b013e06040478ba51d2608c400c86230c42311439b84248303086407e402f83c60604017829505660af403c86351dbe158c6a58bc10462350c105c36916b508261ff8430805f0acc15e8fdb01c618d476f85631a962f0413c85c5005e08c46a183631a0601542ed8f3883c7060415982bd00f200fc0f1826301160a3431a8edf1f6e158c6a58d031a8a17142ed85ef036b1f643f08701081210546a18427036a35020f1c2b3057a3f6c00086351bce3b7c79985631a96350c6a2827903c5060615f82c1057a01e40838c511892313c76d86030036) (ReplayFast.packedGroup 6 0x23e16182b500b6001c1448e35001a033c145803301ea023c0118bef174230ac61781690ce20f3c052865681eb0b0c15a805b000e0a2471a800d019e174c13180330012051c09d831d079e023c0118c2b183630bc113864101ea19c432b86f302b103d615a82c3185630bc2e08b5b184604541f885d91e6a195c3ec86f30cf61f442fb81fe811f174c04740cf817600cc02d800704a600242e980611eae0652066ca4b06b6257a030c00903da07940a281ce80b700cc006800700b601840678fdb019a25c40278113003609da066ce390022040a030c05b000e01840ec86251d46013c0f285d31c721af40098603062a3d8c0668618815b3d4c20640618c6a03d402d800d000e38ac01985d31c72212c008804d01760184122825902020adc1958009060e02b40954101974a30d45f98169189e0a1403f822d189103d631a80070646016c00686251c5600cc36785d31c72212c008801300520c5407480f502020adc056861900760a747b18d4f1a5a350464081a91a9102b63018d411782352c0568d4681570bb417580ab12f504066278ba518862fcc6298c3109c20444320840d02ca1ff43bb866b02020e1c1998f7881eb0ad4161806100760a747b18bef185e308460d8c2903560b22074c5e5025102ce37680b30c65016e31a80070512076402d800d00ea03a4063c033000e0a2411d808f004604b409b8601018e0adc6a384531a89023e76d8603055a006c051861902c2023a074c00704760a24004805701c31854050c26b026d023e30a8edb055a006c051829d17621794130405b8c6a001c14481d9011e09441278253000e08e411d828b051200cc006823f0012016c2d98603032a008c0f280d7033a19fc35c80a1056e03a45e0408f80660034003823b0512016c30180230176023a063c007025a0a240ec800d0cae00cc03f405780ae0bb41728a1b076e261a050c12d04c6313c1338c4901de1ae40b2807f0459023e003812d003218e414481d905160ad416183df00ae023c5d080ef184d023e12882530df204b431a828903b20b5404780a11da207f44ca860509163f42047c0c703f1015e04780568047008c15a82c31839031e7b18047832e011a019c00d000e01240198e17017e032c75280bd0f323f6a019c0330c6902766a586711a9d00de1728a008067001c0068033017e031c76f812d0cae027402889e7028e0f3c01b82b5001a001c02889e7079e04b400c86390df2195c145828904c60384054c361029d00de1458289177e05c401b409d800e0a2c2184075836e0bb41728a0c806f2f243388bcc8067012406f81c0804730d415b8d32801b00cc00380230116003407d40239c563bbc1b185a51cde10b2006c63511be0274367808b0a3a06240048033000e01240cd88df1d76279c144867f016612fc76f800d04c602a401b80770c721bb413081db0dba1b2437c87bd03d20c7405a80e1004601d45f18bdd17ce2f6c173844f0c7e2f842718bde80eb001c144800d03f60ccc30782630066038c0b880750e2a1d841b282e31292253448e893d124239da011c0f502e22f8c5f386711546295c55289a10046289207ac95505c62502070cd6f17a235cc6bb8c8f02d6036e337822c80f308040838da08067001c019800701f6010c1458e390c6900c601882c8806701e4019804901a61b3c0048e2b1dde169c06587991cca3df406d859301ea08840a880e081b700240c4842d00d637940f48303029100ce024808b01be3e9c01940798092034c1448eef0b4a169c0658cc30f3239947be807903c206240cb80da80f3034c36781f301ea01e2089c28902070d9c12d40fd9a7634d422a8d3681cf1b3c0f98151054100de01b863481c3065c0f940df915a0062023c2a7007f002411d8256806f0ad436780070012174c777808b051203ec0c4800d009200dc76f812d003218e436486c70dda1be41cf88df1d7601dc30c8601007e02d4106815d054100fe0fe89950a7614ac0bb8d591aba19c469d4025803a0882003c03f004a001c02380b1809618943cc807880c3018417482eb00ad025e6368cc5059232c2047c3b3034d01e605e8fa70181018e04d81211cf1015e45283b711e5011e218803f804a001c01f80470fe639247d240539c9200fc7d84047808e396c07a86350c4a1e6401f822107b60a040588197022e3b8c1ce40478c4a1e647d140378236016a012c04700ae009400380d301fa083407d81810116189405d86391c9225e436380371802014c030cf9d07620ecc4c14053808e009407d8001180a3024600800701be034c07e8213041a3e540c080e105d20a0c5ff8387067a0e7471b80970c0900de00386250c721b1c01289791c9203ec0458001008e015c06980fd04263e540c080e31f3e038430182c319ae01e466985d90b861184047803705061de4664879d070e124c19e8113073a38da012c04701c2001c0128f9f0c0601842184025808e00941618f9f01c2180c003806118060974023802505860384003800104c6302c60482cd084e300c0298ed317f208c431d8c0680a70004042826300c6302c166800905aa0b5c1468bff0cee0f7c11587d90fc604043a882f100a63b44050802702060e2460781c506122ff2029cc0b17fe19dc60486391d261be44bc862f14f500960238053194600940038c011f3e03843018cdb0bb6)))) (q (q (ReplayFast.packedGroup 6 0x38142d386c71dea0ac2004c00d0006001c00287f31bde027c0f683db059a38ac00480990ba638e40308f630c0601340d8812b018e0c5418181310c3202541a8802b058602ac6b98d0f17a209cc6b6402b9746304c61f802b186d008e00480d305be032c0bc80c30026010c31480f90361001600180071cc218d2001c635008e000c71a800d052e022c0038239006200d404683cf001201f410a8263025a006432b8639000a1b2437c85e9006602a4011403581be00240708133045100ce76d803f021900c601a8047000638d40068297011602341e78031025a006432b86390df202a46bb866f1ae500c60068003052e02340458031000e08e40238e35056a0b140198035079e3e94644816d1efd00d60038239001a000c14b808b1f6100ce0038239008e00240068003052e01f410a808d011600c411d8e3500a60f3c76f80331d7604b409b80771e7608442d98615018201fc19583110696177a019c00d00060a5c0298047000638d400682970116098c0968657000a10a2018c047028e001c0288031008e04cc0e48007000638d40068009052e022c03e803503f2339403c80748063011c0998007063a000c00682b5058a00c414b807d03f2026c6b18d311abe341c69f867100e500c602381471d760ad40998007063a04ec0e480031c6a00340048297011601f401a81f919ca026c03a803701f9003e76d80a08007001c14780470346098c006823906ea0c8c18a837d06f6006400782db0006038c4b883cf006231bc25f803b011e00ca01dc2b50586036a018c00d013a016c0184003801a0df400c800f05b60dec003831506460dd411c828f008e098c03883cf0076000c0c880bc80770154003400386f600341be8019001e0b6c1ba8071079e195c003831506460a3c13180571d7612fc0018033007605ac5f1866f17cd000e03880571d76001c11c8fb7001a0df400c800f05b60c5410d837506f60f3c32b832304760a3c0238263056a000c0e985650122024a001c071010600341be8019001e0b6c1ba8075000e08e47db8657062a0c8c11d828f069e011c13181f50386000a048c091179219bc5e64091856a18642fb816b01e9000e15a809100320b6c31c813700061bb42fb809301ea01fc0808bc71786113c5e240319776345c6858c7b0062347a02bc057000d01fe17682e5140a0eb450d4071800e0c541918239051e011c004820d0c6a14740c480ff042e07dc08f805709c63aea02bc28f086101560388051097e003402a8033007605ac0814055856a0b140af8bca801f0df400c837b000e0c541918375047208ec147804704c6003402b80e1014e038c1e780cf0132014425f800f00aa02e40b5803a801f01fc172800e81c703e47d040e180120b7c11481e5031d015e04d80e100ae064c15540e182723e92050c09d01c6016e02d80a1056e352c0158d408133003404c80b900aa02841638dc100563692023c04706ea076201fc2a9007d01c6006810700e2040c070802b1a960ae46e04107856a0b146838d5f179600ac6a8410397ca0ae45e040e19a820ae46d240c1873e1a6401f40b997ca0b1c5d240a1989e00ac621409d856a0b0c6088c2b174200ac6104099858a0b0c5d38c67183200ac62c4047808e18d203fc2c50586319c6358c1903662e9a038cd030572347202acc15058e3472007c2c50586319c5d38bf718d631746198c190bb6015401681090b8219041f98071001e1c440488f4a80af026c10d82aa808f003402382970116026405087f3004604b400c86570c721bb402b807f056e027201bc3cf025a006432b863906c20d6c3648347006d028602380070476180c09f8009014102660068047052e022c05f4047800e08e411d8263001a0df4191837b062a0a3c00c8047019e030408283cf01c2040c04c80b8820b1d9c07c40c1800e003411d831506fa006402380cf051e0dec191826301820f3c07080bf0207038c02d816b0209038e68182b71829038615a82c3017e036e5d0816b17dd0306003800d04760c541be8019008e033c147837b06460d3c11c826301c603ec31c8e210df21bb40fd81030316030409f80910bee10c402884bf01b6088c0838be7179e2f8c0708bda820f088c02a8105005a01c4388874d0e3a041c1678f85044a092c1238d6905ea167c37f410780aa00b40388d4f1a9604043824105992e320464d82cf0365036e5dd8d191a36347c01980da82070dec1be80190c721be40fd800704720a3c07d8e210dda038c006823b062a011c067839906460d3c13182b5132a000c060813f012217dc049822301ea04045de8bc9178603845e641018446015401680710e221c643f181011aaa34bc1f9854c82031c7401680550446176c7c28ed90bde0f4c1688599020a1bfa07ac223190e31f46458c8301c3176c32085c107e6168a049c0931a09033e3018edb021a028c7a78618808f08e400487f31bde08a408681ed008e031e7a78f36811f00ec0b5805b97820adc5d2403b992e326c64685db0c8219bc1344033977605ac63d400d801a016c04780331d4a3f6a019c635000e023c02d80330ba638e40308011002601340ea8c7f007602ec7b186d1048a064c62a403b8d9e189463f803b1e850296363839c811f18d400382890012174c070808e806f00dc35c408f80b6001c1448e35001a033c04780c700e9) (q (ReplayFast.packedGroup 6 0xac181823c801700340048003003e002c1c180248017000c004801f001a31fc3f9806504be169401a85e50b620f6c0058c0d00860046004800d0fe631fc03282448017007c0068009000600443f98c7f00ca097c67185b10b5e169406b81ef03ca3794312880f1ee602fc70b803311aa11a405e8f3b02fa068c09e802900960c4c25c83c90042186422b80230062002a008c3db01a63ea410980111cfd007e006801f004e3be40f28fd70d79009e0018009001a007c012c01905b61af403283c5048a013a008c2dd02fe00440dd8104803f003400480030fe631fc032825f0b4a16bc00f86f3004e0aec702401f801a002401e87f318fe019412f85e50b6216946f286251156203c166804500060e8c1c38351007e011c1e58145004a3f3c7158245003e00b2012c0090c4a22ac006880f1c2e22c40124047801a1fcc1ed80030166010e3568152807f00241a88387001a1fcc63f806504be17940f6862500060a7401f8fcf048a0c6470286c7074100fe01e8003077e02fa01ec00d00120b3402283db0006034c7328fa905ba1b4c065801100d205e401e82ef053e06ec07b403d807a064c082403d86160e82007c01b001d00d6037831f026100ce01e8142801b003431a403184f22faa013c625059a01141ed86f303fe08ba006c0030c06002401383c10d621ab47b1801b059a01141ed86250c2e0034158402b8c4a002400183a30c723b4437986f9004a007e17482eb003d009600183a3004a019c01589d3116a272c02389d480570bb40ab80dc804f009c0388009000210a2013c071086100964ee82ed11810036117827b0076097a004c00d18fe079412480090c69008616082b9012e32da005c03105660d646a840098012023405d800d0fe6093c129800900a6008463f80d703ca07b40628e5b101e1894166804500060f2c0a289791eda000c1e5806d0c1e0e8c4558085017a07447e7852f0d720bb4015800b040e0164370880b00be1a1c0578a4e801302ec0044017864a0c8414c4009801a31fc0f682cd008a000c01083cb028a3bf40f787f300ca035c00481f9023e094c0f28625115610c421780b1002e07442548026803f23cc47788dd0d0e0172004c00305320df41668045001a31fc01083cb028a002431288ab001a1fcc1278253047e31fc0f781e503da396c4078003074618e4218842f0d9202c400b81d1126203c427d802509c600fc00f84db157e19bc02140278962159a012c0ed01de2e7c1598ba08043008431a4023806a132415982c1004e358a010c625001a008463f80d703da021411083091dc60e82004c37b0011008600687f304a631fc0f682cd008a000c01182991f8e008418983a0804700343f9825318fe07b416680450006174c04380218bfe1a54095400d81760032007c011004900360ee863500e618d4007804d010a1894455808d00fa022c0018be9001a0a4c1298f430b520cb401180208057033453f400d80060134042800f001a189445582cd008a0a341898def021a08a40f783bf023e00ac25680710dcd00ae001800d001e0c4c026828d1bde07bc1668045010a1894114811f021a0e5c1df80d706fa0d3c04580570c0622ac0158619030e160c2d484b480570b3402280850c4a08a4046808b0962189445581fb1da6183c31c86dd006600fc02a82ed005500ce0fd8003074600cc17683e10ee21fbc02d811d122e152c48a40338ad60184019817700b233ca019c95b0a1e29ea007c3db009a022c028829305aa093c1298003001a021431288ab011a01f401183cb037e003c0f9803309ea01c4214403380a2000c1ed8293049e013403e82d5011a094c04286251156022c01183cb001e03640e581471c6e018c006860f0536149c03886390dba3b44019810b007d00ce00183a3024a1ae4176803300b233cc29f817a80b312342458a5e80a30c84001404d81760142023c2071fbd00b6023804d1b3a1384016405780b20a0200fc8fb112a239400f88d680a3015c31a404d808e01346ce802d058e1734028400b948e002c53d405780ae01ce11d8f4280af015c31a40718ba23d0a02dc1a500b6225a030c8ef11d2142c478405d80ba080c449405d91ce23bc4728a3511e500fe01f889680b7144448540578862174414c860306fa04da02acacb14e62a4c2db82331599014e14580df05b501466c38d8317ae02b46cc404d808e367461b84e1009900b65e98d791b06360461b802d00b9013661b8c3f174630e408780ac808f2fc41638c928087321c15b8bf4807f242c28889088077199c331812a806f177c12640359ebe201a019ca5314fa29dc53885391ce63784764403182ce33fc6758bb5015a33a2015c1990a2229c2013c4e109be371a010c31100423d8a011c2d5059a01141ed82a5077e0994013821f04da0cb2009ccc1056e302a007c287037e06e4079400d872a028c7b1400b86b6256a004c1e503de01bc0be400783ce07c407f40058de607fc33d40038012001400380031c56002c00680990086030c065804e801b00240028007000638ac0068e391096004c007400b9fb63bbc2e986348013001c0068003000a008c1ed8e2b0012002c04c80430186032c16f81ed03ca0f941bb82ae8017035418a837900320b7c16d800b03da02940864009800e003400187f31bde18940f6809f0012010c42582210186) (ReplayFast.packedGroup 4 0x2d6c0f48df50192393200ac00700020a641be865700320dec1e788ab0a22003635a82ed1361001e31a80fb000600341e4820d000202d405b81bb1e6e04d40038319063e38e414b80e70d9e07bc06887bd0d92003a003c003001a0f24003800f801e18e2003c00d00060f24106800103763cdc00f80070a3a066c0e68e091fc211e473a81c70de606144698015025d007e004829906d21b3c15040118df63a4c007c9350a0d003631a80fb001a086477c8270801b00440008edf001a000c1e58f0f03120e84189831b06160534000851d12de003c49a8038801f315c37986f9005d0036001800f001a004637686eb0c71003e07d80030002158431a83c100123bf476f8f3704c20da414c8049027e33b42ff83a0801b0f2c7cc819e801709ec15040098e4e0a52000c0090016000400680030c4a22ac3f98e5b18fe003c0f281ef0c6a007c0088f8b01d213f479b877f06e206bc09382eb006d007e37680230d5a09ba008c011001a31fc0f2801f00de090200fc00d0fe6004412c80091cb6189463f81ef03ca07b400f400b801a002c0108c7f03ca0d9c7c540218c6a003463f800b0006008c01081e500de1e2a011c625059a01141ed86150dda185c356803b045d00860068c7f03de07940f6800b0fe609643128e5b0012007e1ed86390d8e))) (q (ReplayFast.packedGroup 3 0x1404588d30112315c00c88ab0b71001e00c8e9300320014045808100f602240008003029a0e1c787863906261b24003834d00ee39ba003c3d903d607bc23b80eb1dbe0082002c635001600040018007000a0f147ed400980121f4a005c001000e00140088fda801300243378930800b001400183c50021002600982b3057e30aa002c00100060024367801f0dda1ab413d800701ca185400a85d3063e001400c822f0076098400e801b02e60a8c35983c90782005c3fb88ab1e8214940d0800b0306087a011c511079d00861d083ca803f005411c8003063e002477e800701ca000409680190c721b2409f842f00d6) (q (ReplayFast.packedGroup 2 0xef474b83c7017e00144258008801b0034005800701ca185c30a800f83fe077a006c005011a000c00583c50032001c000800c8017002c007400d879e22ac091800c801f001c00080191d26195c455800d000a3f6c0468022800f18d4020800680171bcc00740078032000c00386b10c71001e003819f0002) (ReplayFast.packedGroup 0 0xc6a001c072800b0c2e185400780010006002c003800d1fb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20613 : (runProg 6 (evenMask 217) (s20613,get4 s20613 0) p20613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h86 h88 h90 h100 h102 h104 h108 h116 h120 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z5432,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1733 u36 36),Z6906,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u113 Z2732 113)⟩,⟨⟨(R u100 Z180 100),Z4658,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z987 24),(R Z5789 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2027 u104 104),Z7071,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4879,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1261,Z6059,Z1261,Z1261⟩,⟨(R u44 Z2245 44),(R (R Z7291 u116 116) u122 122),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3318⟩,⟨⟨(R Z614 u108 108),Z5071,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1438,Z6623,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7649 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5476 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1800 100),Z6936,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u65 Z233 65),Z4751,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1032 22),(R Z5810 u102 102),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2108,Z7176,Z2108,Z2108⟩,Z3195⟩,⟨⟨Z459,(R Z4912 u102 102),Z459,Z459⟩,⟨(R u90 Z1326 90),Z6163,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2330,(R Z7359 u116 116),Z2330,Z2330⟩,Z3412⟩,⟨⟨Z669,(R Z5163 u102 102),Z669,Z669⟩,⟨Z1499,Z6716,Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z7690 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4238,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z5508,Z922,Z922⟩,⟨Z1912,(R Z6981 u122 122),Z1912,Z1912⟩,(R u49 Z2921 49)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4783,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z5834,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨(R u44 Z2137 44),(R Z7199 u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u63 Z3237 63)⟩,⟨⟨Z500,(R Z4957 u102 102),Z500,Z500⟩,⟨Z1376,(R Z6291 u122 122),Z1376,Z1376⟩,⟨Z2360,Z7434,Z2360,Z2360⟩,Z3495⟩,⟨⟨Z711,Z5220,Z711,Z711⟩,⟨(R u90 Z1533 90),Z6782,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2543 49),(R Z7730 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,(R Z5720 u102 102),Z969,Z969⟩,⟨Z1937,(R (R Z7019 u104 104) u116 116),Z1937,Z1937⟩,(R u127 Z3056 127)⟩,⟨⟨Z349,Z4845,Z349,Z349⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5887,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2156,(R Z7250 u104 104),Z2156,Z2156⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z557 79),(R Z5027 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1413,(R Z6507 u104 104),Z1413,Z1413⟩,⟨Z2387,(R (R Z7487 u116 116) u122 122),Z2387,Z2387⟩,Z3585⟩,⟨⟨(R u79 Z742 79),(R Z5279 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1629,Z6835,Z1629,Z1629⟩,(R u113 Z2633 113),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z768 15),Z5450,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1737,(R Z6910 u104 104),Z1737,Z1737⟩,(R u113 Z2743 113)⟩,⟨⟨(R u100 Z185 100),Z4733,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z998,(R Z5794 u102 102),Z998,Z998⟩,⟨Z2034,Z7080,Z2034,Z2034⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z414 1),Z4885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),Z6079,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2252 44),(R Z7306 u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3325⟩,⟨⟨(R u15 Z621 15),(R Z5093 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,Z6667,Z1447,Z1447⟩,⟨(R u44 Z2472 44),(R Z7660 u104 104),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z4062,Z35,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),Z5483,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6942,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,(R u127 Z2847 127)⟩,⟨⟨Z247,Z4762,Z247,Z247⟩,⟨Z1069,Z5818,Z1069,Z1069⟩,⟨Z2113,(R Z7181 u104 104),Z2113,Z2113⟩,Z3203⟩,⟨⟨(R Z483 u26 26),Z4922,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R u90 Z1336 90) u122 122),Z6195,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2344,(R Z7392 u116 116),Z2344,Z2344⟩,Z3433⟩,⟨⟨Z689,Z5167,Z689,Z689⟩,⟨Z1504,Z6731,Z1504,Z1504⟩,⟨(R u113 Z2527 113),Z7703,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4326,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z939,Z5606,Z939,Z939⟩,⟨(R Z1920 u102 102),(R Z6985 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2952 113)⟩,⟨⟨(R u15 Z309 15),Z4805,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1095 22),Z5843,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2141,Z7227,Z2141,Z2141⟩,(R u127 Z3249 127)⟩,⟨⟨(R u90 Z505 90),Z4962,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1390,Z6411,Z1390,Z1390⟩,⟨Z2364,Z7440,Z2364,Z2364⟩,Z3505⟩,⟨⟨Z715,Z5245,Z715,Z715⟩,⟨(R u90 Z1545 90),(R Z6790 u116 116),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2547 49),(R Z7766 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4538,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z974,Z5726,Z974,Z974⟩,⟨Z1941,(R (R Z7035 u116 116) u122 122),Z1941,Z1941⟩,(R u127 Z3063 127)⟩,⟨⟨(R u24 Z365 24),Z4852,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5963,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2180,Z7255,Z2180,Z2180⟩,(R u63 Z3274 63)⟩,⟨⟨Z579,Z5034,Z579,Z579⟩,⟨(R u90 Z1422 90),Z6547,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2396 u102 102),(R Z7585 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3595⟩,⟨⟨(R u79 Z746 79),Z5288,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,(R (R Z6866 u104 104) u116 116),Z1655,Z1655⟩,(R Z2645 u116 116),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z5457,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1786 u36 36),Z6917,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u22 Z2773 22)⟩,⟨⟨Z194,Z4739,Z194,Z194⟩,⟨(R Z1017 u88 88),(R Z5798 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2052 u36 36),(R Z7115 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z437 65),Z4892,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R Z6099 u122 122),Z1287,Z1287⟩,⟨(R u44 Z2261 44),Z7335,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3351⟩,⟨⟨(R u79 Z646 79),Z5100,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,(R Z6699 u122 122),Z1471,Z1471⟩,⟨(R Z2504 u104 104),(R (R Z7672 u104 104) u122 122),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z5490,Z864,Z864⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),Z6960,(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,(R u120 (R (R Z2906 u104 104) u116 116) 120)⟩,⟨⟨(R u22 Z267 22),Z4769,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1074 u86 86),Z5823,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2122,Z7189,Z2122,Z2122⟩,Z3218⟩,⟨⟨(R u90 Z488 90),(R Z4928 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R u90 Z1340 90) u122 122),Z6219,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2349,Z7421,Z2349,Z2349⟩,Z3454⟩,⟨⟨Z694,Z5186,Z694,Z694⟩,⟨(R u22 Z1514 22),(R Z6757 u104 104),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2531 113),Z7710,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4342,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z949,Z5655,Z949,Z949⟩,⟨Z1927,Z6990,Z1927,Z1927⟩,Z2977⟩,⟨⟨(R u79 Z331 79),Z4811,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1135 24),Z5856,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2146,Z7238,Z2146,Z2146⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z539 79),Z4989,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1399,(R Z6447 u122 122),Z1399,Z1399⟩,⟨Z2369,Z7451,Z2369,Z2369⟩,Z3551⟩,⟨⟨Z719,Z5256,Z719,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6818,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z7827 u104 104) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3765⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4598 u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z979,Z5734,Z979,Z979⟩,⟨Z1978,(R Z7046 u104 104),Z1978,Z1978⟩,Z3086⟩,⟨⟨Z375,Z4857,Z375,Z375⟩,⟨(R (R u24 Z1207 24) u56 56),Z6015,(R (R u24 Z1207 24) u56 56),(R (R u24 Z1207 24) u56 56)⟩,⟨(R (R Z2188 u108 108) u122 122),Z7270,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u44 Z585 44),Z5045,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1427,(R Z6567 u122 122),Z1427,Z1427⟩,⟨Z2401,Z7639,Z2401,Z2401⟩,Z3615⟩,⟨⟨(R u79 Z754 79),Z5294,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6889,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2671 u36 36),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z5462,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1796 100),Z6930,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2804 u86 86) u102 102)⟩,⟨⟨(R u65 Z225 65),Z4745,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5803 u102 102),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2083,Z7126,Z2083,Z2083⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z447 65),Z4903,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1319 90),Z6139,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2295,(R Z7346 u104 104),Z2295,Z2295⟩,Z3359⟩,⟨⟨(R u79 Z657 79),Z5144,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1494,(R (R Z6707 u116 116) u122 122),Z1494,Z1494⟩,⟨(R u49 Z2512 49),(R Z7685 u116 116),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4174,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z904 90),Z5499,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1893,Z6973,Z1893,Z1893⟩,(R u120 (R (R (R Z2910 u88 88) u104 104) u116 116) 120)⟩,⟨⟨(R Z294 u86 86),Z4776,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z5828,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2133,Z7193,Z2133,Z2133⟩,(R Z3226 u122 122)⟩,⟨⟨Z496,Z4935,Z496,Z496⟩,⟨Z1366,Z6227,Z1366,Z1366⟩,⟨Z2354,(R Z7427 u104 104),Z2354,Z2354⟩,Z3463⟩,⟨⟨Z703,Z5211,Z703,Z703⟩,⟨(R u90 Z1527 90),Z6766,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2538 113),(R Z7720 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4356,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z961,Z5683,Z961,Z961⟩,⟨Z1931,Z6999,Z1931,Z1931⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z341 79),Z4834,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),Z5865,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2151 44),Z7244,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z550 79),Z5005,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1403,Z6487,Z1403,Z1403⟩,⟨Z2380,(R Z7483 u116 116),Z2380,Z2380⟩,Z3572⟩,⟨⟨(R u15 Z730 15),Z5264,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6829,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R (R Z7852 u116 116) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3793⟩⟩,⟨⟨⟨Z173,Z4634,Z173,Z173⟩,⟨(R u24 Z983 24),Z5745,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2002,Z7051,Z2002,Z2002⟩,(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z401 u104 104),(R Z4872 u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1256 u26 26),Z6031,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2237 u108 108),Z7279,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z602,Z5058,Z602,Z602⟩,⟨(R u90 Z1433 90),(R Z6591 u116 116),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7643,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3633⟩,⟨⟨(R u15 Z760 15),Z5301,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6901,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2706 49),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),Z5439,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1734 u36 36),Z6907,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u113 Z2733 113)⟩,⟨⟨(R u100 Z182 100),Z4678,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u24 Z988 24),(R Z5790 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z2028 u104 104),Z7074,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,⟨⟨Z406,Z4881,Z406,Z406⟩,⟨(R u90 Z1262 90),Z6063,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2246 44),Z7296,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3319⟩,⟨⟨(R Z615 u108 108),Z5072,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1439,(R Z6627 u122 122),Z1439,Z1439⟩,⟨Z2454,Z7650,Z2454,Z2454⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4046,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5477 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,Z6937,Z1808,Z1808⟩,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R u65 Z237 65),Z4753,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1049,(R Z5812 u102 102),Z1049,Z1049⟩,⟨Z2109,Z7177,Z2109,Z2109⟩,Z3196⟩,⟨⟨Z470,Z4917,Z470,Z470⟩,⟨(R u90 Z1328 90),(R Z6167 u122 122),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2339,(R Z7374 u116 116),Z2339,Z2339⟩,Z3417⟩,⟨⟨Z671,(R Z5164 u102 102),Z671,Z671⟩,⟨Z1500,Z6719,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z7693,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4246,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,Z5600,Z925,Z925⟩,⟨Z1913,Z6982,Z1913,Z1913⟩,(R u49 Z2927 49)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4801,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z5837,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨(R u44 Z2138 44),Z7200,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u90 Z501 90),Z4958,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1381,Z6306,Z1381,Z1381⟩,⟨Z2361,Z7435,Z2361,Z2361⟩,Z3496⟩,⟨⟨Z712,Z5221,Z712,Z712⟩,⟨(R u90 Z1538 90),Z6785,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2544 49),(R (R Z7731 u116 116) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4518 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z970,(R Z5721 u102 102),Z970,Z970⟩,⟨Z1938,(R (R Z7021 u104 104) u122 122),Z1938,Z1938⟩,(R u127 Z3057 127)⟩,⟨⟨Z353,Z4847,Z353,Z353⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5947,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2167,Z7251,Z2167,Z2167⟩,(R u63 Z3268 63)⟩,⟨⟨Z562,(R Z5028 u102 102),Z562,Z562⟩,⟨Z1414,(R Z6531 u122 122),Z1414,Z1414⟩,⟨Z2390,(R Z7488 u122 122),Z2390,Z2390⟩,Z3586⟩,⟨⟨(R u79 Z743 79),(R Z5281 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,(R Z6836 u116 116),Z1645,Z1645⟩,(R u113 Z2634 113),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),Z5452,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1753 100),(R Z6914 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2744 113)⟩,⟨⟨(R u100 Z186 100),Z4734,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z999,(R Z5795 u102 102),Z999,Z999⟩,⟨Z2039,(R Z7081 u122 122),Z2039,Z2039⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z415 1),Z4887,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z6087,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2254 44),Z7321,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3326⟩,⟨⟨(R u15 Z622 15),Z5094,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,(R Z6671 u122 122),Z1452,Z1452⟩,⟨Z2478,(R Z7667 u104 104),Z2478,Z2478⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5484,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z6943 u116 116),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,(R u127 Z2849 127)⟩,⟨⟨(R u22 Z261 22),Z4764,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1070 u86 86),Z5819,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2115,Z7184,Z2115,Z2115⟩,Z3211⟩,⟨⟨(R Z484 u26 26),Z4924,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R u90 Z1337 90) u122 122),Z6199,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2345,(R (R Z7396 u116 116) u122 122),Z2345,Z2345⟩,Z3434⟩,⟨⟨Z690,Z5170,Z690,Z690⟩,⟨(R u22 Z1508 22),Z6749,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2528 113),(R Z7705 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4328,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,Z5607,Z940,Z940⟩,⟨(R Z1922 u102 102),Z6986,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u15 Z315 15),Z4806,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1101 22),Z5845,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2143,(R Z7235 u116 116),Z2143,Z2143⟩,(R u127 Z3250 127)⟩,⟨⟨Z507,Z4964,Z507,Z507⟩,⟨Z1392,Z6415,Z1392,Z1392⟩,⟨Z2365,(R Z7441 u116 116),Z2365,Z2365⟩,Z3506⟩,⟨⟨Z716,Z5247,Z716,Z716⟩,⟨(R Z1550 u86 86),Z6791,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2548 49),(R (R Z7767 u116 116) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z975 24),Z5727,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1942,(R Z7036 u122 122),Z1942,Z1942⟩,Z3071⟩,⟨⟨Z366,Z4853,Z366,Z366⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5987,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R (R Z2183 u108 108) u122 122),Z7263,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u44 Z580 44),Z5035,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1423 90),Z6555,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2397,(R (R Z7631 u116 116) u122 122),Z2397,Z2397⟩,Z3596⟩,⟨⟨(R u79 Z747 79),Z5290,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R Z6881 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R (R Z2668 u36 36) u56 56),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3978,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z789 79),Z5458,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1787 u36 36),Z6920,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2774 u56 56)⟩,⟨⟨(R u1 Z201 1),Z4740,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5800 u102 102),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R (R Z2053 u36 36) u56 56),Z7116,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z440 65),Z4893,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1315 90),Z6103,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z7340 u116 116),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3352⟩,⟨⟨(R u79 Z647 79),Z5134,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R Z6703 u116 116),Z1478,Z1478⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7675 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4138,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z876 22),Z5492,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1871,Z6969,Z1871,Z1871⟩,(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩,⟨⟨Z269,Z4772,Z269,Z269⟩,⟨(R u24 (R u22 Z1077 22) 24),Z5824,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2125,Z7190,Z2125,Z2125⟩,Z3223⟩,⟨⟨(R u90 Z491 90),Z4930,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1341,(R Z6221 u116 116),Z1341,Z1341⟩,⟨Z2350,Z7423,Z2350,Z2350⟩,Z3456⟩,⟨⟨Z695,Z5188,Z695,Z695⟩,⟨(R u22 Z1515 22),(R Z6761 u116 116),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2534 113),(R Z7714 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3727⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨Z950,Z5659,Z950,Z950⟩,⟨Z1928,(R Z6991 u122 122),Z1928,Z1928⟩,(R Z2989 u26 26)⟩,⟨⟨(R u79 Z334 79),Z4812,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1136 24),Z5858,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u44 Z2147 44),Z7239,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z543 79),Z4991,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1400,Z6455,Z1400,Z1400⟩,⟨Z2375,(R Z7461 u104 104),Z2375,Z2375⟩,Z3553⟩,⟨⟨Z720,(R Z5259 u102 102),Z720,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6819,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3767⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4602 u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z980,Z5736,Z980,Z980⟩,⟨Z1980,Z7047,Z1980,Z1980⟩,(R u44 Z3087 44)⟩,⟨⟨Z380,Z4858,Z380,Z380⟩,⟨Z1235,(R Z6019 u116 116),Z1235,Z1235⟩,⟨Z2229,(R Z7274 u104 104),Z2229,Z2229⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨Z586,Z5049,Z586,Z586⟩,⟨Z1429,Z6571,Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7640 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3618⟩,⟨⟨(R u79 Z757 79),Z5296,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6890,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2672 u36 36) u56 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z5463,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1797 100),Z6933,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2806⟩,⟨⟨(R u65 Z226 65),Z4747,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,(R Z5806 u102 102),Z1023,Z1023⟩,⟨Z2104,(R Z7127 u122 122),Z2104,Z2104⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z450 65),Z4904,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1320 90),Z6147,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2319,(R Z7350 u116 116),Z2319,Z2319⟩,Z3380⟩,⟨⟨(R u79 Z658 79),Z5146,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1495,(R Z6711 u122 122),Z1495,Z1495⟩,⟨(R u49 Z2514 49),(R (R Z7686 u116 116) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4182,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z905 90),Z5501,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1894,Z6974,Z1894,Z1894⟩,(R u120 (R (R (R Z2911 u88 88) u104 104) u116 116) 120)⟩,⟨⟨(R Z295 u102 102),Z4779,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1081 22),Z5830,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2134,Z7194,Z2134,Z2134⟩,(R Z3228 u122 122)⟩,⟨⟨(R u90 Z497 90),Z4936,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1367,(R Z6231 u122 122),Z1367,Z1367⟩,⟨Z2357,Z7430,Z2357,Z2357⟩,Z3465⟩,⟨⟨Z705,(R Z5213 u102 102),Z705,Z705⟩,⟨Z1529,Z6768,Z1529,Z1529⟩,⟨(R u113 Z2540 113),Z7721,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4362,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z964,Z5694,Z964,Z964⟩,⟨Z1932,(R Z7013 u116 116),Z1932,Z1932⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z343 79),Z4836,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z5868,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2152 44),(R Z7245 u116 116),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z551 79),Z5008,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1404,(R Z6490 u122 122),Z1404,Z1404⟩,⟨Z2381,Z7484,Z2381,Z2381⟩,Z3575⟩,⟨⟨(R u15 Z731 15),Z5266,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6831,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2598 49),Z3794⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4636,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z984,Z5748,Z984,Z984⟩,⟨Z2016,Z7057,Z2016,Z2016⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4874 u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1257 u26 26),Z6035,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2238 u108 108),(R Z7287 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z608,Z5062,Z608,Z608⟩,⟨(R u90 Z1434 90),Z6595,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7644,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3635⟩,⟨⟨(R u15 Z761 15),Z5308,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6902,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2719 49),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z5443,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1735 u36 36),Z6908,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u113 Z2738 113)⟩,⟨⟨(R u100 Z183 100),Z4686,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u24 Z989 24),(R Z5791 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2029,Z7078,Z2029,Z2029⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z408 1),Z4882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1264 90),Z6067,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2248 44),(R Z7304 u116 116),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3320⟩,⟨⟨(R Z616 u108 108),Z5090,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1440,Z6659,Z1440,Z1440⟩,⟨(R u44 Z2465 44),(R Z7651 u122 122),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4050,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5479 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z6938,Z1817,Z1817⟩,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u65 Z238 65),Z4757,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1063,(R Z5816 u102 102),Z1063,Z1063⟩,⟨Z2110,Z7178,Z2110,Z2110⟩,Z3197⟩,⟨⟨Z472,Z4919,Z472,Z472⟩,⟨(R u90 Z1331 90),Z6174,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2342,(R (R Z7380 u104 104) u116 116),Z2342,Z2342⟩,Z3420⟩,⟨⟨Z676,Z5165,Z676,Z676⟩,⟨(R u22 Z1502 22),Z6720,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2525 113),Z7695,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4318,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,Z5601,Z926,Z926⟩,⟨Z1917,Z6983,Z1917,Z1917⟩,(R u49 Z2930 49)⟩,⟨⟨Z300,Z4802,Z300,Z300⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5838,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨(R u44 Z2139 44),(R Z7201 u122 122),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u90 Z502 90),Z4959,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1388,Z6311,Z1388,Z1388⟩,⟨Z2362,Z7436,Z2362,Z2362⟩,Z3498⟩,⟨⟨Z713,Z5236,Z713,Z713⟩,⟨(R u90 Z1539 90),(R Z6786 u104 104),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2545 49),(R Z7732 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4522,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z971 24),(R Z5723 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1939,(R Z7031 u116 116),Z1939,Z1939⟩,(R u127 Z3061 127)⟩,⟨⟨(R u24 Z356 24),(R Z4850 u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z5955,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2169,Z7253,Z2169,Z2169⟩,(R u63 Z3270 63)⟩,⟨⟨Z565,Z5030,Z565,Z565⟩,⟨(R Z1415 u26 26),Z6535,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2393,Z7567,Z2393,Z2393⟩,Z3589⟩,⟨⟨(R u79 Z744 79),(R Z5283 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),Z6837,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2635 113),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),(R Z5455 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1763 u102 102),Z6915,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2745 113)⟩,⟨⟨(R u100 Z187 100),Z4736,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1004,(R Z5796 u102 102),Z1004,Z1004⟩,⟨Z2045,Z7096,Z2045,Z2045⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z426 1),Z4889,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,(R Z6091 u116 116),Z1273,Z1273⟩,⟨(R u44 Z2255 44),(R Z7329 u116 116),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3327⟩,⟨⟨(R u15 Z634 15),Z5097,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1453,(R Z6691 u116 116),Z1453,Z1453⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7669 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4122,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5486,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6944,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u127 Z2850 127)⟩,⟨⟨Z262,Z4766,Z262,Z262⟩,⟨(R Z1071 u86 86),Z5821,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2116,(R Z7185 u116 116),Z2116,Z2116⟩,Z3212⟩,⟨⟨(R Z485 u26 26),Z4925,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6203,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2347,Z7412,Z2347,Z2347⟩,Z3451⟩,⟨⟨Z691,Z5178,Z691,Z691⟩,⟨(R u22 Z1509 22),Z6752,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2529 113),Z7708,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4334 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,Z5630,Z941,Z941⟩,⟨Z1925,Z6988,Z1925,Z1925⟩,(R u113 Z2958 113)⟩,⟨⟨(R u15 Z320 15),Z4808,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1129,Z5852,Z1129,Z1129⟩,⟨Z2144,Z7236,Z2144,Z2144⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z518 15),Z4965,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,Z6419,Z1393,Z1393⟩,⟨Z2366,Z7442,Z2366,Z2366⟩,Z3517⟩,⟨⟨Z717,Z5250,Z717,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6792 u122 122),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7799 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3762⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨(R u24 Z976 24),Z5730,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1949,Z7038,Z1949,Z1949⟩,(R u44 Z3081 44)⟩,⟨⟨(R u24 Z369 24),Z4854,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5991,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨(R (R Z2185 u108 108) u122 122),Z7268,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R u44 Z581 44),Z5042,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1424 90),(R Z6559 u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2398 u102 102),Z7633,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3613⟩,⟨⟨(R u79 Z748 79),Z5291,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),Z6884,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R Z2669 u56 56),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z790 79),Z5459,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1788 u36 36),Z6921,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u120 Z2781 120)⟩,⟨⟨(R u1 Z213 1),(R Z4742 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5801 u102 102),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R Z2055 u36 36) u56 56),Z7118,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z441 65),Z4899,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1316 90),Z6131,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z7342 u122 122),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3355⟩,⟨⟨(R u79 Z648 79),Z5136,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1481,(R (R Z6705 u116 116) u122 122),Z1481,Z1481⟩,⟨(R u49 Z2509 49),(R Z7677 u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4142,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z877 22),Z5495,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1873,Z6971,Z1873,Z1873⟩,(R u120 (R (R (R Z2908 u88 88) u104 104) u116 116) 120)⟩,⟨⟨Z275,Z4773,Z275,Z275⟩,⟨(R u24 (R u22 Z1078 22) 24),Z5826,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2130,Z7191,Z2130,Z2130⟩,(R Z3224 u122 122)⟩,⟨⟨Z492,Z4931,Z492,Z492⟩,⟨Z1343,(R Z6223 u116 116),Z1343,Z1343⟩,⟨Z2351,Z7424,Z2351,Z2351⟩,Z3458⟩,⟨⟨Z697,Z5189,Z697,Z697⟩,⟨Z1516,Z6762,Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R (R Z7715 u104 104) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4354,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z951,Z5661,Z951,Z951⟩,⟨Z1929,Z6993,Z1929,Z1929⟩,(R Z2990 u26 26)⟩,⟨⟨(R u79 Z335 79),Z4827,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1167,Z5859,Z1167,Z1167⟩,⟨(R u44 Z2148 44),Z7240,(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z544 79),(R Z5003 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1401,(R Z6482 u116 116),Z1401,Z1401⟩,⟨Z2377,(R Z7465 u116 116),Z2377,Z2377⟩,Z3555⟩,⟨⟨Z722,Z5260,Z722,Z722⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6826 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2577 113),(R (R Z7841 u116 116) u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3773⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4606 u102 102),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z981 24),Z5738,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1981,Z7049,Z1981,Z1981⟩,(R u44 Z3090 44)⟩,⟨⟨Z390,(R Z4869 u102 102),Z390,Z390⟩,⟨Z1247,Z6023,Z1247,Z1247⟩,⟨Z2230,(R (R Z7275 u104 104) u116 116),Z2230,Z2230⟩,(R u127 Z3296 127)⟩,⟨⟨Z593,Z5052,Z593,Z593⟩,⟨(R u90 Z1431 90),Z6579,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7641,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3620⟩,⟨⟨Z758,Z5297,Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6898 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2673 u36 36) u56 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z794 79),(R Z5473 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1798 100),Z6934,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z2826 63)⟩,⟨⟨(R u65 Z227 65),Z4749,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1025 22),(R Z5807 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2105,(R (R Z7171 u116 116) u122 122),Z2105,Z2105⟩,Z3177⟩,⟨⟨(R u65 Z452 65),Z4906,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1322 90),Z6155,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2321,Z7351,Z2321,Z2321⟩,Z3395⟩,⟨⟨(R u79 Z659 79),(R Z5159 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1496,Z6713,Z1496,Z1496⟩,⟨(R u49 Z2515 49),(R Z7687 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4194,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u86 86),Z5504,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1897,(R Z6975 u104 104),Z1897,Z1897⟩,Z2912⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4780,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z5831,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2135,(R Z7195 u104 104),Z2135,Z2135⟩,(R Z3229 u122 122)⟩,⟨⟨Z498,Z4954,Z498,Z498⟩,⟨Z1369,Z6255,Z1369,Z1369⟩,⟨Z2358,(R Z7431 u116 116),Z2358,Z2358⟩,Z3489⟩,⟨⟨Z708,Z5214,Z708,Z708⟩,⟨Z1530,Z6780,Z1530,Z1530⟩,⟨Z2541,(R Z7727 u116 116),Z2541,Z2541⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4364,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z966,Z5704,Z966,Z966⟩,⟨Z1935,Z7014,Z1935,Z1935⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z344 79),Z4838,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),Z5871,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,Z7246,Z2154,Z2154⟩,Z3264⟩,⟨⟨(R u79 Z555 79),Z5010,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1411,(R Z6491 u122 122),Z1411,Z1411⟩,⟨Z2384,(R Z7485 u122 122),Z2384,Z2384⟩,Z3581⟩,⟨⟨(R u15 Z734 15),Z5267,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1606,(R Z6832 u104 104),Z1606,Z1606⟩,(R u49 Z2610 49),Z3795⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4642,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z985,Z5749,Z985,Z985⟩,⟨(R Z2024 u104 104),Z7069,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4876,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),Z6043,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2240 u108 108),Z7288,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3300 127)⟩,⟨⟨Z612,Z5068,Z612,Z612⟩,⟨(R u90 Z1435 90),(R Z6599 u122 122),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7645 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3637⟩,⟨⟨(R u15 Z762 15),Z5309,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6904,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2727 113),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z5446,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1736 u36 36),Z6909,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2739 113)⟩,⟨⟨Z184,Z4694,Z184,Z184⟩,⟨Z990,(R Z5792 u102 102),Z990,Z990⟩,⟨Z2032,(R Z7079 u116 116),Z2032,Z2032⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z411 1),Z4883,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1265 90),Z6071,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2249 44),Z7305,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3324⟩,⟨⟨(R Z617 u108 108),Z5091,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1445,(R Z6663 u116 116),Z1445,Z1445⟩,⟨(R u44 Z2471 44),Z7658,(R u44 Z2471 44),(R u44 Z2471 44)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4054,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5480 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1848 100),(R Z6939 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z239 65),Z4760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1064,Z5817,Z1064,Z1064⟩,⟨Z2112,Z7180,Z2112,Z2112⟩,Z3201⟩,⟨⟨(R Z482 u26 26),Z4920,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1335 90),Z6190,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2343,(R Z7385 u116 116),Z2343,Z2343⟩,Z3432⟩,⟨⟨Z688,Z5166,Z688,Z688⟩,⟨Z1503,Z6729,Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R Z7696 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4322,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,Z5604,Z938,Z938⟩,⟨(R Z1918 u102 102),Z6984,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u49 Z2932 49)⟩,⟨⟨(R u15 Z305 15),(R Z4804 u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5839,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R u44 Z2140 44),(R Z7224 u116 116),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u90 Z504 90),Z4960,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1389,(R Z6323 u104 104),Z1389,Z1389⟩,⟨Z2363,(R Z7437 u104 104),Z2363,Z2363⟩,Z3500⟩,⟨⟨Z714,Z5243,Z714,Z714⟩,⟨Z1542,Z6789,Z1542,Z1542⟩,⟨(R u49 Z2546 49),Z7764,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4534,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z973,Z5725,Z973,Z973⟩,⟨Z1940,(R Z7034 u116 116),Z1940,Z1940⟩,(R u127 Z3062 127)⟩,⟨⟨(R u24 Z359 24),Z4851,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1190 24),Z5959,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2171,(R Z7254 u116 116),Z2171,Z2171⟩,(R u63 Z3271 63)⟩,⟨⟨(R u44 Z575 44),Z5031,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u90 Z1421 90),Z6539,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2395 u102 102),(R Z7575 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3591⟩,⟨⟨(R u79 Z745 79),(R Z5284 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),(R Z6838 u122 122),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2636 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z5456,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R Z6916 u122 122),Z1765,Z1765⟩,Z2753⟩,⟨⟨Z188,Z4738,Z188,Z188⟩,⟨Z1010,(R Z5797 u102 102),Z1010,Z1010⟩,⟨(R (R Z2051 u36 36) u56 56),Z7107,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z434 65),Z4890,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z6095,Z1274,Z1274⟩,⟨(R u44 Z2258 44),Z7332,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3328⟩,⟨⟨(R u79 Z645 79),Z5098,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,Z6695,Z1470,Z1470⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7670 u104 104) u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5487,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z6945 u122 122),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,(R u127 Z2852 127)⟩,⟨⟨(R u22 Z263 22),Z4767,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1072 u86 86),Z5822,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2121,(R Z7187 u122 122),Z2121,Z2121⟩,Z3217⟩,⟨⟨Z486,Z4926,Z486,Z486⟩,⟨(R (R u90 Z1339 90) u122 122),Z6211,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2348,(R Z7420 u116 116),Z2348,Z2348⟩,Z3452⟩,⟨⟨Z692,Z5179,Z692,Z692⟩,⟨Z1510,Z6753,Z1510,Z1510⟩,⟨(R u113 Z2530 113),(R Z7709 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4338,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z948,(R Z5654 u102 102),Z948,Z948⟩,⟨Z1926,(R Z6989 u116 116),Z1926,Z1926⟩,(R Z2961 u122 122)⟩,⟨⟨(R u79 Z328 79),Z4809,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1130 24),Z5853,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2145,(R Z7237 u122 122),Z2145,Z2145⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z519 15),Z4980,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,Z6443,Z1394,Z1394⟩,⟨Z2368,(R Z7443 u122 122),Z2368,Z2368⟩,Z3528⟩,⟨⟨Z718,Z5254,Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6807,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z7816 u116 116) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3763⟩⟩,⟨⟨⟨Z158,Z4550,Z158,Z158⟩,⟨(R u24 Z977 24),Z5731,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1977,Z7043,Z1977,Z1977⟩,(R u44 Z3085 44)⟩,⟨⟨(R u24 Z372 24),Z4855,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1199 24),Z6007,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7269 u116 116),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u44 Z584 44),Z5043,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1425,Z6563,Z1425,Z1425⟩,⟨(R Z2400 u102 102),(R Z7636 u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3614⟩,⟨⟨(R u79 Z751 79),Z5293,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6886,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2670 u36 36) u56 56),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z791 79),Z5460,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1789 u36 36),(R Z6929 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z221 65),Z4744,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5802 u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z7125 u116 116),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z446 65),Z4900,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1317 90),Z6135,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z7343,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,Z3357⟩,⟨⟨(R u79 Z656 79),Z5140,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,(R (R Z6706 u116 116) u122 122),Z1482,Z1482⟩,⟨(R u49 Z2511 49),(R Z7682 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z888 u26 26),Z5497,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1892,Z6972,Z1892,Z1892⟩,(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩,⟨⟨Z284,(R Z4775 u102 102),Z284,Z284⟩,⟨(R u24 (R u22 Z1079 22) 24),Z5827,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2131,Z7192,Z2131,Z2131⟩,(R Z3225 u122 122)⟩,⟨⟨(R u90 Z495 90),Z4933,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1364,Z6226,Z1364,Z1364⟩,⟨Z2352,Z7426,Z2352,Z2352⟩,Z3460⟩,⟨⟨Z702,Z5210,Z702,Z702⟩,⟨(R u22 Z1520 22),Z6764,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2537 113),(R Z7716 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4355,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,(R Z5678 u102 102),Z960,Z960⟩,⟨Z1930,(R Z6994 u104 104),Z1930,Z1930⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z340 79),(R Z4829 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1168,Z5864,Z1168,Z1168⟩,⟨(R u44 Z2150 44),(R Z7241 u104 104),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z545 79),Z5004,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1402,(R Z6483 u116 116),Z1402,Z1402⟩,⟨Z2378,(R Z7472 u104 104),Z2378,Z2378⟩,Z3560⟩,⟨⟨Z723,Z5263,Z723,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6827,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R (R Z7850 u116 116) u122 122),Z2594,Z2594⟩,Z3774⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4630,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z982 24),Z5743,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2001,(R Z7050 u116 116),Z2001,Z2001⟩,(R u44 Z3091 44)⟩,⟨⟨(R Z400 u88 88),(R Z4870 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1248,(R Z6027 u122 122),Z1248,Z1248⟩,⟨(R Z2236 u108 108),(R Z7276 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3297 127)⟩,⟨⟨Z599,Z5056,Z599,Z599⟩,⟨(R u90 Z1432 90),Z6587,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7642 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3632⟩,⟨⟨(R u15 Z759 15),Z5299,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6899,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2700,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,(R Z5474 u102 102),Z810,Z810⟩,⟨(R u100 Z1799 100),Z6935,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 (R u120 Z2834 120) 127)⟩,⟨⟨(R u65 Z232 65),Z4750,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1031 22),(R Z5809 u102 102),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2107,Z7173,Z2107,Z2107⟩,Z3194⟩,⟨⟨Z455,Z4910,Z455,Z455⟩,⟨(R u90 Z1325 90),(R Z6159 u116 116),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2326,(R Z7352 u122 122),Z2326,Z2326⟩,Z3397⟩,⟨⟨(R u79 Z660 79),(R Z5160 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1497,Z6714,Z1497,Z1497⟩,⟨(R u49 Z2516 49),Z7689,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4210,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z5505,Z917,Z917⟩,⟨Z1911,(R Z6979 u116 116),Z1911,Z1911⟩,(R u49 Z2920 49)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4782,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z5833,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2136,Z7198,Z2136,Z2136⟩,(R u63 Z3235 63)⟩,⟨⟨(R u90 Z499 90),Z4955,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1375,(R Z6283 u116 116),Z1375,Z1375⟩,⟨Z2359,Z7432,Z2359,Z2359⟩,Z3493⟩,⟨⟨Z709,Z5218,Z709,Z709⟩,⟨(R u90 Z1532 90),Z6781,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2542 49),Z7728,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4366,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z967,(R Z5717 u102 102),Z967,Z967⟩,⟨Z1936,(R Z7018 u104 104),Z1936,Z1936⟩,(R u127 Z3051 127)⟩,⟨⟨(R u79 Z346 79),Z4841,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5879,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2155,Z7249,Z2155,Z2155⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),Z5011,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,Z6495,Z1412,Z1412⟩,⟨Z2386,(R Z7486 u116 116),Z2386,Z2386⟩,Z3582⟩,⟨⟨(R u15 Z741 15),(R Z5277 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u24 Z1617 24),Z6833,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u113 Z2632 113),Z3797⟩⟩,⟨⟨⟨Z179,Z4646,Z179,Z179⟩,⟨Z986,Z5752,Z986,Z986⟩,⟨(R Z2025 u104 104),Z7070,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4878,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),Z6051,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2243 44),(R Z7290 u116 116),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3317⟩,⟨⟨(R Z613 u108 108),Z5069,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1437,(R Z6619 u116 116),Z1437,Z1437⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7646,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3639⟩,⟨⟨(R u15 Z763 15),Z5312,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1712,Z6905,Z1712,Z1712⟩,(R u113 Z2731 113),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20613 ok20613)
