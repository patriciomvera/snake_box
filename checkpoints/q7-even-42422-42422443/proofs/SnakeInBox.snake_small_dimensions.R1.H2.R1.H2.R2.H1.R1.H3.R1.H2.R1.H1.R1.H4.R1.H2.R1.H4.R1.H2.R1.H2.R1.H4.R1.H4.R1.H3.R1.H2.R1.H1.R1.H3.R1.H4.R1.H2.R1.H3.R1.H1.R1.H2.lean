import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s24663 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 9150539916047970631720) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 111057050353700) (lf 131405666967751) (lf 131405666967751)) (node (lf 70926084186217) (lf 8560280119092047478796) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624254603) (lf 927847087293972544) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688721) (lf 9298276001523035996206) (lf 62125695688721) (lf 62125695688721)) (node (lf 1745107) (lf 990900782491205702) (lf 1745107) (lf 1745107)) (node (lf 66528440393785) (lf 91262686642212) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295408773) (lf 105557948629008) (lf 14295408773) (lf 14295408773)) (node (lf 16711622825) (lf 9298276011418640646208) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 6272559592575707807752) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 9002920928561263624234) (lf 2056415) (lf 2056415))) (node (node (lf 6936696433977169445004) (lf 864776896805077020) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 74774039224328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911047) (lf 9002947931467330224136) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 936857581392625734) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 7600878309163263246382) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434569) (lf 1004400584578973734) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663492304) (lf 6789167512429386874900) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 3154255887) (lf 837755296490422288) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 1135007169977581622) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 1044957722653294666) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712016057) (lf 936849882931986468) (lf 16712016057) (lf 16712016057))) (node (node (lf 1237141) (lf 1135020364117164048) (lf 1237141) (lf 1237141)) (node (lf 103916399583387) (lf 1135039055815114824) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 891787497707962376) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 1044949469739221040) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 1134992876326617116) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 891817738975625228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 7674512144379207122956) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 9002956974950468698186) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 100066497314832) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 864786790799114286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712334) (lf 105014769844266) (lf 1712334) (lf 1712334)) (node (lf 112434676557187077582389332) (lf 828743702544842772) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429028706310520840) (lf 963862685005709328) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339772796967) (lf 1116994970222919738) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 115455969452114) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 990902974870536228) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 6715371533333206204444) (lf 6107144219) (lf 6107144219)) (node (lf 12953559227) (lf 9298276037806919712880) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 765686710691774472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 7748569360841078079544) (lf 3326211) (lf 3326211))) (node (node (lf 1319069) (lf 8855256902879259574312) (lf 1319069) (lf 1319069)) (node (lf 1477237857751474184) (lf 860278798225293332) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 7315742795) (lf 8560036924712169029644) (lf 7315742795) (lf 7315742795)) (node (lf 3440975) (lf 1098992666073202768) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40134926016521) (lf 819750800632234030) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026184060971) (lf 927837187193028654) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605361361107) (lf 134148203995184) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 8560199058696801173524) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 837769590141796368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 927847082797678656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 134153237332076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606779068) (lf 134148204101668) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569877) (lf 783712103512260636) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 860280996443275272) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 7674692286165279014920) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 7748569363040101335100) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 9150449844055423057960) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436432397) (lf 990873288258060308) (lf 5436432397) (lf 5436432397)) (node (lf 7584210991) (lf 8117459182130410602508) (lf 7584210991) (lf 7584210991)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 8855419032465845207080) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 120959097602084) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129454063665) (lf 9003056020057410568204) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624369291) (lf 116553870278691) (lf 13624369291) (lf 13624369291)) (node (lf 62126769446929) (lf 864791188845625398) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916693) (lf 1044943972181205062) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515496) (lf 990883183660941348) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691175955) (lf 105559559241744) (lf 3691175955) (lf 3691175955)) (node (lf 16711688377) (lf 116554675683400) (lf 16711688377) (lf 16711688377)) (node (lf 8389369885) (lf 6936642379230459625480) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 1044936275599491120) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615890572) (lf 85768350007324) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 1099000913752653832) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 9002956938666584981512) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 8560280150977884684358) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 819750796135940142) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434513) (lf 1004411579695415334) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332435) (lf 891794094777827348) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222795) (lf 954848888546885648) (lf 11745222795) (lf 11745222795)) (node (lf 16443220147) (lf 9298113876334496874550) (lf 16443220147) (lf 16443220147)) (node (lf 14430134471) (lf 1098989367538212938) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 1098979471933243428) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416458901) (lf 1135023662652096528) (lf 12416458901) (lf 12416458901)) (node (lf 7010609527555859234970) (lf 9298140914424935563348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 1044909887320260616) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 115455969345584) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 6862972514117985091624) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 1004413776973873164) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 9002677717688710758412) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522881) (lf 1044946171472969802) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79187223900077411688054791) (lf 10939531280) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12550758539) (lf 8043645202929371578414) (lf 12550758539) (lf 12550758539)) (node (lf 1966289) (lf 105015977410608) (lf 1966289) (lf 1966289)) (node (lf 13724936101522781798484) (lf 8117414150532183326740) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 1134999473395925008) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 9298113878533520130106) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 1044956072647655516) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 945870276460675108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 8043537106642709839900) (lf 12550643867) (lf 12550643867)) (node (lf 16980091067) (lf 105015977697340) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 945830694041813000) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 8117513249515194957880) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 837761894499958824) (lf 319523) (lf 319523)) (node (lf 7181393995) (lf 1004403881905946644) (lf 7181393995) (lf 7181393995)) (node (lf 7181262891) (lf 909804095509233676) (lf 7181262891) (lf 7181262891)) (node (lf 3227987) (lf 1044950569519480914) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740205152083120300038) (lf 95668451147822) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 96218744414351) (lf 8855392014166615818286) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380739747986) (lf 945860937054306354) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7986896951) (lf 8117504222524730900500) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243039678521843730) (lf 954863182198259728) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 66524279136297) (lf 954868680561950784) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 6124949611188743929864) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 1044926379994775590) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 7084369465202851627036) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 891787499385962504) (lf 1564859) (lf 1564859)) (node (lf 1908965) (lf 7748524298456525225992) (lf 1908965) (lf 1908965)) (node (lf 3195173) (lf 8117513251714218213436) (lf 3195173) (lf 3195173))) (node (node (lf 100617059377319) (lf 963862685005971496) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628113) (lf 81371108728852) (lf 7315628113) (lf 7315628113)) (node (lf 16175194343) (lf 7748542315054057996300) (lf 16175194343) (lf 16175194343)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3228021) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 1116985074618466344) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 127550328922148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 891794094777729044) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1946296333) (lf 1080977171206242382) (lf 1946296333) (lf 1946296333)) (node (lf 11289920813158002606098) (lf 864791190456238134) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832803989) (lf 1098987168514957382) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710125199416) (lf 103358119936036) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1237127) (lf 113254932742160) (lf 1237127) (lf 1237127)) (node (lf 32439015923739) (lf 117654187327560) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053717661) (lf 8117233999950018412552) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 1098987168514752560) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 8043735265026314502172) (lf 188431) (lf 188431)) (node (lf 1736836) (lf 105012755988492) (lf 1736836) (lf 1736836)) (node (lf 66528037642313) (lf 1044909887589253128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 1098987168515063878) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (node (lf 101166412513416) (lf 7084387489496965791790) (lf 101166412513416) (lf 101166412513416)) (node (lf 7584096337) (lf 1004423674323501094) (lf 7584096337) (lf 7584096337)) (node (lf 16443662547) (lf 1098959680723877908) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 1134992876326060048) (lf 13892968591) (lf 13892968591)) (node (lf 16443187349) (lf 7896071256936496496698) (lf 16443187349) (lf 16443187349)) (node (lf 9076798001593970114710) (lf 114356457824336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 1044938474622779428) (lf 16980599003) (lf 16980599003))) (node (node (lf 1515669) (lf 1135026961187029008) (lf 1515669) (lf 1515669)) (node (lf 9224227823600260169882) (lf 9150666041026793046100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 6789149491433807593480) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952513) (lf 7674692309255023198258) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 783718700582027304) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 126458200121478) (lf 1004423672578670604) (lf 126458200121478) (lf 126458200121478)) (node (lf 9150666052579048063144) (lf 909804095509135372) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260743) (lf 8560235120479169036368) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355786375) (lf 783715955829489692) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 9298023799943902789678) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033483997203) (lf 122609103093808) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662549) (lf 7674737328758622568468) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570453523) (lf 95662343831568) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 954868679756546112) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 122610311331932) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 1098992666072973348) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 9297915703657241051164) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 666607515869544456) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 7453313342881852227592) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 990893080339775544) (lf 3490065) (lf 3490065))) (node (node (lf 1400995) (lf 9297996775047603634216) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 909808493555867668) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 76973062094860) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 1098999263142969436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92368171745412) (lf 864791194952532022) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 9298122879135705120814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1004411581171810364) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 8117513229723985657876) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1135007169977434128) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 963875879816708160) (lf 1515703) (lf 1515703)) (node (lf 8389369947) (lf 6936606350433440595976) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 8560136018197622521894) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230797) (lf 837755297430192156) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222010417) (lf 945830694914506760) (lf 35738222010417) (lf 35738222010417)) (node (lf 7986815079) (lf 7748542312855034740744) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 990895279363031100) (lf 3326245) (lf 3326245))) (node (node (lf 127005875314855) (lf 1116985074618269736) (lf 127005875314855) (lf 127005875314855)) (node (lf 1495245659191197708) (lf 105014500835364) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16040943791) (lf 8117504218126684389388) (lf 16040943791) (lf 16040943791)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 9298275998224501112872) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223439) (lf 134148203995172) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541480) (lf 81371108507668) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 85771370446980) (lf 1117024659922944112) (lf 85771370446980) (lf 85771370446980)) (node (lf 16308953267) (lf 954863182198407222) (lf 16308953267) (lf 16308953267)) (node (lf 16443482325) (lf 945866978798223434) (lf 16443482325) (lf 16443482325)) (node (lf 17249018101) (lf 7248150564) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159239) (lf 131948912115728) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 131948912312392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703452) (lf 747672307484622856) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067521) (lf 111057922768944) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 963856088607408156) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 860280996711710732) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 6789068428839538032652) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506491) (lf 9002947967751213940810) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 837765194645454894) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750363153) (lf 105014769352746) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 7674674278363839266836) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361882121) (lf 864783491727163408) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152768077972) (lf 9150449853951027707962) (lf 134152768077972) (lf 134152768077972)) (node (lf 2040021) (lf 1004423677276291154) (lf 2040021) (lf 2040021)) (node (lf 16846250203) (lf 1044943972181000228) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302433935496) (lf 1117024657037197328) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570860061) (lf 1135026961187078234) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 8560036922513145774088) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 7674692312553558081592) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 7084369471799921393704) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 76973062479884) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449384) (lf 1044912086343516172) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3539273) (lf 990906274479308880) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355901063) (lf 927833893154439208) (lf 13355901063) (lf 13355901063)) (node (lf 1392780) (lf 1080959575597318190) (lf 1392780) (lf 1392780)) (node (lf 102158438002440724053245970) (lf 127556167467056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114389) (lf 9002902902068126203924) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013723795) (lf 95663954444304) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1080969471201968192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 127558314983528) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 120953527566372) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15944730714125) (lf 783712101901647900) (lf 15944730714125) (lf 15944730714125)) (node (lf 2072765) (lf 105012487553032) (lf 2072765) (lf 2072765)) (node (lf 1876069) (lf 8560117987306438590472) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 7674737350748855124028) (lf 3293461) (lf 3293461))) (node (node (lf 10773348921001831055364) (lf 7896071247040891846696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128657491845258) (lf 936853735786283028) (lf 128657491845258) (lf 128657491845258)) (node (lf 8389533805) (lf 7674692288364302270476) (lf 8389533805) (lf 8389533805)) (lf 3359067))) (node (node (node (lf 5033517067) (lf 1080966176089964602) (lf 5033517067) (lf 5033517067)) (node (lf 26941189333009) (lf 1116988373153349678) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672045589) (lf 1004413780866187334) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 9003001981259928535060) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 102261024309264) (lf 10537312389) (lf 10537312389)) (node (lf 12953526441) (lf 1116998268757999680) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 8117197971152999383048) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105567) (lf 990883184735125542) (lf 2105567) (lf 2105567))) (node (node (lf 121508719763613) (lf 7600923335263932383260) (lf 121508719763613) (lf 121508719763613)) (node (lf 96718788228421268288176160) (lf 1004423672310235144) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040927463) (lf 7748569334452799012872) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 8560199086184591867974) (lf 3162411) (lf 3162411))) (node (node (lf 8486322024707362447522) (lf 7896161319033439420456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 108864469516324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 8117513225325939146764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 9298113868637915480104) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 114355585286180) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722695761) (lf 990868891083964428) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 963875884313002048) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 7084387493895012302902) (lf 35737416572945) (lf 35737416572945)) (node (lf 16443416787) (lf 990900776048754758) (lf 16443416787) (lf 16443416787)) (node (lf 66528440295481) (lf 828753594659684388) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1745045) (lf 927847081589604368) (lf 1745045) (lf 1745045)) (node (lf 2039993) (lf 113256140750920) (lf 2039993) (lf 2039993)) (node (lf 8389369941) (lf 666607514862911496) (lf 8389369941) (lf 8389369941)) (node (lf 2056383) (lf 990885383758381098) (lf 2056383) (lf 2056383))) (node (node (lf 8117288054694580748428) (lf 8855301932278463594524) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 1098953083654234120) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 8117513223126915891208) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 9002947965552190685254) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 7822239238048180518958) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523123217) (lf 1004403883113906214) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679251) (lf 765693307761541140) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 864776894657298448) (lf 5301739535) (lf 5301739535)) (node (lf 12685090995) (lf 954863183003811894) (lf 12685090995) (lf 12685090995)) (node (lf 47834326425623) (lf 111063493083210) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 990893079265738788) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237129) (lf 116554675683344) (lf 1237129) (lf 1237129)) (node (lf 138001394393259) (lf 1135043453861691464) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 909801896485879816) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 114356457701424) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 9150666010240467468316) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 891789698409218060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 8117234002149041668108) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 8560280153176907939914) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764852231) (lf 102265520603152) (lf 4764852231) (lf 4764852231)) (node (lf 12550791339) (lf 7600923345159537033262) (lf 12550791339) (lf 12550791339)) (node (lf 16107839694) (lf 1098983323848310826) (lf 16107839694) (lf 16107839694)) (node (lf 13724936103172250681444) (lf 7305757411287486660628) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82209907429036952849072140) (lf 92365419511824) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796951) (lf 1135009369000837178) (lf 31339772796951) (lf 31339772796951)) (node (lf 50033349713947) (lf 1098993770618060882) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 1044946171204288548) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107389979) (lf 6862945485923151052828) (lf 6107389979) (lf 6107389979)) (node (lf 106115557187741) (lf 105014769737770) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892581) (lf 828737101985349640) (lf 1892581) (lf 1892581)) (node (lf 3457287) (lf 8117504242315940200504) (lf 3457287) (lf 3457287))) (node (node (lf 12953329821) (lf 9150404808059149271080) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1004393986301149204) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 7305676342096147333132) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 8560280157574954451026) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740061023700435124228) (lf 837765199141748782) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91277957943850287122169870) (lf 9150512897748741242926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410819158163) (lf 891817741525762098) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147495) (lf 909808495837659156) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 864791188308672528) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9150512907644345892928) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 134148204101727) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 828753594659766310) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85835946946058649289785356) (lf 8855220867485170778140) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 105012487651336) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 8117414143935113560072) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 8117504244514963456060) (lf 3359007) (lf 3359007))) (node (node (lf 56628003266567) (lf 9298023796645367906344) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315628107) (lf 1004423673115541524) (lf 7315628107) (lf 7315628107)) (node (lf 7449927727) (lf 8560181039900245147660) (lf 7449927727) (lf 7449927727)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 9150566937645734903848) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297862) (lf 120952655151140) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184976) (lf 1098955282677858316) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624500363) (lf 10939531336) (lf 13624500363) (lf 13624500363)) (node (lf 11216124826914795094032) (lf 7600923349557583544374) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704470319253) (lf 108864469827654) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515448) (lf 1044926379994693668) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838659591) (lf 1080969471201902608) (lf 5838659591) (lf 5838659591)) (node (lf 16711622825) (lf 1080980466318344264) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715726983196) (lf 7305577260705321746440) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1958111) (lf 936852081955274800) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 1080949679992668188) (lf 270351) (lf 270351)) (node (lf 680003) (lf 860268902083624972) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 8560280116893024223240) (lf 1908841) (lf 1908841)) (node (lf 3162419) (lf 9003002008747719229510) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 8855256906177794457646) (lf 101716168335497) (lf 101716168335497)) (node (lf 6510223433) (lf 945860936248999974) (lf 6510223433) (lf 6510223433)) (node (lf 7718199347) (lf 909808493555744788) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 85768349646864) (lf 13892706443) (lf 13892706443)) (node (lf 16443138197) (lf 864793387868880954) (lf 16443138197) (lf 16443138197)) (node (lf 16577650899) (lf 945870277333106768) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 909830483788398628) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319061) (lf 117654187327504) (lf 1319061) (lf 1319061)) (node (lf 9224227824150620029098) (lf 1080980466318442580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 74774038741000) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 127550597431344) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826967) (lf 7084333443002902364200) (lf 1826967) (lf 1826967)) (node (lf 126458200178887) (lf 936825694683004940) (lf 126458200178887) (lf 126458200178887)) (node (lf 136904835899561) (lf 747674506507878412) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 9003056054142271029322) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 131952334995472) (lf 9597689991) (lf 9597689991)) (node (lf 15772115115) (lf 864786792409727022) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 108864469516336) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566740) (lf 8560136008302017871892) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422724115) (lf 819750793317302288) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 9150666026733141884986) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 1044956066809110620) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 990906273405468708) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 756690505747988508) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 115461539487826) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 990866690986606600) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 945857084065988664) (lf 3293453) (lf 3293453))) (node (node (lf 352291) (lf 837761896110571560) (lf 352291) (lf 352291)) (node (lf 6107521035) (lf 891817739512496148) (lf 6107521035) (lf 6107521035)) (node (lf 16040943819) (lf 936825693676109836) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 1098993765584830546) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9740205152083120300036) (lf 95663954616366) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384971431) (lf 9150539919346505515054) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771796639890) (lf 1004423675128807474) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986798679) (lf 8560226080294565445652) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243039678052057092) (lf 981884780365135888) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023593) (lf 8855392024062220468288) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 6272523563778688778248) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 7674674288259443916838) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 819740898920677404) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 1004411577682149384) (lf 1564855) (lf 1564855)) (node (lf 2007269) (lf 891787500258377736) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 8560235109484052758588) (lf 3227941) (lf 3227941))) (node (node (lf 96218610196615) (lf 981877083783888936) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241787917) (lf 81371108990996) (lf 6241787917) (lf 6241787917)) (node (lf 16175194319) (lf 8560199054298754662412) (lf 16175194319) (lf 16175194319)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 1134999473396383784) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 12818677796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279994892218925104) (lf 909808493555646484) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9887580933094851559428) (lf 116559172075604) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 8855301946572114755638) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2007253) (lf 1099000917913403462) (lf 2007253) (lf 2007253)) (node (lf 16712130805) (lf 114354578391076) (lf 16712130805) (lf 16712130805))) (node (node (lf 1499287) (lf 116553870278672) (lf 1499287) (lf 1499287)) (node (lf 67623924949035) (lf 1080981565829988424) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297944788) (lf 8559955857719852957704) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067577) (lf 936859778536783920) (lf 8658067577) (lf 8658067577))) (node (node (lf 86441664369572614215221262) (lf 954848889352650780) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1867908) (lf 76972189581324) (lf 1867908) (lf 1867908)) (node (lf 66528037642281) (lf 9003056017858387312648) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 7748569370736682729546) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237606) (lf 837765193034842158) (lf 127555698237606) (lf 127555698237606)) (node (lf 6510223377) (lf 1044940128051331110) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 801722104780570644) (lf 16443662515) (lf 16443662515))) (node (node (lf 927837190347636870) (lf 783718697226534928) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16443220117) (lf 8043645209526441345082) (lf 16443220117) (lf 16443220117)) (node (lf 16711868629) (lf 122609506025552) (lf 16711868629) (lf 16711868629)) (node (lf 16980598971) (lf 103361341259812) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319049) (lf 131948912312336) (lf 1319049) (lf 1319049)) (node (lf 1548349) (lf 9298276022413756923988) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 6936723444023752441864) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 7748569357542543196210) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 8855220874082240544808) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442438) (lf 1044940126306500620) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1080992019110461608) (lf 936825693676011532) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293511) (lf 945870278205522000) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 864783491727163427) (lf 11208351879) (lf 11208351879)) (node (lf 12684976269) (lf 954858784151896110) (lf 12684976269) (lf 12684976269)) (node (lf 63228026216531) (lf 115461539381296) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028053) (lf 8117459186528457113620) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10134659219) (lf 927837185984806928) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 963875879145504832) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 1098999263142862940) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 990907372917112868) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111115) (lf 6715398554930970476572) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 860268901815189512) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 7674674271766769500168) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 9003002001051137835064) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 864783492264230952) (lf 1466531) (lf 1466531)) (node (lf 128657491869899) (lf 909832138022010900) (lf 128657491869899) (lf 128657491869899)) (node (lf 15772246187) (lf 7674647252368028483596) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 1099005860212736104) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006739467) (lf 100066497658934) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 981880382721572910) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 1044938474623066172) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 945837292856688660) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220755) (lf 864793387331960848) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 9150548936441364922432) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 7453115184498247565320) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 8117504232420335550502) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730843) (lf 7822257242551085383708) (lf 121508719730843) (lf 121508719730843)) (node (lf 96716463925156082222497824) (lf 1004418174752014344) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047274567) (lf 8117477194329896861704) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 1044938474891575356) (lf 3162407) (lf 3162407))) (node (node (lf 127004935774343) (lf 1134999473396187176) (lf 127004935774343) (lf 127004935774343)) (node (lf 1495254456089575436) (lf 122606686879780) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 16040911055) (lf 8560226075896518934540) (lf 16040911055) (lf 16040911055)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 6863008546213539004462) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965263) (lf 134155384815652) (lf 7583965263) (lf 7583965263)) (node (lf 132507124957392) (lf 1098959680723779604) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1171471) (lf 756690501989793808) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 100062001168438) (lf 12550824083) (lf 12550824083)) (node (lf 14832803989) (lf 990902975072010314) (lf 14832803989) (lf 14832803989)) (node (lf 16712114409) (lf 134148203610148) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429905047) (lf 136347495497744) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 136347495694408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553297895580) (lf 74770012209160) (lf 138553297895580) (lf 138553297895580)) (node (lf 8658034801) (lf 1098989367538040880) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 981870487116922908) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 105012756086796) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 6936642381429482881036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 8117513259410799607882) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 127555698237576) (lf 8855274920576303972398) (lf 127555698237576) (lf 127555698237576)) (node (lf 62127843385361) (lf 1004411579963850794) (lf 62127843385361) (lf 62127843385361)) (node (lf 16309182643) (lf 7748461254658811691028) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398541) (lf 92363808899088) (lf 44533509398541) (lf 44533509398541)) (node (lf 134153036513428) (lf 9298023806540972556346) (lf 134153036513428) (lf 134153036513428)) (node (lf 16644751572) (lf 1044950575089516626) (lf 16644751572) (lf 16644751572)) (node (lf 16846250171) (lf 1098987168514752548) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 1135039055815114768) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 1117024657037197408) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 747672312182259720) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 8117459206319666413624) (lf 3260675) (lf 3260675))) (node (node (lf 4362346513) (lf 819747495990444072) (lf 4362346513) (lf 4362346513)) (node (lf 57729796874249) (lf 122604942622732) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 76973061996556) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 9003002014245277368400) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 92369916264488) (lf 13356032135) (lf 13356032135)) (node (lf 12617859212) (lf 1116988373153153070) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020455122562727954) (lf 12818677808) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549861) (lf 7674755343157132083220) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 1080959575597105168) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1116998268757803072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 1099005865245966440) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 1098999263142838308) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 18143888187405) (lf 7822203199355556839452) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091037) (lf 74773166325768) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 828737105475076104) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 8560181066288524214332) (lf 3326229) (lf 3326229))) (node (node (lf 10773348921001831055364) (lf 8043645199630836695080) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173398212746) (lf 936830092729516052) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429788193594314408036) (lf 7748479264659274694668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391835))) (node (node (node (lf 9597722763) (lf 105557948629027) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 1135002771931267118) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531287651155091538) (lf 1004417079401119814) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16577650871) (lf 1044916484659019796) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286293) (lf 1080966172666970128) (lf 1286293) (lf 1286293)) (node (lf 1581241) (lf 1135012667535917120) (lf 1581241) (lf 1581241)) (node (lf 53332555767837) (lf 8559919828922833928200) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105535) (lf 1044926380263669798) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 7822284264148849655836) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268019740704) (lf 1044940126038065160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577798375) (lf 8117504215927661133832) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 9002920943954426413126) (lf 3244331) (lf 3244331))) (node (node (lf 8486285992611741450374) (lf 8043735271623384268840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300615) (lf 108858027065380) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 8560235083095773691916) (lf 1974385) (lf 1974385)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 8855401018067335692328) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 115455096930340) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695729) (lf 9003001976861882023948) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624270987) (lf 105564055797824) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446953) (lf 837769591081353270) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916693) (lf 1004423676470984774) (lf 14295916693) (lf 14295916693)) (node (lf 70926621122665) (lf 846767993437601828) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537312389) (lf 954868679756480528) (lf 10537312389) (lf 10537312389)) (node (lf 12953526441) (lf 1080977167783411784) (lf 12953526441) (lf 12953526441)) (node (lf 6241820701) (lf 6567707497755597504520) (lf 6241820701) (lf 6241820701)) (node (lf 2023663) (lf 936846584397054000) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 9150449837458353291292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231119008) (lf 1098983321566609416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 8560235080896750436360) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 8117513257211776352326) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 7896026214343152943150) (lf 57728186064937) (lf 57728186064937)) (node (lf 62128917192783) (lf 1004406082137194534) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 828743699055116308) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 85766739034128) (lf 3154239495) (lf 3154239495)) (node (lf 16443187379) (lf 8855392018564662329398) (lf 16443187379) (lf 16443187379)) (node (lf 12618104422856248672278) (lf 111057922941002) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 1044936275599491108) (lf 2056315) (lf 2056315))) (node (node (lf 1515671) (lf 1080980466318344208) (lf 1515671) (lf 1515671)) (node (lf 102816351084699) (lf 963886874932985940) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 936823494652755976) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 1098992666072973360) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 9298239962830412316700) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 1004411577950584844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 8559955859918876213260) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440961) (lf 990902975944425546) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 105564055535632) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 7822284274044454305838) (lf 11745452171) (lf 11745452171)) (node (lf 16107839694) (lf 105015306240048) (lf 16107839694) (lf 16107839694)) (node (lf 13724936103172250681428) (lf 7453331363877431509012) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 82209907429036952849072136) (lf 1080956277062172688) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772698647) (lf 954865382027067450) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961242) (lf 1098993765584724050) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 111057922768932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 7084306414808068325404) (lf 10537361555) (lf 10537361555)) (node (lf 1548475) (lf 105015306608690) (lf 1548475) (lf 1548475)) (node (lf 1925349) (lf 846751500763267080) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 8560226100085774745656) (lf 3211529) (lf 3211529))) (node (node (lf 1581217) (lf 9297978760649094119464) (lf 1581217) (lf 1581217)) (node (lf 6107553867) (lf 860280997248581652) (lf 6107553867) (lf 6107553867)) (node (lf 7449960523) (lf 8560054939110678544396) (lf 7449960523) (lf 7449960523)) (node (lf 3490127) (lf 990907373990936658) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79791760605864921497911300) (lf 864786796906020910) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91277957943850287122137102) (lf 7896161322331974303790) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361377491) (lf 1004411580500721714) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 9002920916466635718676) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509587) (lf 100060390408208) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558569) (lf 9298086860234290741312) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817045) (lf 5460866824533992112136) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609204125884) (lf 936839987327270950) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127537679366701088780) (lf 9150368772665060474908) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 860285394489851912) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 8560136001704948105224) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 8560226102284798001212) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 927833887450136616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241738765) (lf 1044940126843371540) (lf 6241738765) (lf 6241738765)) (node (lf 7449731119) (lf 9002902897670079692812) (lf 7449731119) (lf 7449731119)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 9298140890235679752232) (lf 26940786663433) (lf 26940786663433)) (node (lf 8191291231262545068174) (lf 122610311200804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225344864161882050265136) (lf 81367081975828) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1155085) (lf 131952334995528) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333628944) (lf 7822284278442500816950) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1810645) (lf 108858899685446) (lf 1810645) (lf 1810645)) (node (lf 13872496543863466164280) (lf 91266713174052) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838921751) (lf 1116998268757737488) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 1117009263874179144) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 7453151213295266594824) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 103361341259824) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 1116978477548503068) (lf 221207) (lf 221207)) (node (lf 15369674885) (lf 666609717040283660) (lf 15369674885) (lf 15369674885)) (node (lf 66528037642343) (lf 990866692060708872) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 1044943972449714246) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 9150404811357684154414) (lf 128105521160359) (lf 128105521160359)) (node (lf 7583965257) (lf 1004418176765280294) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 936830091722620948) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 1080949679992307728) (lf 11745222791) (lf 11745222791)) (node (lf 12685090965) (lf 7600923351756606799930) (lf 12685090965) (lf 12685090965)) (node (lf 16577650887) (lf 990906273606893648) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 936852081955274788) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416360585) (lf 119853210615824) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029082) (lf 1117009263874277460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695248) (lf 1098953083654012936) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018097) (lf 1099005860212703280) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564815) (lf 783718698971414568) (lf 1564815) (lf 1564815)) (node (lf 117661570228358) (lf 945832893937762316) (lf 117661570228358) (lf 117661570228358)) (node (lf 136905372803241) (lf 76969035464716) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 1098989367538319434) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 136350381572112) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 8855301942174068244526) (lf 15771984011) (lf 15771984011)) (node (lf 50033618231379) (lf 122608834625584) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 846758101054357524) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570207763) (lf 837765192095219728) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9298239979323086733370) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 1044957723861254236) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 1044949469739221028) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 8855193845887406506012) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 860264503768612872) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 1044909887320358920) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 9002956965054864048184) (lf 3375377) (lf 3375377))) (node (node (lf 417827) (lf 8855274917277769089064) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 891794096455729172) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 990868890009862156) (lf 16040943787) (lf 16040943787)) (node (lf 3342675) (lf 1044956067077619804) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11342520455) (lf 1116988376039227438) (lf 11342520455) (lf 11342520455)) (node (lf 855780147877691534) (lf 9298113871936450363438) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970819895442) (lf 1098983324385181746) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7986667575) (lf 936830093601931284) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 100062001020944) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 9150539929242110165056) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 630578717843881992) (lf 6241869909) (lf 6241869909)) (node (lf 1007727) (lf 8560118003799113007142) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 7822239228152575868956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564847) (lf 909832137216704520) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 9002902895471056437256) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 945859283089244220) (lf 3260709) (lf 3260709))) (node (node (lf 127005338443943) (lf 92365419773992) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315529741) (lf 122605479493652) (lf 7315529741) (lf 7315529741)) (node (lf 16175194287) (lf 9002920912068589207564) (lf 16175194287) (lf 16175194287)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 9150666016837537234984) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 7248535588) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 936830091722522644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537246859) (lf 1080981569252753494) (lf 10537246859) (lf 10537246859)) (node (lf 12550856883) (lf 9150449851752004452406) (lf 12550856883) (lf 12550856883)) (node (lf 1745045) (lf 936859779543466058) (lf 1745045) (lf 1745045)) (node (lf 16712130793) (lf 120952453464100) (lf 16712130793) (lf 16712130793))) (node (node (lf 1761431) (lf 117653516124176) (lf 1761431) (lf 1761431)) (node (lf 94902964506261946789871642) (lf 119853210615880) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510666338460) (lf 666607518889443336) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067569) (lf 945866977925742640) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 9150539909450900865052) (lf 1319067) (lf 1319067)) (node (lf 15302557828) (lf 860278797688422412) (lf 15302557828) (lf 15302557828)) (node (lf 62129453998121) (lf 1098953083654602760) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391803) (lf 8117504252211544850506) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 127554691580040) (lf 7600896323561772761134) (lf 127554691580040) (lf 127554691580040)) (node (lf 7583965201) (lf 1098983323579875366) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 7305739396888977145876) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 819747494782369808) (lf 26939175854089) (lf 26939175854089)) (node (lf 103366442500244) (lf 864793389479493690) (lf 103366442500244) (lf 103366442500244)) (node (lf 1761493) (lf 1098992666073096272) (lf 1761493) (lf 1761493)) (node (lf 16846315739) (lf 936857579513495588) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515681) (lf 136347495694352) (lf 1515681) (lf 1515681)) (node (lf 35738222026781) (lf 981902372954128470) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450596896) (lf 7674593206973476683784) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3187075) (lf 9002947954557074407474) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 9150368779262130241576) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874311) (lf 1044912086343999500) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425576) (lf 945832893064970252) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342663) (lf 9002956978249003581520) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 864783498371137576) (lf 13355835527) (lf 13355835527)) (node (lf 12617859212) (lf 963865983540854830) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222141603906) (lf 120959097602096) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582645) (lf 8560181044298291658772) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 954858784151683088) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 981890277923422272) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 1099000919389798492) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 115455969345572) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 6862972507520915324956) (lf 14698373275) (lf 14698373275)) (node (lf 16980123837) (lf 666607518017028104) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 7748461248061741924360) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 9003056044246666379320) (lf 3178773) (lf 3178773))) (node (node (lf 1315073083908046852) (lf 7600923341861002149928) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 119860593516682) (lf 909808494965243924) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584194667) (lf 7748461250260765179916) (lf 7584194667) (lf 7584194667)) (lf 3473751))) (node (node (node (lf 2885787659) (lf 1080963977066709046) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 9150566940944269787182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 909835989198389318) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 8560280123490093989908) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 102259413696528) (lf 14295408787) (lf 14295408787)) (node (lf 12416639145) (lf 981890278326222912) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605853) (lf 7674476113383164837896) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 8560226090190170095654) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 8855274910680699322396) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241712) (lf 990896930509520904) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274535) (lf 8560199052099731406856) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 1098981670956924988) (lf 3227943) (lf 3227943))) (node (node (lf 100617059360903) (lf 7822347321140702724136) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 105014769303588) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 936825695555420172) (lf 16040911023) (lf 16040911023)) (lf 3228003)))) (node (node (node (node (lf 729663413244969092) (lf 3424633) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 31338833158153) (lf 7084369475098456277038) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465169) (lf 105014500917286) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541456) (lf 8117315071340380995604) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1140973579) (lf 783712100156669968) (lf 1140973579) (lf 1140973579)) (node (lf 16308986035) (lf 1080963973643829302) (lf 16308986035) (lf 16308986035)) (node (lf 16443416725) (lf 1004423676739420234) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 1044932977064558628) (lf 16712114361) (lf 16712114361))) (node (node (lf 10134659209) (lf 138546787188752) (lf 10134659209) (lf 10134659209)) (node (lf 103916399648939) (lf 138546787385416) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 828737101985251336) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 945870276460675120) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826977) (lf 9298140883638609985564) (lf 1826977) (lf 1826977)) (node (lf 47833655336967) (lf 860285394758287372) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807751456828358694338600) (lf 7305577262904345001996) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277117) (lf 8560235117180634153034) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1543577607) (lf 89620666875920) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 9150422825756193669166) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 909832139498405930) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8117396136133673811988) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 927833887449874448) (lf 44533509398537) (lf 44533509398537)) (node (lf 134153036562580) (lf 102261024423994) (lf 134153036562580) (lf 134153036562580)) (node (lf 1794139) (lf 1044950569250971730) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 936859778536783908) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378259) (lf 1135043453861691408) (lf 1946378259) (lf 1946378259)) (node (lf 1423205656265465884) (lf 1135039055815114848) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 942183) (lf 9002758780282980319240) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 9002902921859335503928) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 7822239234749645635624) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857751474246) (lf 1098955282677751820) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 7449976939) (lf 1098955282677268492) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 1044949470007853136) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 1116985077504344104) (lf 1122313) (lf 1122313)) (node (lf 1540236) (lf 1135002771931070510) (lf 1540236) (lf 1540236)) (node (lf 102158438020456222074355730) (lf 7248535600) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549845) (lf 7748542319452104507412) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 1116988373152940048) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1135012667535720512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 1099005860212703327) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975676) (lf 127550597431332) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 33537050976269) (lf 7895990175650529263644) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 860278797419986952) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 9002839845076273135624) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 7748542341442337062972) (lf 3391773) (lf 3391773))) (node (node (lf 1315106069256880132) (lf 864783493874843688) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241787979) (lf 1004417076045676564) (lf 6241787979) (lf 6241787979)) (node (lf 1957999) (lf 8560136003903971360780) (lf 1957999) (lf 1957999)) (lf 3490139))) (node (node (node (lf 10403029131) (lf 105564055601216) (lf 10403029131) (lf 10403029131)) (node (lf 35737416622097) (lf 9150666020136072118318) (lf 35737416622097) (lf 35737416622097)) (node (lf 1531274456545771540) (lf 945864779774967878) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2039929) (lf 9003056024455457079316) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 1116994970222805008) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 9150666030031676768320) (lf 16711688377) (lf 16711688377)) (node (lf 8389402717) (lf 9002641686692668473352) (lf 8389402717) (lf 8389402717)) (node (lf 2056439) (lf 936842186350526506) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730837) (lf 7896071240443822080028) (lf 121508719730837) (lf 121508719730837)) (node (lf 869299194305118368) (lf 1044909887320743944) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638257863) (lf 8560226073697495678984) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 7748569368537659473990) (lf 3309867) (lf 3309867))) (node (node (lf 8486322021408760414342) (lf 954855486422417448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967755) (lf 122608834625572) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 945832894810177548) (lf 62129856946281) (lf 62129856946281)) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 981877084186689576) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 122609640030244) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 1044912086612508684) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476885643) (lf 1116998271643877440) (lf 11476885643) (lf 11476885643)) (node (lf 62125695639569) (lf 7822257256844736544822) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832804051) (lf 1044943978019749958) (lf 14832804051) (lf 14832804051)) (node (lf 66528306077753) (lf 936839987327189028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295474325) (lf 963875879145439248) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184553) (lf 1117005965339246664) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718556701) (lf 6789068426640514777096) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 936849882931986480) (lf 2023647) (lf 2023647))) (node (node (lf 8117414155484147122316) (lf 9298023790048298139676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 1098953083654496264) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 945830695786921992) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 8560235114981610897478) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 8043600166933097791534) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412305) (lf 891817740720455718) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896979) (lf 846758097833033748) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301985295) (lf 927827290380009488) (lf 5301985295) (lf 5301985295)) (node (lf 12685041813) (lf 9150539923744552026166) (lf 12685041813) (lf 12685041813)) (node (lf 12618104422856248573974) (lf 122609103372362) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615707) (lf 101162317971492) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805747849) (lf 1117009263874179088) (lf 10805747849) (lf 10805747849)) (node (lf 138001260109995) (lf 981901273442500692) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 990866690986508296) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 990907372917112880) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 9298275991627431346204) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 909832137485139980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 666609717912698892) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506497) (lf 9003002010946742485066) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 113260637044752) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 7896071250339426730030) (lf 15772016811) (lf 15772016811)) (node (lf 16107839694) (lf 105015708942384) (lf 16107839694) (lf 16107839694)) (node (lf 13724918087124272316500) (lf 7674692292762348781588) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 82209907429036952849055752) (lf 1116985074618007568) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 9150539925943575281722) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 1099000918718709842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 1098989367538040868) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 756690504137375772) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 105015709261880) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 936823494652854280) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 9002947957855609290808) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 7084387486198430908456) (lf 303139) (lf 303139)) (node (lf 7181295691) (lf 105013292957716) (lf 7181295691) (lf 7181295691)) (node (lf 8255266891) (lf 846753699786522636) (lf 8255266891) (lf 8255266891)) (node (lf 3162451) (lf 9003002015344788996178) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740205152082650513412) (lf 95663954444323) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943849737030778894) (lf 954858784957300782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089990970954121427) (lf 909832140035276850) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8121147447) (lf 7748569341049868779540) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 927841584031383568) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 66524816023607) (lf 8043735284817523802176) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321755) (lf 630578717038575624) (lf 6510321755) (lf 6510321755)) (node (lf 1056887) (lf 990883183661023270) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 9297942725255005323292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 891817738707189768) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 846751503984590856) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 9002947960054632546364) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 954855485617012776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315480589) (lf 1044916484390510612) (lf 7315480589) (lf 7315480589)) (node (lf 16175194347) (lf 7674755338759085572108) (lf 16175194347) (lf 16175194347)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 1080956277062631464) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297806) (lf 127556167467044) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 846758097832935444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1946263563) (lf 113260637192270) (lf 1946263563) (lf 1946263563)) (node (lf 1466419) (lf 7896071254737473241142) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 122608834936902) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259417144) (lf 101158828245028) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237139) (lf 1135012667535654928) (lf 1237139) (lf 1237139)) (node (lf 33539064487979) (lf 1135023662652096584) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 7674512142180183867400) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445859000902036996286) (lf 936857579513495600) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 1134992876326420508) (lf 221199) (lf 221199)) (node (lf 1867988) (lf 1004384090159480844) (lf 1867988) (lf 1867988)) (node (lf 66527500755017) (lf 9003001974662858768392) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506487) (lf 9003056051943247773766) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 9297978763947629002798) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436416017) (lf 990896932522786854) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 1044916484390125588) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 1116978477548142608) (lf 13892706439) (lf 13892706439)) (node (lf 16443220153) (lf 7822284280641524072506) (lf 16443220153) (lf 16443220153)) (node (lf 14430036119) (lf 1004423677142073424) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 990895278289027108) (lf 16980599019) (lf 16980599019))) (node (node (lf 1220745) (lf 1117012562409111568) (lf 1220745) (lf 1220745)) (node (lf 9224227824150619963546) (lf 1135023662652194900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600452128) (lf 747672308155727880) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249018049) (lf 134148204101680) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826959) (lf 7822203205952626606120) (lf 1826959) (lf 1826959)) (node (lf 126457663250566) (lf 990868890211549196) (lf 126457663250566) (lf 126457663250566)) (node (lf 1117024664621465828) (lf 828739301008506892) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211591) (lf 8117513262709334491216) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 138549404860432) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 9150449847353957941294) (lf 102816082649227) (lf 102816082649227)) (node (lf 63227757764691) (lf 111063492804656) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549875) (lf 7453376399873705295892) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 864786790262095888) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730988573316399126) (lf 927847081589669952) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733373595) (lf 120953527591004) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 114356457701412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 9150341751067296202780) (lf 14698111123) (lf 14698111123)) (node (lf 1581245) (lf 630578720997998600) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 74774038839304) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 8560280143281303289912) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 9150422822457658785832) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 1004411578487455764) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 1044912086343614476) (lf 16846250187) (lf 16846250187)) (node (lf 3424597) (lf 9003056064037875679324) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11342520453) (lf 1135002774548742190) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260774) (lf 9150548926545760272430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089990970954113170) (lf 1004411580903374904) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130803) (lf 9002947938064399990804) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243039678521843716) (lf 1080963973643681808) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12416639145) (lf 9298113881832055013440) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294557) (lf 6789032397843495747592) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 7674692302657953431590) (lf 974959) (lf 974959))) (node (node (lf 103914386186381) (lf 7084387479601361141788) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 909801897895477256) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 7674755336560062316552) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 8560280145480326545468) (lf 3309861) (lf 3309861))) (node (node (lf 100616656707719) (lf 1080956277062434856) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315628045) (lf 1098983322371915796) (lf 7315628045) (lf 7315628045)) (node (lf 16040943823) (lf 7748569336651822268428) (lf 16040943823) (lf 16040943823)) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 9298239969427482083368) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465225) (lf 134153237332004) (lf 5436465225) (lf 5436465225)) (node (lf 141303419314385) (lf 1044916484390027284) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537246853) (lf 131952334995552) (lf 10537246853) (lf 10537246853)) (node (lf 12282388627) (lf 927841584031531062) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 1004417079669555274) (lf 16443416725) (lf 16443416725)) (node (lf 16712130745) (lf 127550328537124) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 6443040784) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 1135026961187029064) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553297944732) (lf 9002677715489687502856) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067553) (lf 1044946171204288560) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 9298113862040845713436) (lf 1319063) (lf 1319063)) (node (lf 15302557828) (lf 1004393985764278284) (lf 15302557828) (lf 15302557828)) (node (lf 66527500509225) (lf 666609713080860684) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473723) (lf 8560226109981379395658) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 1044936279962468488) (lf 7822257252446690033710) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192777) (lf 1099000915765919782) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315731) (lf 7453313349478921994260) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175837705) (lf 837761893560287248) (lf 26939175837705) (lf 26939175837705)) (node (lf 134153036562610) (lf 8855301948771138011194) (lf 134153036562610) (lf 134153036562610)) (node (lf 2040023) (lf 990907373118521426) (lf 2040023) (lf 2040023)) (node (lf 16846315707) (lf 990900775847247908) (lf 16846315707) (lf 16846315707))) (node (node (lf 1515657) (lf 138546787385360) (lf 1515657) (lf 1515657)) (node (lf 68723839311931) (lf 1080983764853325914) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 8117315064743311228936) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 7305757431078695960632) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 9297942731852075089960) (lf 4362346525) (lf 4362346525)) (node (lf 44535120453641) (lf 1044957718492545036) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465768) (lf 990868890009763852) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424585) (lf 8560280156475442823248) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208417415) (lf 864783491928686632) (lf 11208417415) (lf 11208417415)) (node (lf 1540266) (lf 95663954657326) (lf 1540266) (lf 1540266)) (node (lf 102157552558725185994768402) (lf 122610311200816) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 891794097328144404) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 981880382318559248) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 105559559307328) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 127550597431391) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224522429) (lf 1044956066809085988) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1286173) (lf 7084333436405832597532) (lf 1286173) (lf 1286173)) (node (lf 1548445) (lf 1004384089891045384) (lf 1548445) (lf 1548445)) (node (lf 1089999768121016482) (lf 8117396129536604045320) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3277077) (lf 1098979471933669432) (lf 3277077) (lf 3277077))) (node (node (lf 1315106069458231330) (lf 7822284270745919422504) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 128656686538890) (lf 1004413777510744084) (lf 128656686538890) (lf 128656686538890)) (node (lf 8389501035) (lf 9002839847275296391180) (lf 8389501035) (lf 8389501035)) (lf 3490135))) (node (node (node (lf 5033271307) (lf 102265520914490) (lf 5033271307) (lf 5033271307)) (node (lf 35737416622121) (lf 1080959575597514798) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158293) (lf 909835982755938374) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 990873289130475540) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312403) (lf 927843783054671888) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 1080969471202164800) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 7748263089678137262088) (lf 6510321749) (lf 6510321749)) (node (lf 2105583) (lf 8560280133385698639910) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638221) (lf 864776895194464284) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 990866691188293640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 9002920909869565952008) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 7674755370644922777670) (lf 3309863) (lf 3309863))) (node (node (lf 6715398561535624495238) (lf 9150512894450206359592) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 12818186276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 9002947933666353479692) (lf 16040714415) (lf 16040714415)) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 819750794525327406) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412361) (lf 860285396503117862) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011731804368) (lf 747678909252026388) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140973575) (lf 819740897712504848) (lf 1140973575) (lf 1140973575)) (node (lf 16308920467) (lf 1116992771199664182) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 1044946171204460618) (lf 1761367) (lf 1761367)) (node (lf 17249018089) (lf 909828284765110308) (lf 17249018089) (lf 17249018089))) (node (node (lf 12416376981) (lf 113256140750864) (lf 12416376981) (lf 12416376981)) (node (lf 138001394393267) (lf 1117024657037197384) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 846751500763168776) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 990906273405468720) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 1116978477548699676) (lf 1269911) (lf 1269911)) (node (lf 56630687883271) (lf 1004403881369075724) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751488355205353373736) (lf 7453151215494289850380) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3350935) (lf 945866979670638666) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 92369915805712) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 9297996778346138517550) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16107839694) (lf 990896932791222314) (lf 16107839694) (lf 16107839694)) (node (lf 68727597867093) (lf 8560117993903508357140) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907356971112272592904) (lf 954855485616750608) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 1080966172667084858) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 1044957723190165586) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 945866977925742628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 6420223628153316507676) (lf 3959660571) (lf 3959660571)) (node (lf 12953559227) (lf 1135043453861691488) (lf 12953559227) (lf 12953559227)) (node (lf 942187) (lf 8117333079141820743688) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 9002920936257845018680) (lf 3293443) (lf 3293443))) (node (node (lf 6510092321) (lf 819747497601056808) (lf 6510092321) (lf 6510092321)) (node (lf 12101532530700077023240) (lf 105013292859412) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8255283307) (lf 7674593209172499939340) (lf 8255283307) (lf 8255283307)) (node (lf 3359055) (lf 9003056057440805912656) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133315338247) (lf 1116985074618228776) (lf 40133315338247) (lf 40133315338247)) (node (lf 1433647) (lf 7822347324439237607470) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 134153237332016) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 8117477200926966628372) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161436819) (lf 1135002771930857488) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 7822347334334842257472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1099005867393450088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 1099005860212703268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237020685) (lf 8043564128240474112028) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 1004393985495842824) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 7305757404690416893960) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 9002920938456868274236) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 8855301938875533361192) (lf 1368103) (lf 1368103)) (node (lf 7315529803) (lf 945837291984273428) (lf 7315529803) (lf 7315529803)) (node (lf 7584211023) (lf 7674737324360576057356) (lf 7584211023) (lf 7584211023)) (lf 3244381))) (node (node (node (lf 11476770955) (lf 105557948653632) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446959) (lf 9298239972726016966702) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832804051) (lf 1004418178912763974) (lf 14832804051) (lf 14832804051)) (node (lf 66528440393833) (lf 1098959680724369428) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220741) (lf 1135009369000722448) (lf 1220741) (lf 1220741)) (node (lf 1515689) (lf 9298239982621621616704) (lf 1515689) (lf 1515689)) (node (lf 6510321693) (lf 666607514057605128) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 7674692304856976687146) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730829) (lf 8043645193033766928412) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151800) (lf 105012488142856) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 936823496532164616) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 8117504250012521594950) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707295297670) (lf 8855392010868080934952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300559) (lf 111063492804644) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946225) (lf 9002956940865608237068) (lf 62129856946225) (lf 62129856946225)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p24663 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef23cac82b0f291d9641987648e8320cc3a047d990661f623e8c8330fa11efe41987be8f2720cc3c948039006204a3cec8030f391f7e40c87de8f1320643c44787904a1e1a3b1c8230ec51cce41187328f8f208c3e346f1906e1bc23fbc83b0de11fce41a86f08fe320e4378476590621bc22a0c7f30a811d8e3f885408e871fdc2a041938eca064a3a0c763032501263a1804880171d04005473f8e7e002a39dc73b00151cde39b800a8e671ccc005431586c20c5218cc36106310c6e1b0831a898b148426244a58a461292253c523094d0fe629283f888b70e2c22d50b18a3e14c2296c51f0a5914be28f852ea13f06fc84f509586d24252838c1cf20e1419e1b49066a15f0bec82f50478b12411a82bc1bd20ad40a63929028a09318ec82441dd8ac60772810c3872041118629384608c430db431050ad806a0e4a7fcc5691ff13ff601b8ffc84df0db4137427586da09d2209c52b0825136629384d8881b14ac206440b8a56102a208c52b08210b6e1b582da85bf0dac16f42e186d60b82198c36906610cae1b4832a86530da419441fd839e07f20fcc1cf03f107fe0e781fe83ef073c0fb44b18a5212c216cc36b05b10b761b582dc86870da41a142a183a60a82128c1d104a10dfe1b3837e87030d9c1c0437d86ce0df2270c52709c1137629384dc89b7149c26d44df8a4e137a850c2f72141401e1b59006a15700d47fd449d806e12723ebc7ed0fad1e3640f878ca15317b430c50a78eb22052852c5870afe1a8a1d9c05b0b120eca356c1d30d661ab415050a3815a02a400e50a186d619cc08982dca13f147c3928530a13b0cd427d907aa13704fc0b3509983721fbc0b387618f561d8283dc1bf20f5425e0a186ab089a131284ac6b3065514d628f8534a12700c41ca50918a5212ea847c57f0b6942362f485e70aad422e1b5811305b142260dc84fb0a3e1c7429890878d1242163f3881d903e2072841c51f037213ec298507d8c7641f2840c147012a060283fc7290db941f606f846aa0f7147c392853120560de2196c369065941e60ca819f027141de0ce81ab027141d683590738382067c0c25071809e07f2233c5270a52119a837c5870b061c3a836c24306550a460e68290a0d7070409c50698502293a833c6b30659409e3949026a0cb15cc020859d00ce1ff63fe87478fc21d1a831c11305bd41862be83aea0bf0d9c0e28353070141760508264865f0da4197505b86d21acc197427386da09ca7f4c36703860df22fac26f0be317d42f885568483072c03a82409b13296c56d827d12351fd638a86cc8eff0334015847720021df63ab80ea8eb31f843ac475b8f3e1d6a3bdc77b08f211d46c4477b9b0611dc6c747758a96153435f474f8b123fa2334c43d037a1c8428f85e106ca028418687e30fd220cc40387630efe20c43a7880504c6099406180c50c1e184411e8575007e01d401085c30ab609043be877b0fc2206439f87f50eea002c2a081e7021219a40c986f102761a9419742638bc20d9414080a104c5416638c8376a0af147c390843d0a65015e04a805700a6007282ac561004a402a829c5630b86072c03a81dd047e1de43b350518f161d52827d03b0e4e1c3a826c52b0a520eca3c5c8230f15412e13d8285119d412606f846e859b0d8c166502986be40a2823c2d11fd1411604083d4a087052c0a383d4a08320cc3bf503f8a3e14cc0b2903d8fca1d76415875ca0771abc3568556a0733a4c77282071a8d07ee0e781faa06f02041eb4fe9839e3fa281ac5cf07ae0f4c00d86b50aad0e161b38384a067063c06150318bc209ec308502f81020f62230c6b508c21372816c51f037e40a4299902b8f4e1fae3f687eaa05306fc1bd50278bce1c3a812c52706d21af43875023806e0e4a0c4c6530dbd061e0c381950311076e2af81daa04315dc02383a4a03f1da43a2c8250e8940762f6861ca0370104033501982ae146280bc1c70ece076a80ac7290db5404e11081d8a023150c1d7500f8d8a11e4324500d88e203aa0eec1c700520772805c1c703b91ffe40c87fea0131b1c32450078cf6046c16e50058bf6110a093c00f07250476093811d0361400e23b80cd01d940062b281dc8f7703b43abc76d0dcb200c3ab46958bd61872310c5ed04e5186e34a869f0e1d09c630d86f70c4105d62e9808b07ad02d605a802500461eec706416d86da09c2069c52b0bee104a02bc16d02ea02540d880d300ad1b8e37186f30dc9015e0e78099003a05b40ba80569fff044c1788138881f14ac20747b38fc21eca3ddc01f1ff91eb641187ba8e6b1cd43d6477990461de23e5c11503611cf639e87ca8ff715cc1d147398e721fea3d7c7390f5d3ff624a8390893b15ac24e4ffb8ad20e4a24ec49d072909b61b6826c9ff312541ca4ff78ad236e23b9c8230ee53fd60638ff38fd23fc6403874e9fdf046408b801c9fdb0444087801c87070d9c1c14feb814209f40624fe980b607f21a1c34303860e0a7f3c7931066209a1bcc35f06f13f960a3814b07b107660e381d89fc71bec379814906593f8613f82891199106e20d8fdd1fbf2c6421989189fbb10ac2178417123d106e216843108362c0a7edc05300af015c0d84fd984fe0a2446e4397806a0e5a7ebcfd71fb200840128d969fb33f5c67f802919c93f5e01180270056339a7eac1bf06ed) (q (ReplayFast.packedGroup 6 0xc41c94c1d843230728d1c395234200dc09c51a18ad2424a8cfc3610d521d928cec1d1039e09ba8cdc73121e9466639685ad0c3118d631c8634a32f2a44544843911c5465635486cea3270a7c07086310571452e00e90a32295464601581d4a31f02440da8168a31b15ac856513182da09cc12381ed0aad1f5633286888fa3029c89847c38dea1c1430c43f7837a028c1fb85348dd3028c3ea87d10f861f8c1fc86e922fd462e0e2837ca313019c80f81d8a30f055435e84dca0bb1c5c82e50cfa19e0dea8c2c13f23071aa418c505b869a416a8c0c72522ff06f421c8534a2fb14040b450e18a1243823a1c7710e8545ee147863d05753cae7958d9104323b728bcc21d1d2d438619c90e09a87350c8bc8ea504323c228bcc22704423a3a6a1cd431ab2086c68e51778f3642c28bacfef003a0a5c16e51738372050427590cba19642c28b8c591143145be08d84b0a2db1994345499d89fa13fc273899ca2d713f427f84f7132d0e0e1a78382a2d30be437b8384a2cf05241a38180a2cb0da40a481b0a2ab052419750df8bee02c42085001821a45523d1c7950f45244657c8adb083e2b8a355c6ab21bd106620c843308562442131c1bb04c61c8c82087a106f516e60da8715012240022dbc5b70a8616e2819c1b50ea21d7c8195163812206d4219911922c33fcc0615137829244da080c0ad03ea09ca07ac0f50202007287fc1bd21fe03120f3c03f03cd45662fb915885c309b40d382e0933f13f4284899e87ef0fdc8afc7c30fd14176858905d0d991e4616687910fed457605180a114c5418e38b9062a2b7428c1395159816209ca8abc1490309118e23180e0a2ab19b41665109a2121f028a9c10d0cda40228a8c14f0361453e0d0840ea29b1d7c3cc47818f2a1e02870c13f0d5243840b4514b848a05b28a4c1a109bd44f60f4826f04da1c140d382de86830d0489e5147848642d605890b48473077c2c582388d6f0da435b514580620e42864c1bf2191450e0aa832c8fb71f6c3f2514186f205a43af87a6a0031764800513f8e52407289ed11704860e0c0ca8199222544ee37f90e2a2731f8c29a51378486416a888c13f222144d60a281470039444619c9110a26716540309064a26317941fb46b78d6e0cb431ac6350e1d070e0e18731070544be2ce912d8e721da2895c6250ec544a67f28412a22b052488a51278d760cba892c73322471d9c8055001814217848005121827e0cd40b4511f86761c641bc511d836a4464876c33921d9446e050827d0185446628087170a65445e12186f30dee0cbc0d090e2a0631fa44028ff10fc6410414380a10bc240c440f8215018919a61408668a22b090c889d0e30dfe0cba888c6a90635443e0df87250a691f2e29487caa21b1b3c40987a2a21703e4078801ca2131f4c25351078136063c3095105806a0e42872c18f21c9440e09f910182d21d743f2852ea1ff3fcc29a50fd834e04e21e2c6ab078a131a87dcfef05bd43e605383f8a1ef1af427050f5838a43ce1828384a1e3138426f845f0a3543be1cd866d021a129a876c13f0a0206e43f2875d012205a2875c43d05124322874c11305b9439e0198098a1cb0de486780c2a1c7090c0b650d78bb21c5428481410d4e0f1436790d7098d4386367882f8ec220ba86fc143098d437611e8258a0c7418c2995033a06605a286dc57f03f543662c483b0a1af1e7c41640fd838203f40c14613863608f40b6460d8c261ba430650d5837214ca866d0cd21a71e9c3f58534a1a31c8c1bc50cf8ea21e9a866c72506f1432e81e8168a1931c941bc90c7a05614ca862c169207a14ca861c5df21830e6c1fc50bfa05a01c285ec09b018942ee0a086a7089a131285cc7eb1011202e40580c4a16f17b40b650b58bee05b2859c5e504c9425e0468258a0db15a41c75065818a202c30850638d9e417640987e4a0b3415c7f980c4a097085474b503f8f4e1fac84f502d809601340d85027838a0e12807c0e302713fd621e8ff520ad40260c987f0a003030c307880b8ea6202a7f5c5eb0c3d3f5638b8501216120ee67f84771a5920e63cc87170a021fac85848378bda09ba3cdc79b0fdd19a61b4866880af00cc02b483586d6418a2fac36d0be920ce1dc9064906306e481f45318e3a14c2415c561201d20a62b29008904b0d7c81648238a42425a357c6af204d207e1b2905c90330db48364807850e412a3fdc35f20b11dfe0e3877e8fdb0e1c3fd47e1805640020edc1c703b50626393818883ab071c0ea437b86be0dea11fc1cb047d0f3e1c483ce8fbb06ec7f545338a3e14ca1d2c3870749079e0e481e683cb07240f2426586ca0992167c363059d0b2e1b182ca862f0d8418b426786ca099a0ebc1c703ad0a4e0e682928f570d7c7ea437786be0dda1bac35f06e90dce1af837288b30e2c22c43a1870e0e821d1c38707450e9e1c383a688ab0e2c22a445d8716117222bc38b08ad131e29084c687ef14941fb47a98f561ea23cdc7ab0f351e463d587908f0b1eac3c247538f561d4a0c9c7ed03251d7e3f6875e8f8b1fb43e2479f8fda1f723a8c7ed0ea1002e3cf800a8ee31e7c3b847498f3e1d2239fc7e10e7d1d2e3f0874a8093201c0244805900e20123e1c8070f851e0e40387828f9f207c3e747d3903e1f4a3dbc81f0f6d204e41588288fb720ac3ed47bd9056) (ReplayFast.packedGroup 6 0x188c5fa83e70baa188c11081d90eda200c41487670f8e391472783b1093e115425e83ef1cbe45be289835b0a29406605b8e2a97eb188c11081d90eda200c3b387c707b212f422a849f17ea12ea714c0b71c5117562b983b90ec617542cd4ca3897a1152631c5450ab2345467f8d1719ca188c0ee87670eda1f1c401864710521a1c6848d070546341465184bd07b20f9c686400b803e318c0054c818d8240621d1c573077201041d14c63819a32042ac8623019a191c33e8c630c4603348b78458a25f0b440fe41e78aea079a005c00b225e33f28c8c57307721672897c0cd1b7a0884615408f8776180c2cd400b819a156400f800b1dc2365411091b11dc1002e00f800b1a5a03343be400b87da03342a28559003e003c1c5912f1da20f9c76383d719c20fd475d8573077201041d188890f6a1d6c047800aa25f033400f822123613e36151823a98cf15648978c671fa63b7c70480cd003e1df2633c5450a86007c007800d18ce3b746c88e07038e46fc31180cd003e003c006845908b6127c25e83b107b23e347d4804100ee4642633c623019a15142a18c671fee33ec8dd9191239a116c25e83d9079637aa8e6c1c7237f1f343b887e0a37703340208de30762127c6318458a323071c066838b0e661d540754c678efe188c06683e71d86319c1ec512f9cf639f470b8da50c4607743b688030c8e44bc33e916f893e12ea897c62303ba1d9c3b687c71006115432484bd0d821b142898e748efb1df40ee501f8dfa1bd4802c65b0db93f7633d916e99c315142a183fb075e00541eb4cdb849205441944cc98aca18940ec82910f161d9a661c1b7228132ee17f82b899470344315845a99171c7c345837b0f522082400c8031001321e38f837a990346fc40a4c758a8a154432f4c6d897e116a634c2e323a5319e25e845b18c71f343ad80ea98870d5c15e4c418022006404c4c3f88ee03343be4c3d8d0e191a61ac3bb0ae601042cd806508520e8a619c3b92035305e2b98603076a166a3fec0650ffa166a609c5730b35303e318846a9813159c249839497ff0334801864909ea116a5fcc7450ed207525fac67d0c8d2f9640b877103ad2f6606a82a097970a241408a44954f0b945534bc58baa1d8a5dfc07f04a12e2e01587568e931d240334b7f8a9607fa5b0c3b9004a2d825bac3b900822dd25bdc36906da2d9e2e9808b04a12d96302859a96c301048c44b5d804a076a1d2cb5d18660e942ac85690ad60db41b5854303f208040ff804f06d2151400a82510a8e005c1508b61007200341c88b6716ca322c2468c3519020f641f18c7496cf303c66d8481092a32ec3bf8be496cb0da41b6825116ce2fd46218c41092a12340128b65178a30fc0ed91a710552d9e2b9838703962dec60b8c1316ca12542e18763177e2d9c5c54b7b83960ee42b98387004a2dec6368ce10902170c66181d90c561d0a5bdc1cb0ae60e1c5b281db0ece1cd43b187ed0b92170c1fa83d719452d9e406882a96cb1894311848118d12d865c28b7f16ce2dec5ac8b6116ca170c1c38573038e18945d9c7630ece075a5d3c5c30ec52e8600883949607152c1eb43a596ba2c0c1c783a507252e76066862308b12e6639e87b09723157c89781da96eb407c0334b4d8e4a139c412475781961d5a1d2c47118660da41b5836d001a003c008801f006e00c401a81f703fe08042a5854d0ada15fc1508b4d074a321c5e58bf918c6157c06581d90ede1d64076815f091a32021d2c3a517ca2f645a98bbf0abe0ee402081d90ece1da439a87390746166c5b6c3f520090e961b4836b054211c41d28b5916ca032c0ea876f0eb203b40af848d16e90e961b4836b05420db41288c3507b22db41f2807717160e941dc848d19910e960e38041070e0da41b582a117321cd439983a5019a032c24f846f18d12e2e2468c08811f023c0764b4d86d20db41288bb317422d345c88b8b077201041eb81db07ea1d9c39a87ec97331d9c8c84b6d97a631d461e8b6d17fe319c1c381cb00ea01040658fdd23212e2e5d98b8b17422e745d38b4d17222e641c381cd0196010403c81db1fbb1cfc3b74b03882a06b43868c330822106620c8fdd1606107448b4c358e06068c240848d09b930ce1b5836d185f162402d81fe985700ac3ab4bc188e20e525aecb5d1ffa2f02613c0150131307e3b8900a893700dc24d8390983b12a41d84b95860208ca5aed1d708e22e5461a8477185647543b38735239a30cc8dd8547072245140088b5d184e11aa5f8c4c9205d2e568eb8471183e2fc401591dd185e15ac8498c1d0ede1d64073815f215a2e528eed1bb183e2fc401591d50ede1d6407381570cb6475c238851aa3b701441d851bba376475a8ecc56b071d475e60f8bf100561df48eacbf10056402c2ac91a5183b2d745f88c1d2321473e2b591cea3a706a40cd8138a3a312641c751cf89320e5a60fc0cd019630ac8e58c1ea39b11c483651cb86d20dac8e4c0df0c760a828e3c569234947162b48396a387023486e4ff9806e3fe28e0c7ff0bb546fe3ac80eaa37b03ac8538646a37711c41c7475781d61d5c0ed51b98a761662613c49f0952309c8dbc3b90ae601041d251b58ad6424a8d9c02b236303ac3ab81d8a34715a40d4819b234546be25491ad8afa0ec28d5c56b0926424a8d4d00b0c8e469e401876ca34b))) (q (ReplayFast.packedGroup 6 0x127c3b184bb0b7a16fc33e80e702ae056c0ac851b0e4e1c3c34b8d5d043e16742cc839d0c021ccc3f880730325001e006800f0022007c002847508ee00f406685590a86001c7058dbd1c0a08840ec87670ede1da439a87c70e8e1ce402f8de50762127c047845d097a144c28a810986ba0972047c4770ab211d4702822103b21dbc3b487390ed61ffc3ac80cd0a7e14f40478df701ce055c28d84490d8217ec2ed405f986a04246fb4007801a003c008801f000a11dc01e80071dc215141f38ec707ae0fd402f82271d35017e2ac805f19c23aec2b983b907461cd43fc83c70b35017e1f68ed0800f00340078011003e001423b803d0a8a15642a18221024a001c7d683d707ea07643b3876f0e6a1d1c1d18f9107f63f041dd80b900d5001e03b847708ea3f4411081c7019a007c006838b03b21d9c3b787ad0f8e1ccc3a3874b00823e441d783b1093e001c03580b71e5d001e1fa807700be024c0ab8515097a001c29f83ce824b00340078011003e001423b803d044215640ec87670ede1dac39a87c70eb21d1c3a587890ffe04921e4d1b90bb50f1e2fd8448867b176c30085fd0fe1049623b84750a8a15642a1812507ae0fd41d183ed067a15141eb83c71e4a1814145825f04b209741a28250878f033467083fd1f16112430c87290a36055c073433d816e0cf46708f10824b0f1c09283e71f4d0f1e138833d07ce3c6c7cc86050776246219ec0b701723c92092c109024a02dc1f38f1a824b0f9c78d8f7b0762127c30283e71e360a2c12f812502ae024c03a8f0103cf09441a5825c824b146c28a86c1000e14fc2ed403d9fa63b7c7048d9303ba1dbc3a381251e5a02dc0f3803d07ce3eaa01ec01f19c200f47c741e79c123f4c1f68fbe824b08647964005800a39ec70b8d131b4a07743b78747024a086471741259b4a0f9c73083ed1cd6338472a804100c602dc717403d8082018a002c38b000a345467f8d1719ca071c31184731a2207743b387690e72079c01e83e7024a343201ec54507ce34341ec83d7099e00f20f3c21b1a0504962ac86031a1e33846858573178900f65ab8b530ab20fb46878ce107fe342c2b985990d0e341c01dc135024a06c2002c5470a8a15642a183c7007600f40028e1b1cca08841eb81d907ea1d9c39a83a31cb20fec1f68e6e800b15142ac8543000a384c1eb833d07ea079a19ec2271c19079e1f68e1519c238441dc804107461d243da4005844207643b3876f0ed61da43a387ff0e7200140f383ed1cb5079e23987c70e6a042472783af07621004201849f095e12b480c81e70c0a38aa003c4bd08ba001c03143258a26052c28d41e79cbe2f4c5eb844b03ce1c3c38883250bb61b04289851b02961382192cbd317ae2f545e886230a7616f42df85990d0e0c920f3ce5f17a62f5c5ea8bd10c461a940f385db0a7616f42cc86870d0a0c9633f8e370fe204d43cf80630362001c09d84c708b9079e5e98bd70d821b1c289851b1c8a13440bc81b082130e8c032c3f50881001611081d90ed21ce43b688030ede1d2c3b387c70e6a11cc31183d907ae12f41fa83a300ca001400383ed08ba127c1d88e531ca212ec33e81090a36055c049805f089217ec2cf41098cfa1b043214065844207643b3873507ea0e8c3b7874700ca38a40314065844207643b783ed0e8e0fec03180b71c5900f673f8e191cc6188c110854107b20f5c3b3876f097a0fd439a87c70e8e0e8c72b83b107f6127c736845d077602e4003806480770e2c1e1807707ce39fc70c8623038e15043b387c7007614ec2e285c70b92388c01e8e3301a21ccc0208e570762127c1e4845c807b39fc70c85410ed21ce43b688030ece1dcc2398e770442071c3118beb17d20e2c225828f007a00fc0f38733057e0424150831d064e0c9415e84e105c60cf4342867f0f210cf632186c10a2500f673f8221007a16742cc83bb0bf61124736403d9c3e1a1c72082d10542090c0ff403b8a821db43ce88030ede1d2c3b387ad08e639dc0e3862317d62fa403b838b0ec615c42b785731cae0ebc1fa83cf097a114426184c10e6600f401d85130a2a1b040ab916f1c9a0cf4321809303761c7c804454184422d721e3c5450ab2150c6d38d971b5208842a084730ece1dbc3b6876b1b461d1c40187ff078e2dd46ce43c78f8e188c11083af0762127c1e38d9f07b20fec25e8da108ba0eec2c6c00700cd0f1e1fa87c70f5a188c0e3838b0b821d8c1e384bd079e002422e43c78a261b042ed858d0c85002e2a285590a86007c007800d0716319c0058c63078e369c6cb8da9038e188c2a087670eda1cd43e388031052366c2ea8d9f0b821d8c2b98d9d0762127c22a84bd097e45bc6d145d587b20f5c25e83f508aa0e8c24f83b11b39150611081da878f15142ac85430716150473f8e190c46071c11085d51cae405c2b987350ec60e8c1e383f507ae398a2eac2210c460ec424f81db0baa1d9c73187c719460f622eac2210c46076c3b3876d0f8e200c22a83e5097a39dc28986c10c9115062a285590a860fb42ea8e1b1c2a15047088ce107ce384a2a0c623071615cc1dc888907ce384c1ec83d7097a0fd41d187b10f5e200c39e854108aa175c24f86410cfa12ea2eac3ed044207643b387350baa39bc1f38e6507ae0fec1fa83a31cb1175611081d90ed21ce43b381c70716) (q (ReplayFast.packedGroup 6 0x4b406582bf1852157c0158c4d0436076466487670ede1b643c58759052218ac388900d071915b610d8c4c825b162c09687008457171c11545378a5214ac32042d18ae615d42c5856d026e1ebc44485730aea0b4436c85370a52149c011877b20261dbc3ac8b290e761c42594c0cd08ee03aa2cfc1610d921172168c56d0926167a148c2bf05a231940658290911304c43804749a34e0762115cc290456013c89743b398e20ecc612464198ca0ecc610456d8c821d242b647118a5214ac61683b318fd15b6388856d0b160aac38047118b1622243888700911319043a4c0e320ed19062b684a10ae6078c63f812f0e92190444480cd0aea1e7c2c580eb0eb2205459486d916a3124c41d4b298a6e14f461e483b8df21c1c41d46418ae615d42388477236a1b622b6c6410e9215b4444c02b0ef515b6320874903561c1c16e85730aea15b437c858b20ee078c6148c6520e208043bd875708e220ee84891b50d4519060d5870705ba15d42b9879f0a6e15b42c5877b043e04bc3d7802503b21dbc3a3883b185222241dd86409113019c01c823b03f920ee294852b07551ebe294852b16d60ecc5af46418c8231ea3cfc5290a5631bc1d98c22848314a429582408f3b08ac838477b8a5214ac3bd448b807e4622149c48b05251c065f6817d171e149c295870107be19045ee43db8a4e14ac04083da8e0341145eb4685837a3fd233fc1cb0ab62e9a266c48307190cf6311864682fb05f4263909682fb19fc342849102fa1c0437c84cd067a1b720bec52702f91e4655b8281146105f60be851483cb15d401f821503c91dee2ba85730eb72fcc1d98bfc8cc706fc392903f06f5126629384990cc60cf2342cbd707ce2fb233fc6850cfd1d26294852b0aea15cc5e183b3179d1cee24085c48d0b1a14388c4950ba91bc621380a321fd1b66294852b186e0ecc64940d78a52149c06b45d58df21c1c2ea469798620ecc6424685893a19fa307d0b90c1d16f68da85bc8cff2f8c1f28bd68cd7149c2959044867b473c0ce81a50a4e127419e46638db2144a22ec62308ba400a321c48d0bc5190638586f90a56186421f462987a615148d246278e7a1cea300d0850d1d174e3128648890b121414945c780a24132261c5d30986171a2f1c7010df2149c289851502fe1b722eac1310d4642422e3c5d30b8e32fc2df8cdf19b20ff465087010df2149c66686db08e612fc3628b288ba70ff46508cd9091a0f8c66645c78902149c29485c588d2119c2a38ba08b7f15ac2499093093a16f683b859f8d3a42420f1c5290a56078a2cec01108d11346246838e899b149c28944c78a4e14ac04585d307b5130624984c08987149c289851519b21c0437c84c119420f9c5db817f239e1b72260c5270a560f541e9800f0a8a0e52251c81d0d1d1286294852720911176853864888a3041c0c2444f85ba0b7c14c81f10aad0ff6293852b07a60f542a28126878f42e4308439d801a150c1c940d781ae11ba149c5290a4e0a4a1c6c63108cd0cf60c085148527035c2344241974a0ecc5cb41e380a20eb20adc509086a02440da871506760a24872914082b31af40aa832e824b071418483848217073c11940d180b64362047c51f09f218fc29890850d1501ce1a4906680bf0bd416f40498196189407590510525010e1138b64803f002c02f8043009200c401b8cff019a188c238801f001e023c69183d9097a116c3e6875b00e5023e018808e80e7400c0af80728093017c3bf8048814b011c0f240498092017c2b280430c46002c2388031006e007c007900b0ece1f1c22d84bd07b2343425f80a4819f307c3e6404980be002c23886230aca007c01b8031019a402c3b688030c92123468886c51a29010e02f800b006200dc0248043019a34341f280a5891a3442021c00b00be01243118471006200dc00f800d014a33fc68681c70aca01dc891854b0b760e2c3e387630e66116424f839f00850296005805f009200c4052877f00bd0296691808f87ca01ca024c031009234ac018808e80930294147801f006e00c423885d30b76188c1c581c70aca012480580cd019e1d9c3b68b5516a2345468087790ec6200c41490530482192432385e30d521c4c33187f30f2a0c62052c031006e049402480d1019a3412024c4710aca003400f80310c46174c805876d1006191c3248713038e16ec1c587670ec61f1c2a5845b08b2148424f86a7076205641f78049091a34fa024c66b038e01d4829873306ca178c08580a503c60e7c02486f082b335046b58075073e1cca092c0311a56023e1f78073891a349a02fc031003e00dc68b80cd1a5a002c2388d9500be057c2468d8e80bf1eec0ee40458f8e1d52021c3b11a1500f65cc8454801700141c740078ba60f62002c035006200dc00f8011001e003422585430ab215142b5838d0ad2002c0028477019a00f40038d950ef620ec5c38cfd170607743b3876f0ed61cd43ac87ff00be14fc29e8627089e18a41f68d8107ce35dc1eb83fb07ea35b41d380450086039c0ab815b02b2146c0c986c10679017e0ee87690e721d9c3e380cd00be36041ef8d7707b20f5c25e845d093e0ec46b690df182e080410481fb1a79017e0ee87690e721dbc3ac87670f8e071c5c28b8317122e1c066838b07ce35dc1ec83d7099a0fec1fe84bd1ada11742b984a30942) (ReplayFast.packedGroup 6 0x18fc5224c318d520c5a5eec39b0cda2f72616c21b040634e2615c0cd052530a66148c2a8783165c1e04c2b9d9a080c77a47878f0e1da2614c21b041e3a1a612c227041a0864745447b8c7e11ea611c5eb08813086219841d14c1307e38e853498370a5445b4c17852a401a0e1c3510385301e7df821b1da12ff617d9026894b04342524bf5a13214ca5f9d03d21612fb638e8a1497830a8415c4777886e2f02052c77701492fa638b84f921612f7688483f897af140419d8b5497a70bbc15e4bd1826e1a8a5e7c2e70d1d2f160f482ef04651d165e282270436349239bc7450e6d172614785c8978b3b3410c8d7c97871c948638640832306441fc4bc18b22182a5c8c5731721182e390860b0a692ede6c88d7507ce33ea5d9c155029a11b25d3c48d1ffa120473a80cd1f852e962468f889743046c16f4b9999d6370c1dc8dc48ef312041c8423f8ef208fa5cbd1c10ed52e3e0de85350aef3fcc05f40a58aee02925c4c1b706761fea5c2c6ff0dee40120b5c5010e0240f40b54b31875e02b41364aa596622bac1738aa497070c7415c4b7593be0b9c4e04b73844a082c7454b6b891a0e425b2c05b03f52d7e68c820f1a511ece333808e895f016425783b08eef1ddc3d9902096bb123488244a386ee128c3d24b57837e27e25a9c1bf16a52d5684f902b0c812d4e39290d30c812d466fa80b71afd27ee08182bc93f3180429a49f583d2017a347c6670d1d20ee0289060904b421429a482382920cb2305c7e9100a182a02bc1cf00ad1df6014877c8fc346748a547bb8be244c23d7c55d18790ece27283b28b3f11d42cf408f8e26023a021c55b00851ba621186e88f5708a461543f7884e0fda3cfc1b922f916e621a85b888d306f4234479d805207623c5c02b03b10ace23a82b284c70a2413143c5869644520a1c14307891dee0dd911a88431084861475b837a43aa277c4ef217514c628f8530899b04642664643a39e190a02fc11300bd1d5e19c91848e770d3489b4711836e447a380c1b922311b660e387e08c831c943d546138e5642ba15fc477057d170e6a18217044a34a211fc0750b8608fa2f1c4c907b117562bc857b0e1d172633382cc8b8f090c0ac45c58a66457c1fc45bd829613722ddc5bb07760ed46b445bb9f0e0edc6c2456d833e065c0c1453780aa06c2267c42b085e10b449944cd83de0b7a263c223045245e224ccae108462b5a24bcecd076e3ae2242c3a5040e080c5b1446f8bde155a234c281014210f48b0905688cf1c94412445d8c66197a229c089099e0f621edc52722a104963978124879b04ec0d086128767208c3ed852e871b06e40b34385837205a219ec1b722410b4638e916c857f00ac22e42b3819a31b2149c02b0f760762120c0cd236504b638e917281af090c82d402f805e035c238854708ce15ac12085e3228a0a4a06bc471212611c401785290a4e04b41cb80d705270a4c5b9847709322e22149c0e31fae11c41498c0708ee16f460d42938772157c110901b0e8a1da4809412d825a11c407185bd0483090466a84771971090623c8475198d04b623885290a4e035e5d08468805f00bc294852b0eb500be120812d0db20afc388802f0f5e0094110855f0b16175438080d708ee46c2120c02f0f5e00942af9013057e1c4409686d9005e1ebc012858b0ede1d6424a8b290e0104b615f8711005e1ebc110855f05a2162c19e817d0e020a4c120838b0f5e00940e386f90a520674293852b092e04c43cf83850476275c4fd89f513f2076415984530ece04b43b183710b760f341ed8c50867b038c19e84710b790cf601787af0442035c61542bf8a52149c8248537057e0cf423885c4867b00bc3d78221004a1d5a15fc58b090a1c02149c58b0e0211c42ea858b02fa090423881cd8ad60e5a06bc0cd0196035c388863b0a6d04b6294852b076500be0f18bfd03c600bc638812d0a860734120802d072500be017858b055e2d420e6c12d0a9a162c2af817d01ae00ac0ae900b01cf1dbc3ac80e681af14a429380c9019a11bc388402f8db2035c0f1802e81af14a429386230c4a1c448248536805f2ff40e38c29009e1b642ae812d0a9e15342a582d10b160734149817d0e0215b4120802f01ae0f6c3888c7907161d8c2e48c3b00fe007406a838d0a6d0a4e5fe86d90aba038c01581370f3e1a1c10f81d905721db42508803035e1c420e6c55d0ece073401581d9043e04dc3cf422b8b2e191a0e6c80d0aba04b42a1858b0e0200bc09b879f0d0e2f04323412d8b8e2ff4096853704561e7c10f855f038e1284388838b0b8e0b442c581cd18760a4c120866b18f217245a886d90c462eca149c12d0a6e08ac3cf821f0abe1284388858b005207643b6880316a220ec36c84710d0e0cf20e6c58b039a04bc38041cd8b8e131c0e68c78852301fc04c41cd825a14dc250871104561e7c2e3858b039a2d4431186d8839b087c2af802b03b21d9c0e384a10e220e2c16882be835f11dc323412d8b8e30a402782d10e1606bc0d58707039a0a3c09682dd03fa07fc1008bfd02da157c2638c7907120a4436c8293005607643b384cd0e2218ac15f438d839a0e32149cbfd0abe08040e682d10b161c0414987110c560e362638c790712075c3b382bf8ec6170464742918b1618f415c82b701c605f41298240825b171c614879d17fa)))) (q (q (ReplayFast.packedGroup 6 0x21f4567851f19920d8c333908d0fc61d948cf86a7155638ac56a429d8af20bfc08e85a9036604b41fb841f0bd6179c2c586ff07f2119425a829d08f6199c6b58968853b0a744c0447b8e2645fc3f3881d0d1218fc6b5897a88cb177423e85dd1ad625e44be43f98af20bfc08e85a9036604b41fb841f0e2617ac2ee8705036a0fe45489197143a2a2c8bf85010142337c3f385c5151e1f3c1cc84b5022a12c4546844b08f50fe62bc82ff023a16a40d9812d07ee107c38985eb0b161bfc2ee83630cce11940508499096a0fe44428ae115d24234292863f0a0e324c3448ab510360d1457a876489330fe423ec49915e10fe60ab8713011a10e41fc44658bd617745258691096a291461a9088883f17ac0468afb15ba29445728d6b0e3a107c05083f9971e01741188c2703fd0fde2f585e70bba1c148ae886d15f22b6c5718b0112221c5c8bf8d6b211a2a543f387e3130a12d408a87cf0f7e140457683f9073212c42258c710c6211f40c6c0e3057104b608e85a90dfe182c2bc811d0b5206cc2fc827d0b1602344268d6b025a254c4b0877712b104b638f81bb0bd61bfc2ee833b094628a44308a2117e604b41fb818d0276289c1e184e1211a287c20f86e708ca2892426ca2f14f629743bbc66705ce27e22fcc27d0bd6023437f886d1ad642344b28d4115020cec38c827d14b6298c211915d037617743828ebb110e14045ab9173022a0e646898a74836704742d485790b161bfc0d9890d11c6233c42286671ad642344518d41121e1c4c2f589031202177448481b919be140485889070fce12d440e89050c7e1a220d9c11d0b5215e437f81b30bf2182e6a0835904ae074484645f98b5217ac2f385790b16023437f860b0eee0a7445288ab114e17e444f47778bd61bfc0db833b145a0b9c42088e711ca23b4846841f0a0204b488188eb1c562382305c91d126e23c449085f9883e199c1738a6e8367023437f884d1ad642344578d41036e24bc49e871906762fcc49a411d85fe15e42c5808d0bba1c1472a85f9191e16bc2f78dc31e5e047402f811321d23c441178bbf04ae0ccc15381390366395c38e877714b210e4305828904fa29fc4b18dbd14751dde72b8e87099e2f044858777121d2f067278777115a36f447d411d85fe323c2bc85af0bf23cbc2a3870d0e16309c62081ff046200b404c80ab00fe01f412b811d068a2f02797c35701f60af2796c9831e370a044ab4f118dfe1c141a28d05852a34141964eb995fe0a045284d6b8dfe35aa251c66705ce128a497c141027e24ba6e1c3591709182e3058aff156e260c6dec5012205182e30582811b8629446de8a309ad70d5c6b5829c91df238c75c88ee98ff0a0450e4b578e2e17124fcc1bd13f129be38f8b5693f31c7421c89f8945b06dc5eb84a30cce23b2443d15d110e09f454a8ae308462b6a443d15d145a296c5318c7f14dd21b6443827d10d93c0613e8a2a9d7309fc465429d86ae0a7412b4e4f91be09fc49d429d83a22efc14e8556925f23f4715892e94b3393c52c4e9b8bb22942743c9011d36246272bce871cad182e21e860a9d0f3ae41448e869caf395c4994ebb94f209f457c4eb995ee09f453b4e9b84fe234272ace551d362bf413e8a7c9d373f648344e559caa24e2743c2811495396e0df8c369caf236413f89089cab3f644864e4f85120a04520401b8026006c04c4e3394ae09f448b4c27801a309a52cca5904fa2b62717c935127a14044574e2b868a331a714c35904b9388e3898afa9c3f0d1414a8cda8533193c14c82b69c230d5c12e4e0d810e36723bbc5d90eed381638f837692e30cdc4b84de58bb2418a6e2c71d0e3e2bda251c71f0945370e2ec89869b7b04fc5f940438ae6010a266c4cd22e936762e68250991f159c6474d978ad2323a2c0c581075535ae2e682569ad32bfc4c18339156d35061ac864f20fd079e0f382589a7f074412c4af38e3e1c8c58f416b837205aa2fcc70d0dfe1c2c37b85d5191e15142fc497992ae25e44b48cd912ed2bc65258af115c2029c69f4a9595b62bcc571882f152934b638686ff0e161bdc69645cb8b960f5a69fcad715c220bc5484d3d8e1a1c2c69ac07d00f606c2253c055075d0646332839b0322129a696d06f03fd344e23284b098a304cc0d84691919e290c50e869118a2292a348c691148d342e0e080fb05fe41d40c2806f00da05140a3801d03a60ad2039c29500e634160cf82dc9a0706841984d019fce46523c0c1df051e099c3c0831499ff13fc8624bf38a022fcc3cf4af58d521a9c55a8cc715e9208e27f8830853b0a744114cfd983e199430042e183a2073c0e982e099d734d410c8e8699bf107c1cd8cdf0a6933962bc85b299bf457c87c4cd9814e107c4174ccd85e23192664c1bd084e14d2663c29d228532fe16e82db023207ea651c149068e0a541964ca1839e074c16d4c93a33e1aa419c88270d99323e2bc85ae88df17cc23746e781460e6c37483f9094e1efc373913898ff108c4174c7b829201ca63cc591179d31c60e9863b0aad31be17c905e98db0a6416e4c6785e243a2632c29921d11a46051882e8d1b1a44373868c8b87170c1118d42986b30d45284c63829611b2628ca43083e2902626c2ff047530f631f86cc9877308c1384c378372228a5eec6f717f920be0868bdc82cf20bc0b34c35949e) (q (ReplayFast.packedGroup 6 0x2ad610c879c8ffb0104302855b044e15cc1dc87fc92870cdc4a14ab3928a278c19c89c6934b0cdc4d24ab18e421c5c57f4aad963a2b5c19d8988937b19744fd420b8416089477a42bf8aca0afa2dcc2810b71092612489bc914f1c744534a9f8e36371254ac72b18dd2a4e33a8c6c95231af46634a838bca43e23cec5630f3929d633a8ccc94e719ec5d04a6f8b122d9244fc43b226515e637f86f70af21b7432d889e840b3ba41028e96930f261c531ca6305d20bac5444a63953e0b9456d4a6184123b8a51acf451dd608247504a2d80622daa513c9ef086227b24ddcc29137528962168b2a83f7013c0fd4a2189e613fc59349f1946e291419a895a937b054419749bb9d263c841048ee48b7716ec7d88f7d077235e24b7c35920fd248617389bc91fb25bc4908221040e3bda2c1c58303f114be390852e91c323f4470498793a627c417389ba92ff0a5484a486d90da277a4becd4f04423a6247bc8f71df63b741038d9091ef23dc69582091a7523de11088f692df34dc69382091b1524d66dc82071b8124be674820919f508566dc82151b55248676b82151d1123fe0e8825691fb30946168b5e91ef3a3410a8edc91df23dc4778d291a32084c68e48ef91de087c1028d3891df23bc6ac48f791ee08a4108821d1d1523de47b8e83042a3a9247bc221040e3bb20fdc58303f523be1048d3091c323bc6a688e11a3523be477904b1d0123be11082071dd1239e6a6821f1a35238611082091a5d22be3118648914322846b28d1f041234ca450c8a11d62085474248a1840e0884778489f8caa16d2443c4ff03724402436c9cd066a2532426c4bb022a12c241cc6ff0dee1b745c2864f21191e4619a87908c772dd450a40df8c76037a3e7c1b922051e5e58f82e715391e4609f8cc28f071644308438d828213ac1c646cf8e460dea365c6550579183e86990288a5f183c2974681837e17e639290cc8b9b1954351444f85de328422741678d5204fc0b345c584860d3412b44c58d4e050427a84c482cf059c36744e984860d1412b447d86b21bfc37b86dd1b86193c2f844658e021e6c8884385826e08d21b0c06f0475099e20a8270823b1f3c1448eb880bf047412c85cd04ba0d1412880831c1a2d9c11e83331c520bfc7088d3f0dee43d42ee87050bf2119434083850bd611f438985c506c21aa42748981113e292c57091110a4a1e5c3ca87830fe6099c33381df00be221a274c7130dee43d437f851f0d961f8c3c884e30a0213a426f897e8f2306f421985328d971aa438985dd0e0a1e4c8cf9111062e199c14790e912d1171638985eb0bd21bdc87a85dd0e0a2ab44b78ab5146214940518427036a14041b285330b8a1f8c1cc904104ce077c02f8233150616a433388e70aae1b2c08a8d12870b395c79685010f22444409f87990fd61d7c38080bb07091a0637b90f50dfe17741af827d03761c6441c85eb08fa21b44b08a3914c2444435485250f261e543d088270fe6381434086cd09c613d4426486d8bd6177443681bb184213f4354851f0e322382436c5eb0e3206ec17f870d0e161c144aa8a350a02109c29987ef0f5219041738a1b022631940d8908d0b5204cc626447d90da23bc23e4839851209f472b8963147643b4888813f0a021c043cc80bb0ebe0e12232c6f721ea1194497871d1072261c3e88aba90731c7413e8967147e1f4609f8781886606f449a45f9823a096411e825d068a0ccc71482ff1c221bdc87a85f90bd61e043e888a3121223cc0dc883922211f4608e8e1105fe38a412e8333068a096411e85f90bd61e0437b90f5115e17ac37b90f50bba106445087d109fa142445547d18e3223dc45588d9123e44443cc87930ebe1f14413833d0fa20f9c8ca48f78d521c6428f8e5b11c314cc3f187e50fde467c40987a90d9a1a0432048a18bba1c1445088f911ee233438080a70fc61fbc82087a904ce19040ef82e700be2382457c71910da22bc71788fd1cb645dc88847818dee43d42ee87051162119449b890f11be248447f81b9027e147c1af80a712fa1e8432082e711e2017c3c090e892fb177438290410f261d04133831503be0b1c02f88f092f318fc27c905c8bf3047412c85cd04ba0d1412880831c1a0bfc6cb82330bf207c417f870d0e16313424c811318a124d60488cfe88cb119449e492f95f609f453d491196ce0962477c8ef08661c02477c8ef04fa43b451e48efa1da2ae240dc81b11460ce447948ed9a024442148c29111dd23ae5df825691cf2ac451880a1155620bc55648a78e3e388a44fc0a301422982443ca9104fa28a2436cebb126921860168098909b137c539481b866e0cec450477797961ddc57547cf9d7209f453f477784fa29a2373c905124a09fc46a432f868a0cba365c765233e1a9c5594691837a307a08ec11d05fe042c3828c4d0bf200b408984cd026634f2305ce4f121d17e611d8233009e34b22bbc8130d950a4614882891e01126611d823300da07fa23ec98504fa259223dc5770a651196540827d1601107e37f8d411b8642321fcc71d19f90fde13f889c853b240420b890281bf037c236429198fe2a4a08ec6f721ea0472096c0fb20d5047617f8705023a16a40968c65194242320d9c29104ad04b608e85a90dfe182c2bc82ff023a16a40d9812d07ee17ac37f85dd083e1c4c14e8ad71512) (ReplayFast.packedGroup 6 0x130e37e832c8983153c2a485b08957150c1d8427583a209d2250c29705b1078e89a81808397423430c402f805e303203ac1cb00ea1cca023c0b70ff900be023802f0cd632742958cd107be10fc657404788de42ac017c4c116f200bc8e384aa805f13045bc85270a5600bc3148c9c805f13045bc802f0aca46ac66a402f976201dc2608b7903c632141c38029038e07643b7862f09421cfc023862d08e200bc8d084c28c5f471c0be462d894246ca260c4c107fa3272260c4c119aa15945d8862d0432315a316c077071218b401481c703b21d9c39984a117c63fe40be44c1976214ac2608c9d07c21104657462d8a5214ac01f80410d2d14762b28749115d128606680cb094112ae261821b18ad128663584a1197111be38586f90c31117e2188c7e885b033423b862308b510262af82210a8244b48c843d18e621862115c06920562fe20a9c1b92195053e0a9814e835b00b467e417b883205ec249817b035a1a641e8822b0daa347432f422b845605ea1e8c17b23b219440bd41ad82f6147c6968b11081206b42a383d108be123c51243d182f6102469685210a3e10b40bd8409091e05ec0d68d2d0a3e0f442f5892287a318b4319851d0a3e30a4812836b074a2dec5a18b45158a2a8c18782c1168d06b62048b111a5a05ec28f84150956123c449862f08de1ae41e885570cee06b459b462f8a3e34b40bd8409091e10542b38feb124512ae2048d2d08bf05ec290851f085b123c59344098a42147c20a8409085a2c52204cb11082a102467484a91a251026588845f034210240d686fd0956137222fc3d1162205ec28f8415166e117c317888b165605ea22fc51d02f62c443188415166e0f4422f8b2b8ad6155a22fcd2d0a3e117c44946318c6213740cf81a3165630a222fcb110a3a105422f84dd033e068c595870f095a10425a4c6b50aae0f4426f4b47968e0abc5a4422b8ad60e5c5b4822b199d134e0aa86bd06590ea60c291cf030106b60d681a70a3a105438784d30752147c4458d1d0d69134e25884d3081534b623891d902f5347e2b3865e966f17cc1d48410885b10b434a8b369a3b15ac0bd414f829e007268dd10d06ed344e205840d0dfe4522674c4d909b61bfc8a74c8982aa43da512c41511262c2435c85eb144931ce25a8b269117222c21788488d73102c20784a90752068427086b58d6a1ae42ab4bb98aca11cc36488ae82f705ec588c5230a3e2c44217892a96571c1420284b092472cac2168b0882f7248c238817b071d248e25a851f161210bc4914baf8e5218725bec0c923652da61f483ed072a00d45d74b4b806a344a253c541181508ae1f58bb882f733a42a1856902f608ac66b83b5077632345c091db096a4512115c22b0ad2151c2538cbd000a0fa45b58cca894f12041c8914500222df423583b709523222115c559076a0eec253822b0a862da424083df1931129e1dd83b50a862d2c2538b6909020fb45d64c5d89022dc25b4c391228a00345b48c1d16e1129e2ac822b800a0e4411584a696970eec1da8559006a44142538b4b04572dac1154b4b8a8a44142408471206e150c5b88c7d00a2476c20384af169508ae238862308aa1f343e38771101a0fa41158bf1892a2f82115c02b0455129e5b583e9181505ee0bd856917e210541388603094d2fc62b4841518ba09c430484a78a3e2c620bfc407094d05ee2b4817b176a15a41f68cd682f715a46088cd70a8a33a468d815707d20f7c6658c9f17e205ec0bf8cbd17ce31cc36382be9a3700d42b48cd7013202041ef8c9e88ab1484291862308a908ae11581da808b01148014d19805a344e04080989a0311dc67fd1cd198d33f6040801c96972d2c2a485210a3e00b4040801d096a04cc1ed8b2699d3338c1f683e9177a2d746694cdf80f602042074ccd843e1e2a663c5210a46033422b4cc38e560dfa649c7b50ee21502647c50106761d6a63fc7210a6531c636385610bb52f0e0df8bc298df0dac339870e800f022c0034c5180b63142636c5a70b42155a632cfdb03fd31462c483ae8a97152c2a285b4986b04fc888914d231d30b62b291a8985318bc316870e845b08b4847410581ee04148514c258e5a4072338c0a721650e3619d838c8cdf19c43378556984306ec05187230bbe10a48324c1f86060bfc2db42f785ee20d25fcc2890d9d0bf639582fd20bd2fce17e837e80d31c8403446ef8e4e1b6a035c71b087a01a43f387e9103a201434486ef0c2101a60de843d0a690006035800100d12d5e2f080a1113d29862b48394828f051c4d988c504fa277a373c7770dcd08165308205043e084c7404a598baa16ba2c0cb570b6d09fe52c8e86828f051c144827f1165051e4d58281117103e606882730bee1602078c0f901e20db485181b1028e442a5e5d19d003a428c027827297832784463828914292e8610182171dd909d60e78274971f150c1ca4b8583760de25bac35701f6061a3c1c71b0f052d9686780c296bf044c09c40e78056039c0ec45558aaa464c00e405580aa102a5abc2310afe16ba57dc54d094d29867848a611d1d01561d88055081d2bd601b83908b9f173c1e94af18a221b8a572c6ff0de618623cdc79b0a612b8e1ac86e295ab1c7c307c1bf0c1d2aee37f86f30c392ae62d385a1207503be2d185a92075018e05b8bf900c503a6077800301d1))) (q (q (ReplayFast.packedGroup 6 0xcc60dc8bf4863306f423d43138e3e31e2188c50514410c3e38f8bce840b081409b88e0860f04fc8c742e18f4e0dca07ec14b0a1e03f2164c43322c214ca163c14b038211420cbc19707010b0e183837e84eb1c5c29a410b82161d8413a88470889042e3b082c9021610944288427108e212a085c2c909821d8408581d3039e07448ce883704da20fc38285dd0dee1bfc425809b03420664170833121e61c8442281bf1086210428f8313058e0d6442782c306ae20f2161c6a9037e0d8c28f813f0e0214043f18bc30f261d041618318858f0d8c0e981cf03a23cc477f82c71ddd042e18784c10ec2073c0e8919d04da1bdc0cc810b07062152085c761061e467438282e10dee042c87a887082171d8426082c9061e0c442fc82ff03a2073c8ce86ff0e161bdc41b836d0a92042c43e8a590dd212dc44145f9a33a07440e7826d033245a2188d19d03a2073c13681990dee09d444090f310b10c3e16481bd0ec20c4414485f90ec20b2442483110512074c0e88f05061e3bf2188c1d110a2211c188919d0e0a0b8443a8b5305ce226425b888d0dd22252424c761059221240e981cf03a2467441b826d0dfe340c43c485184ea073c0e88837112121260de82890bf20c4e0e883118666095a164c76104ea223c260885b108e225c2ef852503a6073c0e8919d04da212421287050dee1bfc04d81a103320b84198887310ee0b24879888485930d8c0e981cf03a20a2439181bb1e0a3bf477282c786220c4c16382c92011211e0e781d1106d13063b081cf03a220dc3b082750982211c212884b084e2242423c5490a9e08040e785b3137513063b0820104ea073c447889710920a1c21290391d263b944dd805d041213040928c21110910a61f183ef1bcd10963b082750852109442444298ec209d421e8429111d10962128846842b08544978ce684eb02c42fb82748ec323fc434876106b221ba3b0ce831d0221445bc8865068a218c69f808d067a1d84727401b9d02006a741ce8110a213fc434401b803634fa740c35711fd34e627a8d388c6310c427f90c8859b18c41664e5b82060ae2727c1b90a021fbc6de4e2f83a607441a490949a3b1bf437a833f1a3a0cb2347c71d0d1d38ae25480d09c471a4c34c870e8b0b03442c288349c1b17b40fd4be3806201c2315cfb50c563cd25d0c1b9036e06d44844807837213fc219809108f5051e4038146924b24945d08be3117d336639690a88bcb179466c44f789ee119a307c7250c1d1136336844c9b8b17846e245cd8e4e17326e2c1df04c9370633982de9b7b1c5c8584dab867e462a4bcc6b3069a41fa345c66705ce1a2a39bc6a9037e25e2033c73700cd113622684a493f3023471446df8b2e0ba44fc435386a61b7a6cbc6b30cba25ba6b5c5eb0c3135a61a282950569356631e8d4c9a9f0bac5eb489f850e227a6a6c2ff1e5d35061a391569a7b0ce484d45778aee1f9269dc39b150511a604884689a731a9c38c86cc8f471e8c3ab4d33834a1c3a16dc67305b518be1a7862e9a63071c014807722491d0e0e385630b821d0c80546698cd210f4818472f87ea111a1bfc72f06fd194614a82db05b21bf43284d2f8dfa1b72696c08d017d083e31e896e840b083c10247db8cba1b8a277c50103721c5c27787db21610d461a882fb1fd124d6046873e842b085411089349a3b06541c04bfd8e622ff2689c2f9168923b619c88ec8c3f110430f4cfd852a0ada674c1bd018a3fc43f480688d0b024434246e987361ba4877440b8bd6102a069c0b101a516862a1854d0b42072a670d10515ea060a66ac4310bb214ba1e6c3370d520f325c1cb83057933460e0916492f30cdc4bc4cc3a22232e63d18b888c0f181c2324a27899e289a657c28913b93276157825c935b274c13e89ac992726c413e89dc935309f44d44c8597ae251a2c2c5850cf6476a635c4fb02a5315e19b919496e712d48ed499189ce13fc27b89908a2f0d341a5832121e2145a5a1c5d106460942107cb4316e6083a501c4fd09ee280a606cbd711352fce4f089cf066e286257fc93b05062bfa12ac24304a92f8e1428904959b0a0c57b49a586ae061a476c7170a0223b24bacd69134a25d419d8acc934b0cd44d24bc1915a09f44b14bb186ae0aea575cbc115d60a1c142890c95d724e41418afc924b24944ff828315d52e86143828913ad2dee4da8281118d2de617d8b5896d32da413c827712092da6522828311a9201e4038b6904f209dc4854b6991b60a0c5264b59869e462a5a3c45d05692d161a88fe8841f2d0c741820f1d492d0e10d8ba080bf17b402f4b3791720b9c45a4b2b84ba01fc12b400b80160e42210c0a30842457c0344b27837213ac299403d807a46da023c021008d2c5600390b507a92c462a685470b5d2c0e67083fb072600340078b03075d2b162b484d0944b324c1d149238e6a0e8a449c3f50745222e264846c8ffb07a413942f78ce60bda3a4c29521411cfe09f833902d11bae3978bf28d731ae4464828913c51ae61428287121d1a5e2a685470b6919de31a82a084ab0d1412a4315827e0c520c5c623019a46f2063c3450b8d0306060818b018d19ae1d28b59041a2fda328c19f065918c637583188c5f1cc41bf462d86aa330a314c28305d640a21e3c2810bc21c84034843d078d07ee38281fb05bd16c62d285ab0aad) (ReplayFast.packedGroup 6 0xd645f24e4f869a094212dc35904b5036e06d81b0956734d44f68bc313a527464a389f30676274a4a1c94315660cec19a89d0928725444a18944965f14142848b2e9c470a6c1944d1b8e32346a65ccb1d13122b5c65c898922222af26eccbc307ba0cec561c335158537064e98a4103c22a2265ac08704a1081e65a8d4b1dce081c74a4d6d8e2e15dc2994d6581de0eba3c3c28f0ead168639685a083ab1e1c0ea4d3782c20a4a370c7290dc132d665a8d370406349a6b1c33b16a5358655c869b20fd0ed61da8d6c9abf03fc079801c9a87375c1f78f529a7f179c2f48a9a83f3077c0fc84c7874a131a3a1c3890e8534e61dc8d249a6b27cc4f68501128d34ce0a784da9a533abc6b182211edd252627384ff1291137e27e84de9a43355c7a782211d45138614a8c66835706ac6a144df8a12252a23fc4df09c211fc235465f87be37aa2a6c5430a9a197a68ec3bb1a41340e1da83b71a51339e011818a906b1c1441a4ce593a61a044f64cd58e5a16843e186190d46179c43844d78ad60e4a1cec1f9073a07da258c19f096a12c426b846c99a3112486f4ccd8e3a421c8bf45d58baa08c265ac219041a3a2259ec71d0e262cf2659c081082517562bf85d499630b9c50f4cad84d608c2655c67b0999329e3948618992f04d4098818290871cb442146d7891a1462369c6d30dad039e2af80e6992b06644428ffe85e70bcc43886a298cb0db4137816d00a63192642c05303f92f2600a8bc898f3274c4f98c8513d931be1738bd698cb131c0fe4c5785fe30a25e4c00d1791249e0c7880691d3241449382e711d130f635d85568daf1b5c1d746758cf219d42ab4c2f90e20ae2616c0ef0dc130a60cc81a7110a04e2610c0830165304e0e081809807300c6b28c131ac1300e6018f5b076e3d92601cc0318270ed41dd8d5e98070ee47ac4bf997f237622e6cbe50dfa17325fcc0bb016e35825fac8ff034206640828180907323fc39488390c312f9632a8bdb8e4e1b725e7c1fd226a3fbc0d84bc9802e2f2a5ddc1a1175706640c24ba98dfa1bcc351466f920210cc56b44918cde12425cfc0230b3d2ac61778c2e954f048c09981b0953721c44204a59a26a06c206ac0d5003928861b4829b0c8600724ddc8e512360b9c480497f8dea1c1430e457b9b820b7c2bd85ae92e3236413b890886430964190825c925f15943c54915922a09f456948e795ae0b9c54d48e1824a051a44fc8d1120209dc45d489984f20a0c52348978b6a152c2a9836904a105460a8814d003922562f58ce4912310e4307488f833243f2446c36b022606c2444c72d0b5a42a23e5c36d022a070407887cb027201bc89a488581e603fc1b9450785e204b20cbc295067e065a127c24f02a2444a0d2c5070349220e0d090431fca17bc2084881804e057c801487d89024512387c08703611c1e05185df113d133617784cc8d5f158c0eb402f805e1aba37cc02f1c451ade0178cd08c3700bc30d403b805e00ea33bc02f0ced03c601780f08c8700bc69a4635805e30a22eac02f18c9170e01790be8b7f00bc6374553805e1752294c02f0c69149e01786b68a2b00bc81644c7805e41ba02bc02f00ad1246017904e875f00bc38741b1805e06c20d5c2e3098e170c47341a58e2630f20bec27704f2241a02cc02f00b20eba093c04f045e436a017c5bf02fa049c01786f90a521c1c24684bb23422f420cec54d0a8e16ca0bec17d05c6049c01781ab033a06942488138834b05f41718127005e06ac293812d0a2905f60be81a50aa622220d2c643024e00bc24680e3024e00bc0ce81a50a4e144c28a835b0301190e0938643005d21d63b48739182505f60ce81ab201e05f2245c025040e122a0becbc91ff2049c017817d0c862e7a33fc6230cfd174e246800a8aa7049c017848d0a521a8425d452b8afe16ca237c029185910fe2b285d287fb16442ca894e87bb21d44c743d585d62a9a1e9c7e91fe221220e5c01500e1049e1fe81270a5610fc1ee41278a56149c09383d308de42ac1ea41278df2049c0e583d487bb0f741f483e3192d0f7665383dd1965072e2a285530aa242ac0e543d587aa2eec1f28ca687ab0fbc1f18ba8824f1514293852b024e0f5243cc391071e0034808487789fa119a43ac97112ed129633684a485bb0cdc5aa419785da347468282dd0de6065a439c4fd178521c632b864d0aad21be394841f0c3921a613e828313612196240906c90c710cc27e90c8909306f4061453781422122234c4ff08d1016602c853690b71c8486a4859812240ca42ac1550d7a461c83e832c90a313f422f43538e5619741a9484f838241e40c0484b815e00721a4c3490496407c2ab42c78a1e0b1a424c43d037a4162423c565043e2f943d74845819a116a421c61910831c1437b86a28d5f155c35785ae901713f466a478390161e0a3eac5910fa90b363d287a10f1a1e4c1664497892e34a216dc1d3039e0bcc16d483f83a6073c178908a907b068c699442987d210a23fec33b1a711b7e38c8c568cd7199c36f422b837e08aa242c4850cd51d862f687fc8e83157c666470b89264762250c1bb17f1045e08b84a08bf31c9455844c1869225fa0bdc17b17b511ee0bd8cac88a305ec601444582f62eaa212c17b19610e0e0bd8c94870305ec655437f82f632d21b9c25f0216428a0b3c33902cd)) (q (ReplayFast.packedGroup 6 0x173e6c08df7016e3c9226fc4df15f62542094c5cf133a2684278899a823f04a4019811f01f63c22498c8b5117e230c45c88c9118e2cdc33381bf011d24b6498892d09e224da4cfc99f134e13fc59f4afb89fe284a05dcafb01762cc2498c4fd09ce24c259cc26918412c066848e4b0442383a2c6cb47057908a61148d8b043e349a204c7470b190bce7bf8d7b1d9610247db42db85b60bca2e7c4ff167116860ba85ce8a9f1aec78241d38a9e168206ac1d301a919a6390866894430dbc6ec4783839e2f3a28bc43b0f050c8e191851689631bf425842f38ce60bca4cac1d314410d26717834889d70d8c698427b8e4e2f420faca0b09d6284205ec34104f502ee05e80bb19f1040608081f50e0a3a124bdc28111e518de31b8b008d0b13fc342496d837a30da33ac96d132a0b9c4bd444f822619d42274b398a122ce25d9c3b91efd11d623a847908e6399a5d5c2891e351d3e0278be283ef1d3c06981f68a5b14b457fc027005636ca296ce1500523682267c4cf0a591ae635c8aff142d2cf623a8faf08ee39a2598cd4b0172373223ace6f1f6a11d47dd4b0b9af23b247be84091f611f860f58b0a8c1707ac3f0411d823a182a2fad0b50be903e607c80ad01620eb22fac5f518a2150c598494386d212144a14b3989e62ce2106cbf91a89080e10682031a49220e208888317551bb66bd8df11e3e3bcc765803f00c514be376852e84db0dcc1364b0b84d61f82296cfdf086a10c448b43d387a614b257dcf1f1be202dc6bd4ab188d226d2494c94f0122231a276c4ed12522464142890094df42d400380d2932f2b445858289122512460e881ed04d6124206dc1df074a074413481eb048a036a4c8c095012e007202bc1df074a015a4bacab114dd13b645d89d3051227ba0acc99109da0562494c28705062b623a2c97512861ae4143881a8beb42d462885f515f609b22c1c1a1033206021eec7451d263c841108d46861b0dcc0b6417987ba05e44cb830d06720f720fbca6f03ee160c0298412920b2cf438b87211681212e055884a91532414494833b11512b0e8b88a168c6f1414281895082f32b0c56e4159932205e206fc15901be0cac1948637176513b6276850513353d9604880c081e307d40784f5b852a138437e832a81e3044c078906a9eb3442c835417382e6146a114c21d04523b5a798cf31109d3cd619f86ea97b309f449f48e791ce2c6a490c2710e522f62174c2e912412f666b58440952f2c1c1738a96965b251404888b895672744559496b92d60b9c4c64ae9921e14044514aa3883e1862412cae915460b9c59646898e3a2094325c71d0d11149e2938bd90c95016620180589b8f3d6479a4cf184fa226a4d4c9a9116d1b7681d86dc97f32fe405d80bd19e135166e38f0b01723512614cc290c413cd61ab8f349eb303ec7984f3581f6213a798c097012a3cb67f6906a8e1f020c387464b8a4e192a673c6870aba339a616c01b18593c8e07790149b7b1cb461dcc3b0c3115de38b85771b791afe46488b9066e22da193c3270d7d3c66269851292230d144884cb380f632ca16ec8c31172232416e88b69e2722e45a988c2981b22e44618c0d11913c46217842b1185173e8aa81590b9d3c263218098913f006c81d896e81ef227c07b4f0584960cba5ecc24b0aad26b615b8bd9057903de4d688ba80af03dc02b4f0193c209f44da4eff842e088c6924efd8bda3ac277dc00d07613bde1758b1a9deb258451c833514952e5e5cb81d89a9333b400f8d488d7f174435f4ef193e6435c4f54107820e0af259bcb37118d3bbe8768e989ddb104405790da9dd73a4c6a3821d1e0d3b9e2a985569dc722ec21989ec8c97449c2ab464581b20a8229cc64b0a72191259dc56b23a11b3e508843d118d0dee367837b15932a7c59d493995b6164c56c4311862224e45778339155d264e4f989d3066e2722188c93906760cd456441798622264a0b9c17902e606c275cc17702de06c206dc01d01b3036406d47098cba0af2351c7090df61a8a445ceb91dcd178e2f1855111153a1e19d86808b97172c7714dd1844a085c7664dc99d0e3a821f0ceeb1b920f846e84dc987da0f7c6e44eeb9b963c4c1f38f2287c30f8478c4ee989fe263a75cc5971d722bf2773ceb913bd3b8e81a83ae9d770d642e64cb5869e09724b9c28712e52dee0a48cb493472ab43078976932f0cec5554973850a242249cc973132e0cdc4bd43fd87fa268c2cb894c84f72dec49c827b050e237249cca7d04f224e25bdcb7b14293ae62ca859113c1339e23b8ce683c723fc0f140f1838203c2031c21900c51a2e38f868a8fab1c6c3ea4eb1a33a456a23ec01b08f930d62848c348f77006c3dd45f5803617d259ec71b16793a660dc8fd4849f02a412745078226141a747c71d2105132626484870a8a0f6400c854708d9131e0ef84c69a63148c8a94ca1871234c20c5c4770315018e012806296af0a1c5ab4c35867230d25b4cca122e92cbe141860e960345ac597899287ab041c87342e987aa2a341748aec914f2da44eb88bf04fa26ba44fc89f04f20a0c52041cb801e072a400c8a70e2e2c02190c3211969176e40085da9d17354c10c8ea0863b096418e825c9d1305d412c4e8784363d12742cca121f5211e31188469d0742ac11d4e81965e268428189929243280449089d697cb) (ReplayFast.packedGroup 6 0xd1407b801b123a34842808bc305c626ec293cd691c3e19440f78d5e82930d1413f80f700be006c0a486190b52168c29347cf8b520da41a68979185a2cfc31a468980ba3132017cad7166e36245208901014203dc13f801b0e3a10cc01789770e422b7427e8b611c210b6602e8dc6805f2cdc6c4890108661a4438e81bd1482028413f80f709fe0244403805d005e0b6455590ed0f9e2b7419988390b1616a42d186890c7a227a16cc15701ee09fc4808b6d184e2cdc6c4871d14820284403805d068a2cac873811b05fe0b64118411b85de35a2017c0f7166e3624480827f003619843328667122a2a2408d836b05de2a4c11d8875182e16a40178aab21da2b725b6ce2904ba2b741a28b3d967a3a625b0c08d0632017417f8dc69693023418c4b3da1da2aaa59bc01b04fe03dc8cc85ad060234fa475c0fb08bb0bbc62182b51ad211742a288eb1c211c863908920843333ec67682191b710ed61da8b3c892f125c59b8d031a392cde69c8eb495f745642204af1804a00ac6874aa395461c7438f8ad695472c6c3928ada95072b5c21e8ad894ab097472782589263357c15e431f863e0af2460d1590b12437a023c0471182133c737446188c22d22460c449008f295468b8e7f1c6224c46d48a831cfa09c402388c11cb12a0e4988da91cfe2b141f78e789263386c4988e652156295468b85fb150524c601a8930950739f413887c51606396252ac0311cfe29546d483ef16d639e252ad1a50a8a39fc018839114aa2d7473c4a5580362fbc1f183e91cca39bc0408b4b206e40bc1ff8fed1d720b1a499cbc900e124c673f8b6b07c639e2460cb0307ce39923b0ccf5171e37ca39dcf77077235ba35bc3e71f2d16862d0850909fa26222d0cee91639131e11984c70931144e19b8a5485b321d40ff411982320b62278c9831756228a273cb7f04a10eb624a9144830b070400d834b22ce420404b8fec8167139c2788a12815f03ec25c84b70292070400d834b22ce42040c283ad012e41f47f686b7015e168464485130d661cec0598bdb0d3a223a057c01b03820d2c8409167012e3fb435b84b9029206141d680af1329190e04680c085ab0364322876105aa190a45fc9731265206689d8818835f188c0d748bd91fe358236ec6dd0b99220e59584cc90eb168c11d412182560484784482f806a302210ec565004a08740ec47f1844214723ebc04f005a01c23e2c55f044215041dc88748f17157c43a878a8f1f157c1108b6082ef0224553405982ee016475c462f96da0e8a084c78f021215ac249862e8f4717c46ce478f86ba09741ae8af122091c9e13482568dbb23fc39385a50b561b723b0c01d03de0a82390d0ab1c511afe44190368cff1bd469746358daa1b4431a8ee68c5f025c1ca435b86b6342a2f4c563172d179e2b4908e8b930e3c1c885431df514ae2b4852a86e70e2c33f4203840640e21a3c2f5068707a43b08117192a0cb6037837285bb0b743908bec85bb283c38d8a1085b71e8c3884191a35a2fe2053cff3018101960328dbd118d019605388bf00ca12d446040a78cfa230c3e180a705c618bc45c8b3721d20a5445b873712422322053c4710cfa09c420a87c317fa3c4c199883915f624c427082dc80cb006c03288c90e522a8a032c0a7118e230c38e86650a4609c420a87c315ca1b040c883d11172443c3f387e30f1a1e4c03288bd09fa0b6c1718b3721d2138414788b70d7e30c48cf8681047a098485a88b280cb019413842db981a0cb416e40a78e5a42a445986190bd622f405385e70bba074c1388415117620bc16d88b4832317b445983650dee1774464827115ca06441a1889b17ba17a20c8c8c70bd622f42ee81908687231c33287130a461e3c3f886a9116e0d0c196c149118e328c1a388b5166e0cb408685c88bd3231c33288b90e3217b445983650bd622f42f485dd0a461f0c3e28a830fe20b8c59b86a9183632fa3e2c5eb117a17741388191882a1f5c3e2819111752a0e138841517121e9c3e28a83073622ea6a5c011002e01c2059c04b0165295613e8a5c922b245452a4d459392251c45d8c3513e522a6454827d14da0cec4ad4d3186c60d7c5444cf99b06007c67c4ced9b5a33b41108dce9a43240419d891c82cb06d4048816499d7277c3318a0e89d71aa42754b418b2a2d0263dccf91c020ee46f044ab89560e4a1dacc7b07760ed263dcf8f076e364a59ecd811f7e0ee47c1447588ea2cf25c7c3b91bbd093e127801c946b3b5c1dc8eb68b27181414543278a520c9c1d743ad98f63c62101c20319d507d60fa894e841728d41058f2104263b921d5c3ad075600345c743fd87fa251c4c68593131521367e18dfb07de3f222c3c58710991a362c8868c966741f415c45d58baa08ea41ec6d50da220f2554caef15520b9c5994a9995a22a641738b0c990b2c8c56e82e7154108a61148d20986f262434089769843125409c4bf981a208da5e8cf4f1aae0ee479d41458d6e0a8c0c2814505e20a825e7c55f0aba156c770499f8b2e267a49cc88b127127964f289ef1de2251a5a3c8c50bb2232259fc24b04ad2cc60f4915895f7230c27c88c884df42dc642826e934f380467c82211b6d2686373811d0c7e39524ceceeb1dfe3a2a4cdc99b1ba237224cdcf211d26087c7834927924e1e024a8c279149d22c645584fd1161))))) (q (q (q (ReplayFast.packedGroup 6 0x1862104c7030df60dac1b691a3098d07961d28bf703ca08241608c5883cb0e1c62f91ab17ee07941318c590abe3ff41098c47070e317c1d281df06d21c3437d819b03460d9c5b18235055e31241d4848b0c32164443642638426311c1c3826318bd07961098c47070e317c0f28263855e20bc12e41e5874a31642ba8bf70abe3ff45e38213188e0e1c62f82a5188a00ac0ed87690e7216643b387730196077c1b391ab231a1a745b18235173600fc0f2885f13c2231c03a8262870f2fdc7fe8bc700560e942b2838718b215d410481db0eda200c1ca8c532396311431284850c8e11e462a8c5b0e8608646274485874a2fdc1c38c5904123ff45e385650426311c0ef870d0df60d9c2428479026e2d8c11a848b0b22186467544859ffa2f1c1d28bf7070e3164104839518a6472c62280cb0aca46ca1cac3a517ee0e1c62c82091ffa2f1c01581db0ede1d643b387c70c4611dc28e884520061b0425e84f502ae1b5c62a438797ee3ff45e3856505820e1c62291cb18a603341ca438797ee3ff45e382c10aca032c1c38c53072b11dc8d94387874a084c623813716c600fc5fb8ffd178e0b0449787670ad21594015836906da12048e283951736003465091af189e312c5b3838700ea30e2160d1c70909084e1098c591ff20b8c0d4819b238e04e2109c2e30352066c7fe8213235604e2109c213188a3ff45e391cb18a6317c2ae8687035e205c3b8874117ed084e364849d074a0b04109858b05c6077c1b58c5f0d461a1c11989c28d930a3c1718c6923560ae2335c619028d197e036806f0039128e0dd84a3138a25045eb89be864b20f419245e39da23f046c08fbf1f0618143e2440d90961032049c0b70125019603288c487f30fe44ec45db958627ca29ecad113ce0a0c48944ab94a2278c13c890e88db12ac236889d04ee226a255c981128a228c4c2866b12d111b61418bd887af241429943a78d9239da1d0c5610bb619221cfcaf11c2a008c69242658bc20992191d03707fe2d2c7f28aa6857f188c3d7407980c60fb41f78039057e01e41918b031f6e3ec4264838e86473e2410c8f86857f0fb41f78039001601e603c8b03174901e62468fb680c736e401c80791be60fa470080631bf608662648487072a003c00885e280c7018c3858e0880c708646d2802b00f237cc1f48e010ac61e8c23b84bd0db21dbc3b680630eb2200c8018c81115d086603c8df307d2126c70040cf8ac6033a03cc0790645000e001900a80f300e45818de300f2451467d80410e16002c1c8838f1c1237ec00780110a8a151c26483d708d638041fa849f057e086449742bf8ece1db439a8803074e14f441540798926382436c8063090237ea031c76d1006188c415848d1c0100e603183e7073e197c01c82bf0b8201e4191cffd1b4901e624684d1228a2cec5b5800b088215142a38cfb1c12003c0088dfb07ea11b423586d9097a127c25487671bc6034c39a87ad00820f3c1d0807917320944191825c8813055c07443cb805624bc8d984090edd0e7e5ae8039857e158c0e3806307ce0f8c2e083891c0200d48828ffd08e212042498ba71cea3f0c7e7802b0db21e8c311876707961d8c3e3873308b200e424f839f09563e22279c02b01d61b943b686d8857f018c1f18ed700c60f9c5ae8ff709a1018e76182bf1bd60fbc7d1848d09a245145b5800b0a8e35d40088f9d08d612a47bc804100c63c5a15fc2bf1ffa398215fcec3220a00d48c68fab16d612047d18f9d0d8a1e8c27982be8f474734216465f8f460fb432f47a38d6e37ca07bc65501ed1e6e0e887a2889f20fc22746f586de00ba0a6c14d1c45014e0298b388de706fc4b64669934630da289c1bd0cd10dee814837a89230d9c4a1432f86da124213fc1550d7a0cba07bc30106b21b72017c27f01ee00bc0a4c5ad00360c0466a402f84fe052439486f5005e38cc6c480f70a2609f448e86f3114a1f3c1778501037e138487488f5051e1e6c3ab47cf805e144c13e86f3114a09fc0a48729123a38cc4dd8bd68de71bcc13f81490e5200bc289827d123a1bd407b8e3300360d5c7088b2b012e133427e89bb16a91bce13f81490e5200bc289827d123a03dc00d833306760cdc595825d114a1f3c47a451384fe052439480f7005e006c4688a5d0de60ccc289833b1656097451989590f9f025c7f1829b003a0bfc0368dc68de709fc0a4872914ba234437a80f7005e38cc6c4801b0de625641ab8e111656025c2668433196221ca379c1490de61bd407b87cf14660d1444f8a1f05de341244fc02f1c6609fc0a4872914ba31bc6c447cf805e38cc4688d890e3e1f420a4c0f7005e38cc6c4871f04fe017c00d814904fa227c4ac8619152629743e78a33166f04fc19a8780952703dc13f805f0c3216a4017814904fa227c4ac861d082a38cc6c4801b067614043808bc321da0b9c5198a1f068a2cfc2274935831e1e0248acd591ad9227e13f80f700be186441cd0ab1c21052613f814911ea20e444f87211239227e0178e3306ae362407b87371226123e6a6848f1a1520e60a488f504fe03dc02f861d082a00bc71981bf1b121c7c452813f066a20e448e88758a02119638084650fca08f43ae893504b120e67148359107230b404684e302a5052613f80f700be187420a801b068a052445288750f9e20e243ac02f1c66) (q (ReplayFast.packedGroup 6 0xc3c534872d0b5a299c25b8a650dd235ac52f430f94ce03bc09288d5148a074418780af12b6323c07b8a6c860b03bc46a8a67024a29141828a6903e20744187ca3701de0494522833713e229b432a8d4c860b03bc5338125148a1c9446a8a53087212dc8bf8a650fc646643df85dd0bd6297c05190c080bf017c30e42a986b229d47ad834909c1083e28083ca81df23541878a5f14a6108c535810b14ce1c740de85350fde1ea41828bfd148a18a44d7845d00be03bc53682ff041e256c6a680fb06ae0aa42d4858c841f0bfc46a810b1ac644741738a3714460d1429340ef94a6299c46a810b090a0fe42c580ef0cc2083c666445d948a2354211871d037a14d43f48ff10146224442486f105ce017451185070122256a182ca6b14a6299c46a81bd0e3a0c3c52f8a6908ba1c1c18289ae861f294c53588d514ce1c7421c917f0fce1edc187845d060a26bc03083c08bcb0d3c15e4305860a2d6222eca690b22235438e917f0fde1ea43f488050fce207421c86e7148a1a04035860d0c520c4c199863d0d8e26bc5118a6d0cfe13846a689f0861f299c52988d514d61c748bf87ef0f521f9c40e8439021617ac5fe8a450c5226bc22e8a2305ce0c3c3458ad50c82162c31e84851a9a22a222eca6714a62354535871d22fe1fbc3d48bfd148a18a44d7845d0bca235438e917f0fde1ea45228629135e0bd402e843902161a0405b8dc70e4231344ad8a6d0b524474443844f146e04ec2a7445d94ce29ac46a8a450c5226bc38e85e5124e256c07d872106ae11722f2c5e512b60cec3908a6c8bcb0ccc39088ea8bab196c32787ba8b971c548704235846a25d411d43238c7a1b8a0cdc19b0645170e0cd86448243066c0904059833601620bbc19b02ed154e0cd8634823f066c08f4529833617520b9c19b02e503660cd80d8883b066c75c43db8336172a1d7c19b0da50e960cd8aa6864f066c3c1403b833600ea179c19b0ced0b560cd85c2853b066c1ed42518336154a0fcc19b0a5107860cd83ae8363066c0d841d1851210f4340407f8e5a1a5403f829d085e1074567407f8e5a1a541388c250b5a01fc0f0807f003609c42d3872d0c3a423434a8c250b5a2aec1288a7503f2287425b81d084a30b5403f82710e5a1a5412885ad13aa162c25b89d9073634ec3e087b707790b5600d82710b4e1cb430e908d184a16b455d802f14ea07e46e08ee484a309e40308d4683c320ec09384b705ee07444dc8a8f143a2a24545827907363c3a0e8c1d11482291c52586e9148507460f081d113aa277437489d283a309e40e841e193b222640e8c1e11dc901fe1388c250036169c396861d211a240448486951206233c53a84b711c61794483405380a601fc873805304a6462c0e8867d04a212dc34c869b047606ac31b851b1876112451382d501f20bca16ac449144e051c78f425180fe014c43041d184a615ac2c640538336094c03f81d10382025c7f680fb1e5a0ad4319825118ea347c0298bbf16f60e92029c253056a074404b807f1e5a090c0cd81c100fe074402985f722b202c416a893280a7066c0e88fed0382014c06c84a30c8a2f2c027883480a7066c0d080530466170a128c19b0c6607447f681c10cae02bc34c86930d361e6c30c86f9064e11242e8814b0d6a094455385c31182014c119469d8a0206e4380903d0e7d09460cd870f04a119ae3598be48c9b24e444589d28c37066c30d462f801e006419646259fda128a305ca6f08811666121825686970d2c19443cb8fca1d743f1879307961cfa28ac64f0cb6155a263c4491e71128e0cd81c114b112461ac86ca865b182c758411793ea07a4382823104e6045c196448f8b223332245c357091d12163e183f885530bfc1b0854d09321f0c87484cd05522caa236c11b1c3e357a1fcc19b0e52359430c43cba38644420f8c301068a07c21d2c51513290e1e0cd81330b850db62f590df1dd90da61b48e4b06d742ac12e43699c1e39342c5836d1a122c041b58e47070e366c3ce83e70ece391439a8b0306d218bc72143958e5e0e8a1c3c36b1c8e0e1c7248e0f06da3424012858b160239340ed87670e6a42b42a283e31c8a2c0c81b88931c850dae726836b070f39341c38e4716ba0fb46cd43879c9a0e1c72683691c8a2d741f38d9a86d30db46848e0f16060da21b6c25d033639341b691a500622dac72483e31c8a151419143878c0a389a1c2d1a5228a150c5b9436d806239347238b6b06d70fa472443698f8a390a083c659020d07c647f86730ca233f468281f10cae193461e436780da04e20b3c6a90e32059c1718d1a82cf46540b3882701c61e4c3c382b88653090c19481a110310b06036806f02a109b60f5826c854b2cac430825c84c7308c22442138e821db4401868708f21b1429c42098d0e011a0f2c76d100606ba0d4c5650795068e0af80e88337066c0d1906c8337079438686fb06da0d9c335819b074a077c1c241a383360e940ef81a3070a068c0f2870d0df60db41b3866a83470db40f283670352051c0cd91c7058215a42c587030e1a1bec350848d092612d4017896f0c3a066c17181e503460dac1b68367082a42b464b849108da30345d08f0109460fe464941a985fe066e0d4819b041230848e381e5074a077c38686fb06da0d9c119866a8413079438686fb06da0d9c10481472346) (ReplayFast.packedGroup 6 0x398c05dc92f0ede1d643b387c70a3a10b427a900280bf017c30a8617238e16a42d18ffb002242ac00d8259017607e417982d30aae17440f040bb8e163fe465d405f80361c2c5628f2320da11c47fd800f001a42ac7fc91c71fae21942d485ad0b4608040b4906107b602ec02f873103aa10642158e691d963ee47dd8faf1efe247c48b80cd0c46033c1cd845880bf25fc02f43db90ca2b143858abb00363c8c214844a80bf017c1ed83e088533fe4855906d10ca2b143858ffb001a05a48e384191d120f842148b5082d3006c79191c70b52168c10085eb02d2269409484610342104425a91ac889724b42de828d916213fc284893682d31a543988fd701760754215893704ba0964199823d1c220d1445588f91742059c888813f0f321d7c0b483ed051910ae84f81bf051a10ac48e825d1c220d1445283cb11e90a367348ecb1f761dfc7d741d58bf62424480842b1e3e3b2c0ea828c863b012c20e42f3863a0bca222c02d04b9109601e88608847471c11843f797560fda204cf0105062542169c2d305ae08c21fcc2510b650f7e0fd812c879f028413d410b84be042c2f843a39e523c9c1f18f14870741d48398bbb03f500260049008870300248cf41938012064a1bfc0090fed077600487f2833700243b24131826204bc11d41838382060c2b681a103f641e20b7ccb30881049e7d38f9b173a397a02cc16f00b1024e2048098808b00f400d802d1fda21840938440807b01ec03e83a4804f1f5c10240218042024a004c70b0a4a14840048027007a3ff45c6804520da45145c98bb5169e15043b387350f8e0e8c5d18391071e00342a183b1085a12a45d64045804e00f41e78027007a3ff45c680090a420dfa01ec1dd008a42ac2918b5d220a12040cd8381007a32f46608cb7180a0f8c2a08c990a4e1d9a01ec00908aa1f343b88383007a129c6654383982a150466b403d8012188c02285210a4634041f18c11180200f45818bfa8703066c022910509022d747fe90ab001214842918beb17ce2f7c5f0862307c600f45ea8b031799066e882848116ba3ff400485210a3e066c5f58bdf17c2115436283e30f920e0c5ea419ba20a0e040cd910509022d7400485210a3e301460a8c0b08aa1b141f187c918020e0e3ef8b4b02ae142a0cdd10509022d740048cff198232dc0229105090242b42a2800907c634040cd8c98870300242908c5d0f462d6a1bfc7a317250776238910482f700d42438390808b00240138445006a01140bd83910a4211443d1837e808b125400584230701009e0138425008a0fbc23d4045804e1094022838104320f9c1c1404587de174c23d40278012009c1ef804507f2115c24081dc8847122457a43f988961494271849b0432121c1fc8bd520da0e3c8a283910db2327c2a38b6f00221d9c2358735074612a4211404587be0114013800908ba326422a87cd0ee20fbc64d849b17aa1b64600445d87be011401380090a422c0c2a9854b0946158c1f7845d196e302c3d18bf088bb148c28f850f08b9158e25a84a38a4641b48a2800b197a128c5b8454b8a42148c28f854b1669154e3da87b10ee21cf422a83ef07f232dc36c849b17bd152e290851f18e511764cc809112550f7e1f3802683bb1494605845d03b9011623884570012009c2928ffd07be01146058be10db211761f3876719361cd4581906d228a320c66583a316ed01162258ffd09a241b410c8b6b145a151c008846b0952152c22e80448a970f9c1fc445d8a4a1b641f38767193e31dc4918b6e87bf009c004845708e23ff4291845d08ee32dc602906d0db22dac5168cbd07ce1d9c1ef8c990a4f1cd458184a3a36e31f222ec00b17bd115e1f78026808b0f9c5ea40278012009c2388045199e11e47fe8bea808b305429284d120da2dac516800b0a8e335c0088b81198211ac2a084a90ece248c64640278a46147c0138c8d160632941f28ccf091a2c9400584a91981009e22b8cd70012149422e8ccf1ffa2fac60a802702be01146608481228a28945c0445d8a3e12345168b0907722e0222bcff90ad22fac2688027199e057c7fc8beb001221946608045808a1152211cc770432320a1fccc011816086460243df803e2dc21e7c48117590dfe240838082ef21a44ee8279149500266718c1902ee00942b183df177a42ac66e8221202e0dfc8558cdd0a4a148429187350f5a1f1c1d18c91160632a488285c1079e11c41f1800919a6115c2438cc487bf0f7c66e906d1ff211c402383f90ece1f1c663848119890fe60bb8ab518c10f7e0bb837f0a4a15043b3873507460f9c6488b03195105de1ef8b86810b02140bb43df87be2ef41f78a2d19a50f7e1ef8ca916ba0f8c66943df86fe42ac66e8b031922306463086050f8a2e1c856854503350c962a5869711fe347c2b385790aa50c3e09b8f2e86130fb41ef8de8860b0bdc2ce839085ef002c2dd4145828a0aea16acd8f1db61e3c7c5427b83762d920b8c02d02e20b520fdc01b00de01b425141278036100c02884a281df03bc093830b0612229c52282e314a623544488a66824f294c07788d502160c144d7806114ce10e40de830f148a229c597910f0d020b943f48a231fe2044c17b867309c203040628a3713e2023404d83371b8e2dd41d28a6d024e09ec0fd8324861f04940774305860a288c52980ef11aa))) (q (q (ReplayFast.packedGroup 6 0xc38583eb07ca0c145818074819f12d400540759f523eb411080ce805303a4001870b1c063b647e88fc50016188c238849506e639dc7e680cd0052127c22c87cd0ee215043a08d8d026e3d42014c0cd07163b6401481c701a20fa477c88fd1b1a00fc49787670f8e01d4399842d1e0601dc25e80071f4903a625484810b91000e1c2800301d2441412e40e98612000c882800b10f20e3c2a18391001a0ec425484ad095e049c6f783e71f2605fc20280e8824f0c240019105001621e41c78543072200341d884a9095a12bc201840101d3049c03cc3af02e5000e184870b091a000c03c8ed11db62c0c1f18ec680f30c24246800303aa101c2e083731dae1204074862308e23a5430280791d5e1b1c1d04079891a000c1848ecb00f242b42a181a883ab12042468079000603a48568543095e156424a830903b22c0c0bf81d5083a2d2a0ecc003061207641f18ebc83b301e48568543035212042468079000603a48568559092a0f8c6918e13173e3aaa0eac39f1c2a167c75640e986123b4c7648b0307c63afa001c70b061211c42408495091a0dcc03c90ad0a8603a400181a9895e016461384b50761000e38584950352000c15d41a98e1627ea001c70b061211c42408495091a0dcc03c90ad01d22c0c2ac81a903aa076410983691772000c40b8d0d0ee24152109c02b0b3e02ec10090471141076658190ad0ab2011c06683e31f5635dc7af82211a6d075623881d5008e363c10a8fce83ab188c0ea83691a5209020eac829102e1dc482a86d91a2106a623881a91f8639c47e38d831f363da4110802b0b821b1c2f48605074506a60d483e31f4106a60d483e31ae106a60d483e31f3906a62a0876b0ffe088401286c503b21db440186490a7214fc0d483e31eb906a61108c7107c616440d48e5c81d30b4c7338fb51af23ebc7d886c50a820884109876f0eda3d043ac8803087e3ccc15181d502c203a2169caf1215a15142ac82d307ea011c7df8d81019a08843d58f4703b20a4c3b381610f8e3d9c151862b056621147cc84bd205d0fd6856855905a62bc436283f51a1e1fc473543f587ba02ea169cfb71af639a410ac221048101e62468481061201e4093c12707c60fbc6f48b031bdd049e6fc8faf07ce2c0c7cd40798e160dcc24a84710612049c1cc807907c60fbc16983f5042a36c45818db2842b085405d43f59bee2c0c6f642d39b422c0c6cf4215842a08846288cf507f633ca093c70b07320dcc03c8bcf092a3f5c246847106120fd41f382d3080e049c6bd8b031ae5049e311847108de071c1f3838b091a125424082210a821d9c3e38127093e034428e85d70ec615d42c781a91c39101e7658b031d81049e09384591606033473443f5979e368c4d382411b6d0fb625a83e9a34a150c8ed4309882a0c241b983a784e2133a1cacf111dc50dce2b4857d1ff605ec00684b323590c263859105071e0e44005887915ea41b48a28fd70a86156400684af076212a41ca8373074e0c241f683e91bf10dce1f68db486130fd41b9860307da37fc2a0876b0ed21ffc39c859b0a7617a463883090d82376c203817287eb0fb46fd43a7874e088410d8d48874f0e6403c4395801641b48a28391001a0e3c2a183b1095244141cc807907760dce1f68cf6860b1c2c7e08fb9060a11c424084951f6602ec7364305871e0e440058543001a30747d942359b0e34546ca80bb1b1906b650c8a1110e627820bdc5b500be16ba0bac0350365053e2b085390c8e1b143118fae81933acc05d8f6c81030da436383a6809b3f046fb80291f7e301c0ed86050ed61e241f78fbb145a173c2f1859300ca097c11a4043860a0bdc5b5838f0992132c008854708fd00f601e91ab008500f6516863d007a010c0209145090201343bf8ea31b5e0fbc753404d9baa3d2c1f78f48807b010c02082bd145a01348828471215a1524018803d0246218400e8441083a03241ff84f31d463a7c1f18ea680870af40ba8d5d1eae010c7a9803107c63cfc8a291a50a8a15246a19037205e020468c804d035a0ffc0a78fed0382036423141759d52010c0ba8f551ea642ac6eb83ef1ead05d60218f53008208840ba8f3d077215043c587670bf61cd41ca417596063cfc1f18f568087010c5168d5c80872b147aa8ea9091a2dac268800b0022151c2a08f4d08d61d9c24f84a90e6a46dc79e404182ea010459d8046808305d45628e4102ea010c71c8e3f06e636640bd804086e705d41f38e370432174c71d417582ea366471e83ef1c8105d60218e39215638fc882918d008e12040204043882a1142020c63d1c82010468391a50a8a00f45ae88611c7a0f8c71b903707fe3f941d240419c76011c0208e3516061152020c3b90ae60104021873506e61fb471083f502ea11565ae8e3707c638f2021c3b90ff2010c71244519c8238e41f483ed1c7a2d746cc43278b12016c193444b86ae38445958097099910ae392880083c31b4436a81e0823307bc08c442980be09c21f0cab90c3505de0bb89711185000e2b28623177212fc40688170f8e1dc4001845a814f029c348431d89fa281a026cc27009a0c721edc303003642ac66a4121806604821e7c04b08250e6e52b83cf122d0b4e7d38b031f7507e600d886e83ab3d8c7b38f611d5a02ee01580ba82d336ec6d38e0b1fae02ec6fe40cf9d8a) (ReplayFast.packedGroup 6 0xd4a016c8c716f227840e18109143200b44da820310c500b65bc89e1037e070c0168a15021228640f3c5e11015070e0168b7915d506b627e8de4805b079c0848a19035a070c46389e1037a09d43f187e90f263fc40ff84090bda080c0e0885d06ae03ec6e3805d1792048c01689cf0d520f348838d2d182500b61a5802d22cd080e42e833317e60ca41e2829b015a26445fa41ff918e06f40f38109143209d43f48ff1038627840d6885d10c62fcc0e08dc701f60174321916683cf10cc46341ad8386231c0848a1908660b8c4f081ad10ee0ccc5f984090652090c2f682550536025c18641e581621104836827083ab28640ea894e83b311dc3fe41d5942a27840ad88c683a72abc0638ae680e70d6414c8073098219e41a441c990861122001c0031ca106a62ec85ca834702840c3c3c700d2162c3f190411b8a08da0bfc5e10e9a1d44820880904ca08e4308417586f243445644173888e106c012416f889200920b4c8b7138e0a244e6401380be08ea007c00d0026003c6af4161828e08ec118857f03fd0576121802e828b092c195412f89724512094ca0f13be21b45aa4127882a133c2058418821728b41d6818681db0f2c74c405b882a016a074c03f04b9039e0f2892e80a301441e740cf8476017c34d80c98ace1602012c0c910ca00040678d471e423a4c2a0876f0e8e00941ee8c331e1d032606480e709263c92073c0c9019e351c0748e93043a3c1c24a8e2d01ce24ba074ce930aca033c6a380250eda200c3b787590ece1f1c78e8623019211c424a848d1c5a2ffc78f40c99e3a033c6a380c91e4a188c74980250aca3ff471680cd08ee03a43b3876f0eda1f1c3ac8803108a03b445784bd02ae13d436085191e3d03a67fe8e2d1d26032479280cf1a8e08744978f0701cf08041ee80dd84061a842f340c981ba033c6a38e93004a03244ce8f0720da3c843a0876f0e8e30cc0008f0e81933c7406782b11c5a03342b5906d072e3c840648e9307ba039a06ec49d1c59033e09b91c723563c947498565025e38b478380311e421d04343876d100606bc3bc8f1c8193372c0ae82af1e1502e62be817a8167246c58f828915b502663798ba1130102562898068812715fc0bd4081821605b203ec77504a101ee855856920460e4c0078011002601ec224870b02d2185430b808100be097412c807d0126074c35a860a8127020437e908f04e6069c16f82f30571020630d825102f501f65a1861b112d01ee224836b0ad21a840bd861704a208b41c9800f2156096457d8b42805b00b44ca40799236247448b89011a9e229202dc05b092a123401f89a480b7123400083a7238e15a4267805f08320e5444a836d040e2ebc2d0842f051900fe02d8425007d016e01f803509ae0c3a02bc057020a09ca01fcb5d007e42ac0008ffd220a42b4240854500b601e437f8ae5089201ec83c84da80f72d2c1ab86be80f313642de8b4a80b70004855803509ae00fc7fe8e83035644142408ae3215a1514817804500b609c4131844100ef223c209405b899e1124010403f807e00d402d80990916441202dc07d00f600ea01fd10509022d7400d803509ae42ac000803f06ae2d2c6208099184e34cc02d8c3b04e21bdc0b7405b8666006c22484cf081a0f74571804513ca01666bd8bb31f6d0116059831d141900fe856854716ba3ff401a84d702ea2eec83981c1028900a606e8c62804339a47a18faf1af63edc6738fba802b280c509850313f9000e1dc83b71cd50006000910507da00540b48003004200a4795821b12f900a6001816900020054010827116ba133c182402184e2133c76740158e16000c0b480011ffa03a40228035215a150c2578b5d220a11c42ac8549002a2c0c02c81a900423f440238f7502c200a2010c021007e01dc02d8e1902c23b6203bcd1502c2363202dc6e3004a016c28e82410101016e47b822100b63f34699812880b3055c02c8029007e00867598f731ace0884010403f807e39ec70c8d15010200943f8403f807e3b645cf8d2a807f033401582930b3e3f341108d8c805336547708fd3008e088461540219ee203241b44015800603a406780e9000600047fe8e731daa05a47e4910508e22d7401a83ed1b0e1504110876f024e1d642f5801519be024a00ac00116ba000c0748ed502d23f2488283ed1b0e1c2c7fe8e730a821dbc3ac8fc5215a15242a18471006a2c0c04980151a6606a43718095025100060b48ffd01d2000c0148b6b091a28b4006838f001621e42a18dfd1daa39cc7e48d87095e0ec42a08221095a1dbc3a3874b007e17ac0008b03080601e47cf8f6d00ee05740108f2880033f247d980b907760002067c4cf019d00fe00180e902d200a42468a2d16d6003c005838f0a8a3f246c38ed50a821dac3c482211bfa3ca405b803f04be0a2c30480cf88923eca01fca5503ce146a014c1691ffa03a4001870b005200fc7e58fc9019e0e146c340cf9daa0884067416986e641b2067ced51bfa39cc03ac479125e1dbc3ac81a2807f00a407480030e16002c238849506e6033c06883e911ee3f5c0b480751c3234ac7708e8d0c46072401f81731d8a2c0c1f58ece82e703341c580770c4e0aca03ac00b092a11c4001870b0052033c1f480e906e6034447b81691fae01d411a41278006110420c830480eb002c1b9849508e2)) (q (ReplayFast.packedGroup 6 0x4a401685310e6e18fc3f389cd103a1a2c10a89c08253023c4a680af139a02b450488c5141e06f402289ff144e0ecc25b8a048237023c13740bd811e0d444a640ad811e2534056835113bd02b6462808f129a283c0de80fb0382042450b814b017a289c13a87e91fe206040468717008a27fc27c801b0ef626cc2e39081012e27347f6833703622f0c08d80ad05c601747ac40bd811e0d5c4a6408f918a055c05e808f139a04fc50782dd1dde285c309886d0f01023e0948a05017a00b4332804513fe23140da8143142e283c277808f14120b8c0c44143941e184c02289ff017a13ec0ff81c50c7633aa05ec129140a01144ff8a0f09f611240a18f350e92277c4e0909f0fce1f4c2268a09018e051c05e4143939a04fc224804513fe283c27d8157118a3bbc50b861313be21b43928153011a0d648a2820c8253065c50b861313be01144ff8a0f09f623140da8157213e1fbc3d484b7041e18ec0a181c50251083e0cb8a17141e184c4ef872502ae23140ff89cd10da1f420e2c5c5028d065e5078e990fde1ea40cb82e305f62e244ef4197941e23140da8eef139a01144ff8c17138212dc01687b31b5618ea0c4cdab008a27fc27d89df0676062483d4141896e00b2022c19705c6083c0e28a0f0282285c02288c51dde273419f837c832f083c5078141142e011474c87e7103a1e3425c802d118a3bbc08189cd096a065c19f8a0513820b448bd9000841f01140a08a1713be0cec50785010972231474c8bd720f618ec0a390ed139a0d141218f5a808b25340e080fb0282006c1ab82c7144e011410782e30436042e01f810a841f0d444ef8141142e283c00d8bc310ee0cdc0a389cd06960f148b3829b015a26420c4c0c7028d0506507829913be1c94462814106660d741a6829312990506507829913be1c940a0820f118a062435886b302122824436821312990a661aa86eb041d0506507820f0ca614444a6850d1412050417e894d118a277c3928781066621b43598bda85271f444e6420f918a283c4f782dd22fe1fa47f88a27002a184c4ef8109129a0244107877b10da17144d9426f82122532107c725036e0dbc4628a27219214cc0a387e50b8a1d7418389cc8347068c41241d389c60ccc86441a383460ba4474801b05c601b454c81d306b2079c552820f04de18bc498863d0baa02c40b9828915da2a34333848e84df0ba400d81d303ce2a944748a99087201740de80ef0eee02842f080c50a2e3fc457687e90525083e0e98dc32125079e02f841f0909074e47482e9153210e4037806d00ba006c21581d303ce17b43178fed01ea083c1ab81f51a1609b6271811a841f079c55488e9153210e433a870111d206f4274820f155e09bc56341e785d2074c02f842b11d2017417180ef093202842a68d4d100e19d20e9caa911d206f455281d301de1ddc0f341d3954a23a454c843903a60a240b741d385d210ac55488e9153210e4036801b05c62bb454681d30cce16441b18691199a1f8c31e819b1a9a17742ef86750c5e2b7c2808931228e0ccc13641a385d223a400d82e31b8e0a2c33a8aa505322aa428081a309d20c4413641a385c6068a14cc8e905d20a2c55282e30532068e077877703450a661ac828b05c6315c11d85c50baa2c444d6429391d2460454c428b80be31320bfc17f0ef509be1738a8683a71a9c35481d284db06d482b875b15de083c55740e1852e0382132c26509e1082e3eb820a84cb0fdc5e042519fc228ec13e88fa823f0ab408f825c8497303c599423984a60af2031c0631c0d08de2848858846b45ac740422d836a02a604881a8802b08840848015044202a4022422189be0d64110822d09c614143ed89fc845b252c110c4ff09c6252444d86b10e161b8c36d901506661cac4a681d11289087638b893522c5086e07d8f30842b0bc46b44151807e384208dc09b1692160a019c345052a046c70f8119006605442618b68840f2d0459141719a8205c48b342038d0e3b420ffc1ff09c102ee23980ba83eb0bfc1ef4101801a04020f2c2f90bc907561808490839f04441b341c3801a09b20cfc05f1241051635d8144832b00c467c414386de0dea09dc07b174d03d600d8d5e81e317b413740d7839e03c205eca27004902a61ab82c6805b2844016894f0152273c09f80bd14320ce438b8781118d02a605489b5017a2864016894f118e11a40508a1522c62ff420440a9817a286438b802d129e21741a0824313c2075419d88c7216a42dc4fb8199034e02b405484271ac60b8c0f280f50272017449340bd805a253c1018a1505ba050c1a688c70d9e02f40e189e1040e035c2e3813b032a067c50581f5164e119c3f287e905c61d747f88f6502ca0174807420784062854463802d1562253a0e1c8c70286080c50a802d129e0d0455840bd817a2baa0a1c02d129e050c50084fb139e080c50a81b908be1f943ae8929067a184c4f04143939e080c50a820713c21b3c463802d129e11a427f89b510b61f8c31687d905da070c50586ab02860f0c4fb81f783ee4562103c02d129e04fc10182dd142a0cd421884ff06622f0c07182e306b21c22101c02d129e231c5fe89e10e4a081c6cb8202842705043c0420397fa2784016894f0e4a231c42e841f194e080c103cb37139d080e1ac89790d660c9437041ff8cf20aa20e1c6b10a1a) (ReplayFast.packedGroup 6 0x40c6e3888f18f242dc8718079047a32e4141801d92ee2aac7778adc802f17b40bd8ca6801f2de405f8997001e00bc27684e9155601bc00e8a8900ae02cc33380170e36240456b8a83014a06f434887e301e62b7435483810c7e13e42ff8d6c81e70d64079817b02620af2079c3590e4e175205fcb79001e00bc27684e9155601bc00e8a8900ae02cc3338901020612d456b8a8315a606f4348810d0fce1e3405281df059e0a3c15b82b515ba0d5c43a8292814b108c119406f96f2029202bcb7909da0c040a88b79001e01bc555801d151224040178017052606d409f80bf00ae42d425b8acf15a6028c2ef8ebb15ba1c54275405796f213b400e802f00ae07b40f5806f017e091c122826906c21f8400d8c4d01ea30bc099829f0b8502fe0078b7912020a4c0da806f1556015c276802f045e16ac62b87bb15ae2a0c0ea855110ea42d41978adc80df2de4274802e80af2de42768b9516f213b41808422803b2de401782c909d9006630388ec802f003c5bc8ad8801f006c1b786f509da003c0dd828905660ab400b801916421c64354806f011a048400e87990f261e543a887a10ff6058c02b823d160a028c00b81bb0036045c20d898b05b202fa02bcb05014606ec1af80f303ba106c2ee80bf02da017462b401d824201bc007828900322c8438c836f05660ab427686f5003600740b18b0500ae17740a680f307021f8c6648b18829b32b4135824a81e744f454e87970cda053202bc01b0dea0dbc276800f051201bc090801d02c60acc156801700322c8435480f3011a1c6402b913d02da1e5c62b841b097201744cb8b1909f20c6202bc6a9047a094c888831713160a3c02b82b482c745642fb8189166242d40f5862f0f2e091c1298d5f10e20af2079c0a3220e17dc582401d86de003c15982ad0512006459086a9002e1bd40b1831b047a42d458280a30dea0dbc2768121001e0acc1568289002e006459086a902c60c6c11e913d216a460c14781bb0e320ddc3d3835f0326007458984b701e60ad41ab8b190836358c14941638242003c144836f05660ab400b813f13162c641ab8433098d04861b780a585fe13b2037c36f014a0a4c037800f0512006459082b3055a005c86e8117827e44443cc875f0f3e2c62052c36f00da13b2037c091001d0076007828906de13b437a810d05922a7200cc36f09da03dc1b781090526003c27686f5014a0ada00bc337066a2c84084898a801f058c48c836f09da1bd417f84e911ea003c08483571a9a03ec1c1891d0c7a245c27186a90bb215da007c6f506de13b427488f505fe045c0b189190526003c0468c41035224741ac82b70542193c09082bc801f09641b784ed05fe1bd400d82450032003c00b8d5e80331bd41b78245003613b427488f505fe01bc00b801d003238a448e406f85fe01bc1b08231038741b425c809280db0bfc1ab814280330bfc08b836f003608f412391110f261e845c489bb003201b45ca81ed04d230bc09980d880db16942d8829f185d006617f8c4d0b56006200bc01700da0cb465681c282c706fc48b414d896e2c4a079c36f0166003c07184ed0dea006c0a680f3055a06ec144879701f60a4c19a813f1c0a1e9c3af809102c503ce1b788e5137603cc07d88a481e7006c37a836f09da003c0a688f50166199c57981b7066a38143d0824f01e60cb2127c5dd070211f448e414d84860d140a681c3049d0ade1ac82ff056e0ad444285d4814b0dbc05982890dea13b41648a9d0cce1e5c0dd827d05060a3c2e2835905fe0ab409f83351c0a1e943d082cd0f1a1e4c08682cb062a029411e85f51e6d0b2617a811685670d142cc86f4855b2aac1448abe8497471c119420d85fe017c5bc802f0bda329c5bc802f041a02b62f6805f068a02b2106c20d16f200bc2f6805f003610a422080b122b207ac317835704761114312420d8852017c5bc802f178a17b420a824b0c5e0ab447386f30562321443a820c85632aac56082e715090ab6119823b009e03d401e424b96f2222401741d5855a108c1178ffd00be106c223801b005e07ac15885ab03aa12e46e384b70e16265c159801904950ace28d8474803300640088c5720f2043c2aa87ba85630ab40498422855b017c60f42a98a5e35b203ec5690b6e1a7c03e85b2844f16442ca802c844b009430283c884471d841f3873b1f2d024e2b4809281ff03fc11182251af903fe6a982271e89037610080ff01ba0f7207fd1c7026e266a06ec0dd1339035607f80d48533357c3858b8281db06e4076425184a228c44bd8251156d060e07d81828527262c452828912ed09be0cb8e6a843700fc5db8d9107de362c24682190016361210ad1a50a8a00c401f82591a96072c1c3826317960c82109c29b0d66092432f420f93760244106c96b12ed05fe39180a102fd07e642c82e083c7251413c88a2838b2c6c56d8ac1213a263200fc01f1aa90606224818082f715fc0e285690a5603dc0bd41c580f607e20d8c71709fa0b220cbcecd1f7e3ec405d8fb6831307b48ac4181899e00920a5cfcf1b1e0ee47c54147817637ba05cc5690171050e07d81c1039e213c03781e282530f84653411b891a146a05ec44104e1022e041808b082502b61219117216a187a047c1a12251011602289ff011e253450780ad1412139446281bd01f602f44ef811b142e)))) (q (q (ReplayFast.packedGroup 6 0x5c4059c109132502b658d84bb05c600240518585022638340e5805d1546005c03781bb015210540068681221e1bc419987e9160e3fc406280c10fba026c52d8091082626341638b148147005c004811305c604b40148aa300de024425d810320f2028c11084ff1ded028e004800d0f22015c2708295068a130a02bc9c905d62b02014c94705d6263200bc9d300120b8c00b802901a2161405c88ee8053240456b81bd015210545518adb002e14d43f48ff10fca1ef400489d300ae17ac006802912ee141c02e81cb09760314053809b014202342098a4101fa2c52014c1bd012213fc061809b08260f0c1f840178152002420a8aa315ae24040de82e3001a29cc60b8aab0a6a1fa47f88001096a3f7401489770122005c06180a1148100a653a81c10a0e00a402e90bd1119005e480911d002e2b7202bcacf1202028c0de811305c6003429a86f10fc61fa402e821120823fc4096867101862904046825500ae38a456e40a98042022c33740a5801a0714586408f801a3392045c08b00de023c2198b1a811f022c1758394811700dc2674081866605e403ec65103de006c236406f91760bac48d4037882a10a2004c9871376002401b806f11ce105421e84270f2e2a5c02f87291fd501be01b800900de04244b5406f8102055c03e8037001226ec00d898705c6003410781e70f2e2bcc3c882b10b8a01e40bf806e81030d6401b407d806e00244c384e300fa0d6c4b5407d89fe239a01bcc85006e239a037ccb114b500de004800d006e25ac19d8863137500de00489bb11ce00dc219806e806f261c17181c101f6073c00d807d006e07d203ec8e7013601f201bc10f132100264dd801b130e0b8c0048a410102321401b8ad90bda239c052897701f6070404781cf0136028c0fa87cb216e2b3c08780f90116197c00940a595b2017c1388415223a02b455540378012290427489bb010232140a8803712ee02a4158408182a2002452089bb0102105421a913f15b10206107897715ae2a2456d887b10fe26ec531800d0e3a13fc34880a707a61f9c0c7809d013e02d43e9882300ce039406681a3094a0202047c9bb190a261c0de800d011d00260a88008811f06c4046806c8013261c0048ad90036079c56b8977190a00344dd80a122c501f64dd81bd001a02340d8400982a226ec4bb800915560d1403e85b9190900260068d3113762a2456d86670e36178401b8977027e00243548add05c60d6404789bd0345023e4dd80a1130e0b8c006897711ce13ec29b805d030d0026050837f00121e14162881e80fb261c1718079189a05ec118407980360b04109906680df261c171800d0286060c0e988e6806f06d40dd8976804b1264655829701c212ec2418e5a80073ff40018d0e80430034012401d86060074010803700ab1c2c15c404381ba3ff4021402189720e4200ec01d09722bd200ec3030972451425c800f20f2338400784b7097241f4447907916be0154385844900de007403c802100fa0c7c0474021804208a4513408f8ad21a7c1fc4079911e2d7c09c8111001e12dc25c907d20f20154037870b089219f410081910086106c86f8528803b223c06c870b001e0072037c4b902b1015626e91870c72170a021ce691f763b2c7d7802f8aca039a00ec6e30dde0a8c5af86ac801f0c0c25c906d001e2cec0e4400f801e28b400d8ffd111e00740008410803b17bc2f98a9a801f12e425b8b5d0cfa0eac2208419001e00745168054801f11045ae84191ffa14b406e84b709720eac33e800f1d9e3ad42ad8833145a3492007c44116ba3ff429680dd0abe12dc25c83ab0cfa00bc6ef8833172233d48d5800e805f11045ae8ffd0a5a03742af84b709720eac33e8a2d00aa00bc02140558432002c58540439f0220cc6bf402f8a5a088c1f38b911eed00766f986b71f79003e25c84b71082003c0e48a2d003a086400082f6803b103c02a888f0a86408a007c441145a12dc25c83ab1752010a006c00f17fa0034007802f0bda0834037801d00f209c40528b2b04ae097412380970882456409a826900760c9c04740a5801e00bc03783570039020625a8ad280f3003c017806f1072007603c800d005e1a84274800d05c6003c106801d18f101e600682e3001e00bc106827119b2105455984e900390036007820d001a0204102802f106e08f412180791a8a18840cc81a1003604141ab83a918850206017800f001a471c6144079805e003c037c5ed227e01ec6534057967a25da006c00f005e17b400d805702521c2c037800f041a015c396802f0bda006c00685bf14ea2ea463691c70b4e091c64a8080801b1cb485284b920e207f40068a61035501be03c800f041a015c25c853d096e00bc45d89d313da27a40dd84f9014a01bc31e8f2f128e13bc77789eb018e2722052c9d1015e264a037c5ed20ba1a940374079801e08344f98add05062472037c61b19b1015e007820d00ae12d429e8115005e005c2f6807900de0d5c0968445126501e6017800f041a05741a28c170bea03c406f858680df003c106801d13a600b44f989ed0e6e272202bc00f041a00bc00b85ed0976015c4c3810300f2035c64a90e300dd01e6007820d0fae35a4708806f803a27cc4f689471a6a03b44e4401d80f20a0c00e8ad680af003c106874f0976003c0178017001e00bc2f6820d0036) (q (ReplayFast.packedGroup 6 0xd5c0f18333096a229c01b882d0fd63a3c0bb40478d520d943c9819b04c24442021c93f19e2251200ec9e3136e09f446440199352271a001c04711c20c0c001400f80fe0112001c047018a04940218019008e12dc00e800d01f2110c20d81c10266000c07f918d001e0084022805902be01fa021c019008e19f45d48841024a3aec25c84b7001a03e405c80c10186094c066801d0886106c095813300060ed424b802101fe0ae4007807520fa010a066c047018b12dc07c8cd08187011c25b80f919a212dc07c800d008e007422181c102661d1460140c182da066400e40b984860d143a4911718c9006605c8019054e095c05c8019054e0aac023824504860354080819d135902ee38582bc803342ac86e8047024a1c2c15e83590d72310c12a80bb008a05a403f8019017f32bc46140bb808e049438582bd06b21ae462182550176029c14382851146006447940bb808e049438582bd06b21ae41998c4304aa02e414780bf115a23ec48581b7017502fe09280470506260c55b81b501771aa418b87990fd6049402384b9124a2fa405340b99ff2015203fc89b05122512023c04700f636f2023c72d00de407434a800d008e049403f82770506105c4694047872a01ba020c5fb078e33444d5402f85c60282015c02b04de02e405d80be805701040158ecb1da23b24766855d035e205440788110eb21ce43ff888100423b3c36282250402082a015c0410056266c0cb402b808200ac2af802f043e3d040c58f46805f157c0208475018200ac0ed876d100600bc0a78fb2808311d402080471cd6399c4238e14817302e476640bb88ea09bc2af80c10d0e3d0405d8f42818309047da40bf8412010205cc2031d4102ce7c58eb71ca61dfc7c240ad817202cc41088f1015a24f449b868f123a165c2c888c9233624ea05cc90f0166208447880ad127a0ccc49b891d16a61a3c18984150b1609c449d40b391e202b419987a9069e243c3208936815b24f4173834f121d02ae0dd88aa815319740e640a7917e25cc566401b80360a62052c01b0cbd028e00d85148067006c01940a18036371a049c01b0b61022e00d84cc810b17ac1e8405f9d362932014c70b0575005e00b805f00dd005e20a8017005227cc1b7800d01160b940428aa109721d242838235163a05e4864408b802e0f6c20a800d163a022c27b8467162e2c3c07e85a08117003458e805f1699005e014836f002e003458e860f00bf24742198b1c8053067c049891d005202347088091131d00a60cf81491646022c1b78029001a24740dd8c870f4e1d44214841500be1a2406040938126022c38c8429082a05241b78029001a028404680a309d2183c006839a8147022c04980a3085210540a4836f0052003405383370149029e0458719085210540a4836f0052017c10085fb001a0dd478680051d221e842ad86af0ed21ce42cd85710ade0e04052c8771579028e2148415033e0524045836f005200341ab8668814310a420a819f0292022c1b78029001a38443344093811610a420a814906de00a4006833b0e22358c3d38237122d022e0cf919b011625dc4808add001a024c199821d15ad024e02f808b054a3132045c19f00af0d5c12b8e1109160bfc0298d4c8073133c02b40059ee600fc0458b6b09a200147b582190071022e7b783ef1bb9009602f8024810b471c6de4081883211040374025875a451402d806f04c611048d28543000200c46de801b0102014420980d317c606840d380ab109600c400d80248103451402d806f088246942a2801b010a0ffc1ec812302660a7432f821480df01bc1b5827080df10a406e8015007e00840408fb907ce3e5401f806f12210206562827080df01bc138407391724324461406f80be037400a91c7184a024c56286ec80431c2c6d98df701ba00846f7806f1ff236842968c3f125d00866fb8865004101be6fb80219be6008406e8ffd1b4224bc57f806f0ede1d645948def00e6022c2548080811741f45c58dd28103162c7fe8da100de0202039c58b01ba3ff46d0892f0ece2bfc037876f0eb215945948def038e11e46f882191bce37d41c485c100e602068a2876080e738ac2548dbf20fa15d48958dd280df03742468481028e37c202bc00d02dd00de35481a4801300dc00481e9005200348ac8172806f2a8c00482e3001a2904045868111a2044c199803701f604b40fd8d0b00ba09b201bca410102256419a8073146500a600482e3002e028c0148037068629040458343148206f4089801b001a443c34087e905163fc402e80c5013607d403740378052005c004834714ad00a600b803701460284551800902260b8c006805715ae06f429a87e91fe20314061805d025a00a202bc0a30012005c0dd80a1154600340528b8500ae1e9a052c28b00ba1f747f887e9221e017c00d81e70f86112c55640a3802e017c00d800905c60034480891701161a0419983610f86220a037c1e70101015e3a880c500ba0a2a014c9770122240200bc00905c6003408980a9082a005c0378a730cf6305c01485071c1a1f5c02b82eb0166339202bc05705c6003458d8681066e2dd479781e1164500a600b800905c601bc60b80a30152105402b8029066a003405282eb19c9028e25a806f802e01bc0548415001a028c02e84bb020602b4175808f13da029c04889470382) (ReplayFast.packedGroup 6 0x20741a2825d0066022403780858cce1a2c325809900e101be31e89fb01fd006e21980910d3a01bc04282890035025617c8cb5069e2cac87382a5019e079200dc05116f228c417f83451656095c12e8c270035021601a8051068a0a9412e8c2700662de417f80f280df10cc743806516f201c2032c433012214040de82750fca1ef42ec83f280c7080402840619ffa0af2028c019000d00f60328077007a330c0374041a38e02ac2b480f1038608c4010402f85060a24022402d86ae042c0174011802200860018006803b18047474011804200440a8801d01662be40318adb130a0184342401d8072054401080d7002200744c0802d0732014421d80a700c20efc3dc87531ec900b600e801102a201d4010808500a21c1c5708b570192292a00ec021002210e4030801d0d210086008806f1212240421b800b01b9004604a89e3021201144e9809513c622e421d802d00222cb4010402d81622764022802d0cfa035c4e989dd117210ec34887e70f6e11040208399077902c6022802d0cfa035c4e989dd11720f1c4d5842113aa17dc058849f04e603440644095917201144e9843b005a19f406b807b0bb2002c7de402d805a12e401688b901aa278c4ee814113b205444a2804513ae13bc4ed8095045a271a04ac85310ae22e402280c7068a02544d540418282274c45c8041010719f405a4037810600da080c4e3064501fe005807e81db0b0c00140c98016437a05ac5970191027e3ab8d3d051e063204ec03901da165c080406781223d9413d809d013e02d403340c9844e0112000c0010191017e000805e8073000401c410580020942022c00100890406000820681ff00044d040fd800205d207cc00102d103ce000816081e300042c040ed8002176a073c00107ad0386000826481bf000435c40a78002029a06cc00107f9035e000864c818700045a340bd8002047205dc001099d02de000857a8167000406140ab8002307a047c0010bf102260008290810f000472b408580022a7a040c0011ca901ee00085b680ef000447d407380022b2a038c001149901be000890a80cb0004456406380022bf2028c00115ed012e0008a7c807b000449d403b8002236a01ac001147500ae0008a76804b00044b14017800228aa009c00114fd00461ac8035021206ca007c00f000200444c182831159004614382851145003e000800e801700042244007830200060258013007e09740008151017a17ac6538007003209c420a8bfd0666096411e85fb05e20d141ce8205002a019401e802a800f0004005801305e207da000cffd0002001c008800b088217ac03b401180de002c00081268017012c00580111ffa02ea008c3570016001c0d58051066600442f58ca7023500460098051001600541ca806f07f602140088007007e17ec63d8bd10e16005c0a5800300ca00b405b868700b5005e596801500e61a04048894a80230e54047400b80a217ac025800b0e5a1862005c04b04ce0144025808505c600fc0a8800b0022009400b825d001a01d419983450076018c56b81f9122d018e0068a21043a240201dc97714422622012c051009617ac653401189c61684571865d23b1002e00580511ffa054403783ff07f6012c003870b0076016c0448063071e0e4425d85450a8e0044258845307b225bc01282350155018e3858007002612342408ae300f601c2005c05100263ff40a8806f07f61c2c00583b900c612342408ae3016601ee4cf801480c7014403783ff007602243858ffd02a20fec1c78391097615142a380110962114c1ec896f004a08d4059400b80a201bc1ff804b007602247fe815107f600fc031838f0016151422983d9004a2132031c03f00c61c2c009848d15c601ec00a8061051901ee2468471010e04ec73a877d146901c616a8d271a221dfc6c1405b807e086c0314051807e3a22025c07b00de016c836403da192251410e89e2800f00c4003402b9296230c5098c351395001e00980710096013c6a58efd238e09c4040826300a200fc1d2800704b1005e00b8adc804b135401d400796ce0554003401385fe0094009401f803e00f443e8a2d075a46ac8e3914500b60374015403d803e3ff401e401f9ab600fc67780d707ce35441f78d571676086400f40d799de2dac1f78d5681ab0d64069c0d50602034a06ac0d30caa1b72069c0d306061732069c003117a0602066c50510b102fe4b980be80670bbc01940c581f60612061c00315d5030619d8166817310c40d640ab806a065204cc5910019021e03d8fcc80ff4414010407597421bcc0558098808f10f467440439062063c1e94037810e0e9200cc01901d100763f387b70781006601b8047136200dc023834f06b2007445980431dde0062023c34f0032010c03a804704fa0d642554043806e0d3c1ab804280330d3c01b8345003101d601b8047050201145fe8074808f000c01b802d069e0d5c1a28359008622e400c801d0e3e230c02380598fc63a62023c003005a1e4c02387570cc2199c1478c67116900de1a78357068a0d6401b80590506255c2558a3100eb3bbc0bb4059806e0d641ab8003113a233c46f88dd05d6233c5c487a70fd63a6446c403786b20d141ab800304ee09e425581e311e62434389803702fa199402387e3174205dc5748530806f09dc0018279121a0d64255834511e6))) (q (q (ReplayFast.packedGroup 6 0x8f400b40338022003c0178285066a01da015c01101be003c66180f8804f007c7fe805480133ff417f8009003e033c15c401f96f200fc12e801f002201041478009054606ac0038045005e02841a283591192226c07c87570f26016405f401f807e007a012c0db09cd007e12e804100123e3200ec2db00e5004e16b808a8017020c05940099ffa04dc01f8009234a15640eb876d100600c426b82bd06b20d3c1a28c4305724514238805d003e02ec00591c7000e0964026801b002608cc5e287e123922df473582bf1ccd006e03a8045072a02fc00780f910ea037a009c2bd010e310c1a283590de60384082887501790026009823d16f2002400380178402004410b8283050a384412e83451c5200f2009c259001308048e380268003005c0098001068a002200bc01d002500060098051002e006c1618013002e1b04004801b015e005c0098001119e01c421e89570e021f9c3e980510036097418086c10012012c012805300c100960288001009603bc0f88a1d04fe292425b844d148d005e0098001012a0074528401380a200040198a4a8003014401582ff004a00d41ac89bd0056009401a8017000200ec4b0836f010e219c43588d900261c8c03180ef00863bd40ff8a2905ce12843d287a7103a1d7c3a88313086a1414033813d01ca0592021c02b002e000400988d906de021c01d896101de06ec07e87a7086a0332012c02b002e000446c8013004a00ee02882ff06ae3cbc03691cf1a15005e53c8017008d00d60238a7a805700d40158109015e002201ac02b006a19ac01d804309fa259a021c02b09fe00ee01580350cd6004c01c843700a200ec02188df113a235c6b182e302aa1af41a282490a9e134c548809304760a6c0524043807600ac00980350cd61d6c199804312be12e425b851b10a9010e009802b0972010a01dc02b037e004c01c843718fe1f94409875d0fc61f6401a80510cd607c41a2805701de017c46f889d00760764262405f80ae03bc3f387d300be254c22684b712b9017e009802b01de1f9c3e98c8f145e113425b8a7080af0144025c3010cb227ea01dc8df071a227201ac02b003a0022015c8d900260a24003402582b62582009c025002600ac00ec05106b203dc000801c804b1b0401280470055009601c86c1006a009419d8051061600ec015800908720d1412b825d011a05ac07182390972014a01ac0af005600260048035017a001a01ac047006a012c02f80570075017e00486f3006a1aa40288065087a017c4ab83390a021c043f187e506161e4c3ae8813013e18f43fa405f8d52017a032c0090de600d4354881b0171012e01a86a90012012c01d88cf012e017e19b80b88097011c004808f006a012c038833700be03bc219887305c60d5c083405f866e1aa427c81bd086609d443987e505c6204c366863d1e5d012e0de80350d520024028843d009603bc27c806500be2452032c3370eb5012e0de80350d52011c02880b906660c040834009824a00240328047808e012a032c03506a2002453d88d9005608b44b040579dde009201ac035147a000451c4035806a035451f4035806a28e4466805100ae019404c895480af04141a780ec8097006c540401d81a6005e00e804b002e04244b28043887a024403f401780a2005c4b2835d0a22342a00bc051002e0ccc17f89bc802f00240408a4f0c62012a004ca9500a10006000804700a20bfc1ac80608003011c1ac8109012a1c7431e865d01de000401280711d1e1f9c40e868b002e07fc01a89f901350006023865d01de18f40288095003a01a402b87e709f6207403780430eb6000452387d500110006023801d012a014417f863d00de010c03487e7103a0d6432d8115001216440358005010a0224000822f016d01be03487ef0f521f9c40e84a10d1a2902021c33300862cac02882ff057a011c08490e71c52011a021c3331656014417f8333003a02540238043056a18f403487e7103a01bc0528009052e16440358085011101be02882ff019d010e028833305fe0aac0218cdb00f2051407a823103e6028a021c71d0cba03bc199805709f6038c155865b087a014417f807d14623f84037804314360234227811904b6093407a407d80d21f943ae813f02c9015e31e810901c201ac2c88958808f025400e801b00a2294400980bd0456074417182e7145e01f44b380fb008e015a03ec33300a20cd403e8a3e812b0144019c2f9168a0254028401d91ba006c46f8051152a233c084889d00761c6c0288e2906b2023412b8b2b0136233401988cb0cce0b9c05380ef003a164446840a780a219741ea82ff0471026e19a813f02a631ac27187db01dd01be0df866705ce322c08086628037006c0378097837206fc44e8351119d01be00d803b086221443f787a9012e22745bc801b119e026c0378710812f014400d803b10a21f9440985d909fa0d5c68988cf0dbe233404d81c101f601b406281cf056a025c4ca409b85fe014204cc0fb05fe011c0fa81230141015e07d81c1022607ec5af40478136223c02e80468037006c360805700a1006e00d896516f2009421e805112ae2eac04c80ef12b22b542c882e703a201ac4a983330c7a040c5e9409986be10f40de87170c7e2fa427c860f03a20aa403587e30d061b0c2fe819a80df014404085010d82039c23287e7020a) (ReplayFast.packedGroup 3 0x1e4c02480eb067a444411f875480073ff415c828f057a004c010807b06ae0d645bc83450022000c059800b003e0bac00d40038042004c03d800301b2027411380830039004e7fe8041189a46ac17f803f04b200dc12e8345006208cc15c804f002604cc012402180420c04020812f0475006612f8018800313a4000400380063a5a013c0031d39007e0018ea4802f000c76e40158006385a004cedf0007009c00f811f0006005c01440038012001c00c84e9023e0b8c17882fb01f2000c1578c9d04ae02a411e81510055000e0048011005e0054001801f17620aec0078359015a06dc06180c0802f001c01f834f04b2)) (q (ReplayFast.packedGroup 2 0x5440178033001e0cd445b400b8042004c03d8009000e007c5bc802d002202cc1b882eb000a0d641a2801a8013004c003800d16f2002a001c0390006047c074800305c60084009807b05460d5c1ac834f002204dc00380190166002c06f800f002a009c004805b002e18fc3628b890046032c3d387a10ebe) (ReplayFast.packedGroup 0 0x12004c00380190006008403d800b055e00040028b790022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24663 : (runProg 6 (evenMask 217) (s24663,get4 s24663 0) p24663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h72 h76 h82 h86 h88 h90 h98 h100 h102 h108 h112 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24663 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z5296,Z970,Z970⟩,⟨Z2009,(R Z6203 u82 82),Z2009,Z2009⟩,⟨Z2870,Z7031,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z227 65),Z4522,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,Z5508,Z1192,Z1192⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6586,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨Z3075,(R (R Z7174 u82 82) u88 88),Z3075,Z3075⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4849 u72 72) u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u90 Z1435 90),Z5752,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2364,Z6733,Z2364,Z2364⟩,⟨(R u127 Z3255 127),Z7467,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z718,(R Z5144 u112 112),Z718,Z718⟩,⟨Z1655,(R Z6023 u118 118),Z1655,Z1655⟩,⟨(R u113 Z2632 113),Z6868,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3538,(R Z7780 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,Z5435,Z986,Z986⟩,⟨Z2036,Z6244,Z2036,Z2036⟩,⟨(R (R Z2911 u88 88) u118 118),Z7070,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4756 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R Z5616 u100 100),Z1287,Z1287⟩,⟨Z2203,Z6620,Z2203,Z2203⟩,⟨(R u108 Z3117 108),(R Z7231 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4882 u72 72),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1481,(R Z5787 u100 100),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7549 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5189 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,Z6066,Z1787,Z1787⟩,⟨Z2678,Z6894,Z2678,Z2678⟩,⟨Z3614,Z7807,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3998 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R Z5454 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R Z6342 u118 118),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z2986,(R Z7116 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z376,(R Z4778 u72 72),Z376,Z376⟩,⟨Z1343,(R Z5670 u100 100),Z1343,Z1343⟩,⟨Z2312,(R Z6667 u118 118),Z2312,Z2312⟩,⟨Z3177,(R Z7268 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z5060,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1528 86),Z5872,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2524 49),(R Z6791 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7667,Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5244,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1844 u34 34) u44 44),Z6106,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u49 Z2706 49),Z6929,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3683,(R Z7832 u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z160,Z4318,Z160,Z160⟩,⟨Z1133,(R Z5484 u112 112),Z1133,Z1133⟩,⟨Z2115,(R Z6399 u88 88),Z2115,Z2115⟩,⟨Z3018,Z7149,Z3018,Z3018⟩⟩,⟨⟨Z455,(R Z4826 u72 72),Z455,Z455⟩,⟨Z1393,(R Z5728 u112 112),Z1393,Z1393⟩,⟨Z2347,(R Z6710 u118 118),Z2347,Z2347⟩,⟨(R Z3227 u118 118),(R (R Z7292 u82 82) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z690,(R Z5098 u112 112),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5970,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6832,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z7712,Z3458,Z3458⟩⟩,⟨⟨Z922,Z5266,Z922,Z922⟩,⟨(R u38 Z1928 38),Z6155,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2815 63),Z7005,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z974,Z5304,Z974,Z974⟩,⟨Z2019,(R Z6218 u82 82),Z2019,Z2019⟩,⟨Z2878,Z7035,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z238 65),(R Z4561 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1202,(R Z5598 u100 100),Z1202,Z1202⟩,⟨(R u98 Z2171 98),Z6591,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3092 u44 44),(R Z7184 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4855 u72 72) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1439 76),(R (R Z5770 u100 100) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u38 Z2368 38),Z6737,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3259 127),(R Z7509 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z723,(R (R Z5153 u100 100) u112 112),Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6028,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6873,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,Z7791,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R Z5439 u112 112),Z990,Z990⟩,⟨Z2040,Z6260,Z2040,Z2040⟩,⟨(R u49 Z2929 49),(R Z7086 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4761 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1321 90),Z5637,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2217 108),Z6627,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3128 63),(R Z7237 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4888 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1494,Z5846,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6761 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z7555 u88 88) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5210,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,Z6072,Z1808,Z1808⟩,⟨Z2686,Z6900,Z2686,Z2686⟩,⟨Z3619,(R Z7815 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z113,(R (R Z4034 u72 72) u112 112),Z113,Z113⟩,⟨(R u86 Z1057 86),Z5459,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R Z6358 u88 88),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R Z2990 u26 26),Z7124,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z406,(R Z4783 u72 72),Z406,Z406⟩,⟨Z1356,Z5692,Z1356,Z1356⟩,⟨Z2326,Z6690,Z2326,Z2326⟩,⟨Z3196,(R Z7272 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),Z5068,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1533 90),Z5911,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2529 113),(R Z6800 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z7674,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5248 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1879 38),Z6124,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2719 49),(R Z6951 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3701,(R Z7840 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4354 u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1167,Z5491,Z1167,Z1167⟩,⟨(R Z2131 u97 97),Z6426,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u63 Z3031 63),Z7154,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4831 u72 72),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1403,(R Z5734 u112 112),Z1403,Z1403⟩,⟨Z2351,Z6715,Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R Z7317 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,Z5116,Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5995,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6850,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3489,Z7719,Z3489,Z3489⟩⟩,⟨⟨Z948,(R Z5271 u100 100),Z948,Z948⟩,⟨(R u38 Z1938 38),(R Z6161 u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2837 127),Z7010,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3845,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,(R Z5308 u112 112),Z978,Z978⟩,⟨Z2028,(R Z6223 u82 82),Z2028,Z2028⟩,⟨Z2884,(R Z7044 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u38 Z262 38),Z4638,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1259 u26 26),(R Z5604 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2175 108),Z6599,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3097 u44 44),(R (R Z7204 u82 82) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4860 u72 72) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1464,(R (R Z5775 u100 100) u112 112),Z1464,Z1464⟩,⟨Z2393,Z6744,Z2393,Z2393⟩,⟨Z3264,(R Z7538 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),Z5173,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z6034 u82 82),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2664,(R Z6881 u118 118),Z2664,Z2664⟩,⟨Z3579,(R Z7796 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3880,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5443,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z2044 38),Z6280,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2946 113),(R Z7094 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4767 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1330 90),Z5657,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2241,(R Z6647 u118 118),Z2241,Z2241⟩,⟨(R u127 Z3153 127),(R Z7245 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4897 u72 72),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1499,Z5850,Z1499,Z1499⟩,⟨(R Z2477 u44 44),Z6767,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3299 127),Z7581,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5218 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6088,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2695,(R Z6909 u82 82),Z2695,Z2695⟩,⟨Z3647,Z7820,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1075,Z5463,Z1075,Z1075⟩,⟨Z2090,(R Z6372 u88 88),Z2090,Z2090⟩,⟨(R u90 Z3001 90),Z7138,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4803 u72 72) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,(R Z5710 u100 100),Z1369,Z1369⟩,⟨Z2331,(R Z6696 u118 118),Z2331,Z2331⟩,⟨Z3209,(R Z7277 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),Z5072,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1538 90),Z5957,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2534 113),Z6821,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z7683 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5257,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z6137,Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R Z7851 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4426,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1179 u88 88),Z5498,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z6500,Z2136,Z2136⟩,⟨(R u127 Z3049 127),Z7159,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4837 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5739 u112 112),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u38 Z2356 38),Z6720,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),Z7350,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z706,(R Z5128 u100 100),Z706,Z706⟩,⟨Z1617,Z6007,Z1617,Z1617⟩,⟨(R u49 Z2596 49),Z6857,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z7728 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z952,(R Z5275 u100 100),Z952,Z952⟩,⟨(R u38 (R Z1946 u34 34) 38),(R Z6170 u82 82),(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u127 Z2847 127),Z7018,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,Z5312,Z982,Z982⟩,⟨(R u38 Z2032 38),(R Z6231 u82 82),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7051 u82 82) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4722,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 Z1265 90),(R Z5610 u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u98 Z2179 98),Z6607,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u108 Z3109 108),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4865 u72 72) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R (R Z5783 u100 100) u112 112),Z1470,Z1470⟩,⟨(R Z2399 u102 102),(R Z6748 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3268 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5179 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6042,Z1765,Z1765⟩,⟨Z2669,Z6889,Z2669,Z2669⟩,⟨Z3595,Z7802,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R Z1021 u88 88),(R Z5450 u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2048,(R Z6294 u88 88),Z2048,Z2048⟩,⟨(R u113 Z2956 113),Z7111,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z366,(R Z4773 u72 72),Z366,Z366⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5661,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6660,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u127 Z3164 127),(R Z7262 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4901 u72 72),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1510,(R Z5865 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6776,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7636,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),Z5236,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,(R Z6095 u118 118),Z1828,Z1828⟩,⟨(R Z2699 u100 100),(R Z6914 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3660,(R Z7828 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4222,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5470 u100 100),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2107,(R Z6390 u88 88),Z2107,Z2107⟩,⟨(R u90 Z3007 90),Z7144,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4809 u72 72) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z5714 u100 100),Z1388,Z1388⟩,⟨Z2342,(R Z6704 u118 118),Z2342,Z2342⟩,⟨Z3222,(R (R Z7288 u82 82) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z676,(R Z5092 u100 100),Z676,Z676⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5962 u82 82),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2541,Z6826,Z2541,Z2541⟩,⟨Z3418,Z7698,Z3418,Z3418⟩⟩,⟨⟨(R Z887 u22 22),Z5262,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6142,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u38 Z2767 38),Z6985,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4502,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1188,(R Z5504 u112 112),Z1188,Z1188⟩,⟨Z2155,Z6572,Z2155,Z2155⟩,⟨(R u127 Z3062 127),Z7169,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4845 u72 72) u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u90 Z1431 90),(R Z5748 u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2360,Z6727,Z2360,Z2360⟩,⟨(R u127 Z3251 127),(R Z7393 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z713,Z5140,Z713,Z713⟩,⟨Z1630,Z6016,Z1630,Z1630⟩,⟨(R u113 Z2621 113),Z6863,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z7773,Z3517,Z3517⟩⟩,⟨⟨Z965,Z5292,Z965,Z965⟩,⟨Z2002,(R Z6198 u82 82),Z2002,Z2002⟩,⟨Z2855,Z7023,Z2855,Z2855⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z5297,Z971,Z971⟩,⟨Z2010,(R Z6207 u82 82),Z2010,Z2010⟩,⟨Z2871,(R Z7032 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),Z4530,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,Z5587,Z1199,Z1199⟩,⟨(R u108 Z2165 108),Z6587,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3080,(R Z7176 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4851 u72 72),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5764 u100 100) u112 112),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u38 Z2365 38),(R Z6734 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3256 127),(R Z7484 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z719,Z5145,Z719,Z719⟩,⟨(R Z1656 u88 88),Z6025,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),Z6870,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,Z7781,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z987,Z5436,Z987,Z987⟩,⟨Z2037,Z6248,Z2037,Z2037⟩,⟨(R u49 Z2920 49),(R Z7080 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4757 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1315 90),(R Z5634 u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2204,(R Z6622 u118 118),Z2204,Z2204⟩,⟨Z3119,(R Z7234 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4885 u72 72) u112 112),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1482,(R Z5788 u100 100),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6756 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7550 u88 88) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5190,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,Z6067,Z1788,Z1788⟩,⟨Z2680,Z6897,Z2680,Z2680⟩,⟨Z3615,Z7812,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4002 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1051 86),Z5456,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6346,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R Z2987 u26 26),Z7119,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z377,(R (R Z4780 u72 72) u112 112),Z377,Z377⟩,⟨Z1344,(R Z5671 u100 100),Z1344,Z1344⟩,⟨Z2313,Z6670,Z2313,Z2313⟩,⟨Z3186,(R Z7269 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z634 15),Z5061,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1529,Z5895,Z1529,Z1529⟩,⟨(R u113 Z2525 113),(R Z6794 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3345,Z7669,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z787 79),Z5245,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,Z6108,Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6937,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,Z7837,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4322,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1153,Z5486,Z1153,Z1153⟩,⟨Z2116,Z6414,Z2116,Z2116⟩,⟨(R u63 Z3023 63),(R Z7150 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z459,(R Z4827 u72 72),Z459,Z459⟩,⟨Z1394,Z5730,Z1394,Z1394⟩,⟨Z2348,(R Z6711 u118 118),Z2348,Z2348⟩,⟨(R Z3228 u118 118),(R Z7308 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z692,Z5099,Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5974 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6835,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,Z7714,Z3460,Z3460⟩⟩,⟨⟨Z936,Z5267,Z936,Z936⟩,⟨(R u38 Z1932 38),Z6156,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2824 63),Z7006,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z975,Z5305,Z975,Z975⟩,⟨Z2024,(R Z6219 u82 82),Z2024,Z2024⟩,⟨Z2880,(R Z7036 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4574 u100 100) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1205 u22 22),Z5600,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2172,(R Z6594 u118 118),Z2172,Z2172⟩,⟨(R Z3094 u44 44),(R Z7185 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4856 u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1440 76),(R Z5771 u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2371,Z6739,Z2371,Z2371⟩,⟨(R u127 Z3260 127),(R Z7515 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5154 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6030,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6878,Z2647,Z2647⟩,⟨Z3553,Z7793,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,Z5440,Z1004,Z1004⟩,⟨(R u38 Z2041 38),Z6270,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2932 49),(R Z7087 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4764 u72 72) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1324 90),(R Z5653 u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2218 108),Z6631,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),(R Z7240 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4890 u72 72) u112 112),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1495,(R Z5847 u112 112),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6762 u82 82) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5211,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6075,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2688,(R Z6901 u82 82),Z2688,Z2688⟩,⟨Z3620,Z7816,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4038 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1058 86),(R Z5460 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2083,(R Z6366 u88 88),Z2083,Z2083⟩,⟨(R Z2991 u26 26),Z7125,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4800 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,Z5705,Z1363,Z1363⟩,⟨Z2328,Z6691,Z2328,Z2328⟩,⟨Z3198,(R Z7274 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),(R Z5069 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1534 86),Z5931,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),(R Z6802 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z7676 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5254 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1880 38),Z6134,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2738 113),(R Z6952 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R Z7842 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4355 u112 112),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1168,Z5492,Z1168,Z1168⟩,⟨(R Z2133 u97 97),Z6436,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u63 Z3035 63),Z7155,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4833 u72 72),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1412,Z5735,Z1412,Z1412⟩,⟨Z2352,Z6716,Z2352,Z2352⟩,⟨(R u63 Z3237 63),Z7336,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,(R Z5117 u100 100),Z697,Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5996,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6854 u118 118),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3491,Z7720,Z3491,Z3491⟩⟩,⟨⟨Z949,(R Z5272 u100 100),Z949,Z949⟩,⟨(R u38 Z1939 38),(R Z6163 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2840 127),Z7013,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R Z5309 u112 112),Z979,Z979⟩,⟨Z2029,(R (R Z6226 u82 82) u118 118),Z2029,Z2029⟩,⟨Z2885,(R Z7045 u82 82),Z2885,Z2885⟩⟩,⟨⟨(R Z268 u22 22),(R Z4658 u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),Z5605,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6600,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R u108 Z3100 108),(R (R Z7208 u82 82) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4861 u72 72) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,(R Z5776 u100 100),Z1465,Z1465⟩,⟨(R (R Z2395 u102 102) u112 112),Z6745,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7539 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5174 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z6035 u82 82),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2665,Z6882,Z2665,Z2665⟩,⟨Z3589,Z7797,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5444 u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z2045 38),Z6282,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2947 113),(R Z7105 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4769 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1333 90),Z5658,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2271 108),(R Z6648 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3154 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4898 u72 72) u112 112),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1500,Z5852,Z1500,Z1500⟩,⟨Z2478,Z6768,Z2478,Z2478⟩,⟨Z3317,Z7612,Z3317,Z3317⟩⟩,⟨⟨Z758,Z5219,Z758,Z758⟩,⟨(R Z1817 u97 97),Z6090,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2696 u100 100),(R Z6910 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3649,(R Z7821 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4209,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1110 86),(R Z5466 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2095,(R Z6378 u88 88),Z2095,Z2095⟩,⟨Z3003,Z7141,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z434 65),(R Z4805 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5711 u100 100),Z1371,Z1371⟩,⟨Z2338,Z6699,Z2338,Z2338⟩,⟨Z3213,(R Z7279 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z659 79),Z5089,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1539 90),Z5958,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2536 113),Z6822,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,Z7684,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5258 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6138,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2745 113),Z6964,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,(R Z7852 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4454 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1180 u88 88),(R Z5499 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2142,Z6523,Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z7161 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4838 u72 72),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1424 90),Z5741,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u38 Z2357 38),Z6723,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),Z7379,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z707,Z5131,Z707,Z707⟩,⟨Z1627,Z6008,Z1627,Z1627⟩,⟨(R u49 Z2597 49),Z6859,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7730 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z953,(R Z5276 u100 100),Z953,Z953⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z6172 u82 82),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨(R u127 Z2849 127),Z7019,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,Z5431,Z983,Z983⟩,⟨(R u38 Z2033 38),(R Z6232 u82 82),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7052 u82 82),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z300,(R Z4751 u72 72),Z300,Z300⟩,⟨(R u90 Z1267 90),(R (R Z5613 u100 100) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u98 Z2180 98),Z6615,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u108 Z3111 108),(R (R Z7214 u82 82) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4866 u72 72) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,(R (R Z5784 u100 100) u112 112),Z1471,Z1471⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6750 u82 82) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),(R Z7545 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5183 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R Z6046 u88 88),Z1770,Z1770⟩,⟨Z2670,Z6890,Z2670,Z2670⟩,⟨Z3596,Z7804,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5451,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2049,Z6316,Z2049,Z2049⟩,⟨(R u113 Z2958 113),Z7112,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z369,(R (R Z4774 u72 72) u100 100),Z369,Z369⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5662,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6662,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u127 Z3165 127),(R Z7264 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,(R Z4902 u72 72),Z618,Z618⟩,⟨Z1516,(R Z5869 u112 112),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z6777 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,Z7656,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z766 15),(R Z5237 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1837,(R Z6096 u118 118),Z1837,Z1837⟩,⟨Z2700,(R (R Z6915 u82 82) u118 118),Z2700,Z2700⟩,⟨Z3661,Z7829,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4238 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5471 u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2108,(R (R Z6394 u88 88) u118 118),Z2108,Z2108⟩,⟨(R u90 Z3009 90),Z7145,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4810 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,(R Z5715 u100 100),Z1389,Z1389⟩,⟨Z2343,Z6706,Z2343,Z2343⟩,⟨(R Z3224 u118 118),(R Z7289 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z682,Z5095,Z682,Z682⟩,⟨(R u90 Z1545 90),(R Z5963 u82 82),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2542 49),(R Z6827 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7702,Z3420,Z3420⟩⟩,⟨⟨(R Z888 u26 26),Z5263,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1923 u97 97),Z6143,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2775 u22 22),Z6986,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4513 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1189,(R Z5505 u112 112),Z1189,Z1189⟩,⟨(R (R Z2157 u34 34) u44 44),Z6576,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u127 Z3063 127),(R Z7170 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4846 u72 72),(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5749 u112 112),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2361,Z6728,Z2361,Z2361⟩,⟨(R u127 Z3252 127),(R Z7395 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,Z5141,Z715,Z715⟩,⟨Z1631,Z6018,Z1631,Z1631⟩,⟨(R u113 Z2622 113),Z6865,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3521,Z7775,Z3521,Z3521⟩⟩,⟨⟨Z966,Z5293,Z966,Z966⟩,⟨Z2004,(R Z6199 u82 82),Z2004,Z2004⟩,⟨Z2859,Z7024,Z2859,Z2859⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,Z5300,Z972,Z972⟩,⟨Z2015,(R Z6211 u82 82),Z2015,Z2015⟩,⟨Z2872,Z7033,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z233 65),(R Z4538 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,(R Z5588 u100 100),Z1200,Z1200⟩,⟨(R u108 Z2166 108),Z6588,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3082,(R Z7177 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z502 90),(R Z4852 u72 72),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u76 Z1437 76),(R Z5765 u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u38 Z2366 38),Z6735,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3257 127),(R Z7494 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,Z5146,Z720,Z720⟩,⟨(R Z1657 u88 88),Z6026,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),Z6871,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,Z7783,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,Z5437,Z988,Z988⟩,⟨Z2038,Z6252,Z2038,Z2038⟩,⟨(R u49 Z2921 49),(R Z7083 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4758 u72 72) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1318 90),Z5635,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2212 u44 44),(R Z6623 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,(R Z7235 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4886 u72 72),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1490,(R Z5839 u112 112),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6757 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7551 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z5191,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,Z6068,Z1789,Z1789⟩,⟨Z2682,Z6898,Z2682,Z2682⟩,⟨Z3616,(R Z7813 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4006 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1052 86),Z5457,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z6350 u88 88),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R Z2988 u26 26),Z7120,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z378,(R Z4781 u72 72),Z378,Z378⟩,⟨Z1349,(R Z5689 u112 112),Z1349,Z1349⟩,⟨Z2318,Z6671,Z2318,Z2318⟩,⟨Z3194,(R (R Z7270 u82 82) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z5062,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5903,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2526 113),(R Z6795 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z7670,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5246,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u38 Z1873 38),Z6110,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2712 49),Z6943,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3686,(R Z7838 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z164,Z4326,Z164,Z164⟩,⟨Z1154,Z5488,Z1154,Z1154⟩,⟨Z2121,Z6416,Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z7151,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z466,(R (R Z4828 u72 72) u100 100),Z466,Z466⟩,⟨Z1399,Z5731,Z1399,Z1399⟩,⟨Z2349,Z6713,Z2349,Z2349⟩,⟨(R Z3229 u118 118),(R Z7313 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z693,Z5100,Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5978,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z6836,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z7715,Z3465,Z3465⟩⟩,⟨⟨Z940,(R Z5269 u100 100),Z940,Z940⟩,⟨(R u38 Z1933 38),Z6158,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2826 63),Z7008,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,Z5306,Z976,Z976⟩,⟨Z2025,(R Z6220 u82 82),Z2025,Z2025⟩,⟨Z2882,(R (R Z7039 u82 82) u88 88),Z2882,Z2882⟩⟩,⟨⟨Z247,(R Z4578 u100 100),Z247,Z247⟩,⟨(R Z1208 u22 22),Z5601,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u108 (R u98 Z2173 98) 108),(R Z6595 u118 118),(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R Z3095 u44 44),(R (R Z7186 u82 82) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4857 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R Z5772 u100 100),Z1447,Z1447⟩,⟨Z2380,Z6740,Z2380,Z2380⟩,⟨(R u127 Z3261 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5155 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u98 Z1758 98),Z6031,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2652,(R Z6879 u118 118),Z2652,Z2652⟩,⟨Z3575,(R Z7794 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5441,Z1005,Z1005⟩,⟨(R u38 Z2042 38),Z6272,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2940 113),(R Z7088 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4765 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1326 90),Z5655,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 Z2223 108),Z6639,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),(R Z7241 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4894 u72 72) u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1496,(R Z5848 u112 112),Z1496,Z1496⟩,⟨(R Z2475 u44 44),(R Z6763 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3295 127),(R Z7565 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5212 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6079,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2691,(R (R Z6903 u82 82) u88 88),Z2691,Z2691⟩,⟨Z3642,(R Z7817 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4042 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1059 86),Z5461,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2084,(R Z6368 u88 88),Z2084,Z2084⟩,⟨(R u90 Z2995 90),(R Z7126 u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4801 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5706,Z1364,Z1364⟩,⟨Z2329,Z6692,Z2329,Z2329⟩,⟨Z3200,(R Z7275 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),Z5070,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1535 86),Z5954,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),(R Z6803 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,Z7677,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5255,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,Z6135,Z1885,Z1885⟩,⟨(R u113 Z2739 113),(R Z6955 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3706,(R Z7849 u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4362,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1176 u88 88),Z5493,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2134 u97 97),Z6446,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u63 Z3037 63),(R Z7156 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4834 u72 72) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1421 90),Z5736,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u38 Z2353 38),(R Z6717 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3238 63),Z7340,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,Z5120,Z702,Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5998,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z6855,Z2594,Z2594⟩,⟨Z3493,(R Z7721 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z950,(R (R Z5273 u100 100) u112 112),Z950,Z950⟩,⟨(R u38 Z1940 38),(R Z6164 u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2841 127),Z7015,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z5310,Z980,Z980⟩,⟨Z2030,(R (R Z6227 u82 82) u118 118),Z2030,Z2030⟩,⟨Z2891,(R Z7046 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u86 Z281 86),Z4682,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1262 90),Z5606,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6603,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u108 Z3105 108),(R (R Z7211 u82 82) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4862 u72 72) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1468,(R (R Z5779 u100 100) u112 112),Z1468,Z1468⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6746 u118 118),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7540 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5176,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6038,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2666,(R Z6883 u118 118),Z2666,Z2666⟩,⟨Z3591,Z7799,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3882,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5446,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z2046 38),Z6290,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2953 113),Z7109,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z359,(R Z4771 u72 72),Z359,Z359⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5659 u112 112),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6651,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3162 127),(R Z7258 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4899 u72 72) u112 112),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1503,(R Z5853 u112 112),Z1503,Z1503⟩,⟨(R Z2479 u44 44),Z6772,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3318,Z7617,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z5220,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1824,Z6091,Z1824,Z1824⟩,⟨(R Z2697 u100 100),(R Z6911 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3651,Z7822,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4210,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5467 u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2104,(R Z6386 u88 88),Z2104,Z2104⟩,⟨(R u90 Z3004 90),Z7142,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4806 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z5712 u100 100),Z1381,Z1381⟩,⟨Z2339,Z6700,Z2339,Z2339⟩,⟨Z3215,(R (R Z7281 u82 82) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),Z5090,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1541 86),Z5959,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2538 113),Z6823,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,Z7686,Z3412,Z3412⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5260,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6139,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u38 Z2756 38),Z6976,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4458,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,Z5501,Z1181,Z1181⟩,⟨Z2143,Z6570,Z2143,Z2143⟩,⟨(R u127 Z3057 127),Z7167,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4839 u72 72) u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1428 76),(R Z5743 u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2358,Z6724,Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7380,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,Z5135,Z708,Z708⟩,⟨Z1628,Z6014,Z1628,Z1628⟩,⟨(R u49 Z2598 49),Z6860,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3501,(R Z7732 u118 118),Z3501,Z3501⟩⟩,⟨⟨Z960,Z5285,Z960,Z960⟩,⟨Z1977,(R Z6174 u82 82),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z7020 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3860,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z984,Z5432,Z984,Z984⟩,⟨(R u38 Z2034 38),(R Z6238 u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7064,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4753 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1268 90),(R Z5614 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u98 Z2182 98),Z6616,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u108 Z3113 108),(R Z7224 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4867 u72 72) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1478,(R (R Z5785 u100 100) u112 112),Z1478,Z1478⟩,⟨Z2401,(R Z6752 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z7546 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5186,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1774,Z6050,Z1774,Z1774⟩,⟨Z2671,Z6892,Z2671,Z2671⟩,⟨Z3602,Z7805,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3978 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,Z5452,Z1023,Z1023⟩,⟨Z2050,Z6318,Z2050,Z2050⟩,⟨Z2965,Z7114,Z2965,Z2965⟩⟩,⟨⟨Z372,(R Z4776 u72 72),Z372,Z372⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5668 u100 100) u112 112),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2295,Z6663,Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7265 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4903 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5870 u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),Z6778,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7659,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),Z5240,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1839 u34 34) u44 44),Z6099,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u49 Z2701 49),(R Z6916 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3672,(R Z7830 u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z4246,Z141,Z141⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5472 u100 100),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2109,(R (R Z6395 u88 88) u118 118),Z2109,Z2109⟩,⟨(R u90 Z3010 90),Z7146,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4811 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,(R Z5716 u100 100),Z1390,Z1390⟩,⟨Z2344,Z6707,Z2344,Z2344⟩,⟨(R Z3225 u118 118),(R (R Z7290 u82 82) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z688,Z5096,Z688,Z688⟩,⟨(R u86 Z1546 86),Z5966,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2543 49),Z6828,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z7706,Z3452,Z3452⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5264 u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1926 38),Z6144,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2806,Z6989,Z2806,Z2806⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4514 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1190,Z5506,Z1190,Z1190⟩,⟨(R (R Z2158 u34 34) u44 44),Z6579,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3071,Z7171,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z498 76),(R Z4847 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u90 Z1433 90),Z5750,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u38 Z2362 38),Z6730,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3253 127),(R Z7404 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z716,Z5142,Z716,Z716⟩,⟨(R Z1653 u88 88),Z6019,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2623 113),Z6866,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3524,Z7776,Z3524,Z3524⟩⟩,⟨⟨Z967,(R Z5294 u112 112),Z967,Z967⟩,⟨Z2006,(R Z6200 u82 82),Z2006,Z2006⟩,⟨Z2860,(R Z7025 u118 118),Z2860,Z2860⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z973,(R Z5303 u112 112),Z973,Z973⟩,⟨Z2016,(R Z6212 u82 82),Z2016,Z2016⟩,⟨Z2875,(R Z7034 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z237 65),Z4546,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,Z5591,Z1201,Z1201⟩,⟨(R u98 Z2167 98),Z6590,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3086,(R Z7181 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z504 90),(R Z4853 u72 72),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1438,(R Z5766 u100 100),Z1438,Z1438⟩,⟨Z2367,Z6736,Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R Z7505 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z722,Z5147,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6027,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6872 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,Z7784,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z5438,Z989,Z989⟩,⟨Z2039,Z6258,Z2039,Z2039⟩,⟨(R u49 Z2926 49),(R Z7084 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4760 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1320 90),Z5636,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2214 u44 44),(R Z6624 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3127 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4887 u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1491,(R Z5843 u112 112),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6760 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7553 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5192,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z6070,Z1791,Z1791⟩,⟨Z2684,(R Z6899 u118 118),Z2684,Z2684⟩,⟨Z3618,Z7814,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4018 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),Z5458,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z6354 u88 88),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R Z2989 u26 26),Z7121,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z379,(R Z4782 u72 72),Z379,Z379⟩,⟨Z1355,Z5691,Z1355,Z1355⟩,⟨Z2319,Z6672,Z2319,Z2319⟩,⟨Z3195,(R Z7271 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z5063 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1532 90),Z5907,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2527 113),(R Z6799 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z7672,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5247,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1874 38),(R Z6114 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2717 49),(R Z6948 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3697,Z7839,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4353 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1155,(R Z5490 u112 112),Z1155,Z1155⟩,⟨(R Z2130 u97 97),Z6418,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u63 Z3025 63),Z7152,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4830 u72 72),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1401,Z5733,Z1401,Z1401⟩,⟨(R u38 Z2350 38),(R Z6714 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3233 63),(R Z7316 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,Z5101,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5994,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6837 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,Z7717,Z3488,Z3488⟩⟩,⟨⟨Z941,(R Z5270 u100 100),Z941,Z941⟩,⟨(R u38 Z1934 38),Z6159,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2834 127),Z7009,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,(R Z5307 u112 112),Z977,Z977⟩,⟨Z2027,(R Z6222 u82 82),Z2027,Z2027⟩,⟨Z2883,(R Z7042 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u38 Z256 38),(R Z4634 u112 112),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1235,Z5602,Z1235,Z1235⟩,⟨(R u108 Z2174 108),(R Z6596 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3096 u44 44),(R (R Z7203 u82 82) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4858 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,(R Z5773 u100 100),Z1452,Z1452⟩,⟨Z2381,Z6741,Z2381,Z2381⟩,⟨(R u127 Z3263 127),(R Z7532 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5156 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6032,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2655,Z6880,Z2655,Z2655⟩,⟨Z3578,Z7795,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,Z5442,Z1006,Z1006⟩,⟨(R u38 Z2043 38),Z6278,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2943 113),(R Z7092 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4766 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1327 90),Z5656,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2224 108),Z6640,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),(R Z7244 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4896 u72 72),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1497,(R Z5849 u112 112),Z1497,Z1497⟩,⟨(R Z2476 u44 44),(R Z6765 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3297 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5215,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6087,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2694 u100 100),(R Z6905 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3644,Z7819,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4046 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,Z5462,Z1063,Z1063⟩,⟨Z2086,(R Z6370 u88 88),Z2086,Z2086⟩,⟨(R u90 Z2998 90),Z7137,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4802 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1367,(R Z5709 u100 100),Z1367,Z1367⟩,⟨Z2330,(R Z6695 u118 118),Z2330,Z2330⟩,⟨Z3201,(R (R Z7276 u82 82) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),Z5071,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5955,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2533 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7682,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5256,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z6136,Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R Z6956 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3710,Z7850,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4366,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1177 u88 88),Z5497,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2135 u97 97),Z6460,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3045 127),Z7157,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4835 u72 72),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1422 90),Z5737,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2355,Z6719,Z2355,Z2355⟩,⟨(R u63 Z3241 63),Z7346,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z705,Z5127,Z705,Z705⟩,⟨Z1606,Z5999,Z1606,Z1606⟩,⟨(R u49 Z2595 49),Z6856,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,Z7727,Z3495,Z3495⟩⟩,⟨⟨Z951,(R Z5274 u100 100),Z951,Z951⟩,⟨(R u38 Z1944 38),Z6166,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2846 127),Z7016,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,Z5311,Z981,Z981⟩,⟨(R u38 Z2031 38),(R Z6230 u82 82),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2902,(R Z7050 u82 82),Z2902,Z2902⟩⟩,⟨⟨(R u86 Z290 86),(R Z4710 u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1264 90),(R Z5609 u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2178 108),Z6604,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3107 108),(R (R Z7212 u82 82) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4864 u72 72) u100 100) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,(R Z5782 u100 100),Z1469,Z1469⟩,⟨(R (R Z2398 u102 102) u112 112),Z6747,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3267 63),(R Z7543 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5177,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6040,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2667,(R Z6884 u82 82),Z2667,Z2667⟩,⟨Z3594,Z7800,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3884,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1020 u82 82),Z5447,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2047,Z6292,Z2047,Z2047⟩,⟨(R u113 Z2955 113),Z7110,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z365,(R Z4772 u72 72),Z365,Z365⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5660,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6659,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3163 127),(R Z7261 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4900 u72 72) u112 112),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1504,(R Z5863 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z6775,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z7634,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),Z5221,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1825,Z6092,Z1825,Z1825⟩,⟨(R Z2698 u100 100),(R Z6913 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3654,Z7827,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4211,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5469 u100 100) u112 112),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2105,(R Z6388 u88 88),Z2105,Z2105⟩,⟨(R u90 Z3006 90),(R Z7143 u118 118),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4808 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R Z5713 u100 100) u112 112),Z1382,Z1382⟩,⟨Z2340,(R Z6703 u118 118),Z2340,Z2340⟩,⟨Z3219,(R Z7287 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z671,Z5091,Z671,Z671⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5960,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6825,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3417,(R Z7687 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5261,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6140,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u38 Z2761 38),Z6981,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4498 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1187,(R Z5503 u112 112),Z1187,Z1187⟩,⟨Z2146,Z6571,Z2146,Z2146⟩,⟨(R u127 Z3061 127),(R Z7168 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4841 u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u76 Z1430 76),(R Z5747 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u38 Z2359 38),Z6725,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3250 127),Z7392,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z711,(R Z5138 u100 100),Z711,Z711⟩,⟨Z1629,Z6015,Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z6862,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7769,Z3505,Z3505⟩⟩,⟨⟨Z964,Z5290,Z964,Z964⟩,⟨Z2001,(R (R Z6178 u82 82) u88 88),Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z7021,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z985,(R Z5433 u100 100),Z985,Z985⟩,⟨Z2035,Z6242,Z2035,Z2035⟩,⟨(R Z2910 u88 88),(R Z7066 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4755 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1271 90),(R Z5615 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2189,Z6619,Z2189,Z2189⟩,⟨(R u108 Z3114 108),(R Z7230 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4879 u72 72) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1480,(R Z5786 u100 100),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6753 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7548 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5188 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1785,Z6056,Z1785,Z1785⟩,⟨Z2673,Z6893,Z2673,Z2673⟩,⟨Z3613,(R Z7806 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3982 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),Z5453,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6334,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2977,Z7115,Z2977,Z2977⟩⟩,⟨⟨Z375,(R Z4777 u72 72),Z375,Z375⟩,⟨Z1341,(R Z5669 u100 100),Z1341,Z1341⟩,⟨Z2300,Z6664,Z2300,Z2300⟩,⟨Z3175,(R Z7266 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z5058,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1527 90),(R Z5871 u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2518 49),Z6789,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z7666,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z768 15),(R Z5243 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1843 u44 44),(R Z6102 u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2705 49),Z6925,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3680,Z7831,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z148,Z4247,Z148,Z148⟩,⟨Z1129,Z5481,Z1129,Z1129⟩,⟨Z2110,(R Z6398 u88 88),Z2110,Z2110⟩,⟨Z3012,Z7148,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z452 65),(R Z4812 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,Z5725,Z1392,Z1392⟩,⟨Z2345,Z6708,Z2345,Z2345⟩,⟨Z3226,(R Z7291 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z689,Z5097,Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5968,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z6830,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z7711,Z3456,Z3456⟩⟩,⟨⟨Z917,Z5265,Z917,Z917⟩,⟨(R u38 Z1927 38),Z6147,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u63 Z2814 63),Z7002,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4515 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,Z5507,Z1191,Z1191⟩,⟨(R u108 Z2163 108),Z6580,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3073,(R Z7172 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4848 u72 72),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5751,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u38 Z2363 38),(R Z6731 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3254 127),Z7437,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z717,Z5143,Z717,Z717⟩,⟨(R Z1654 u88 88),(R Z6022 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2624 113),(R Z6867 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,Z7778,Z3536,Z3536⟩⟩,⟨⟨Z969,Z5295,Z969,Z969⟩,⟨Z2007,(R Z6202 u82 82),Z2007,Z2007⟩,⟨Z2863,Z7026,Z2863,Z2863⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24663 ok24663)
